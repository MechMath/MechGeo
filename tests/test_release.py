"""Offline regression checks. Build the Lean libraries before running this suite."""

import json
import sys
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "GeoFormalizer"), str(ROOT / "GeoProver"), str(ROOT)]

from GeoAuto.autoformalize import _ident, load_dataset, read_jsonl
from GeoAuto.bench_poly_equiv import PolySystem, compare_systems
from GeoCert.certify import certify
from GeoIR.Eval.faithfulness import score_one
from GeoIR.Transpile import render_plain
from autoprove_claude import normalize_problem, rewrite_header
from autoprove_repair import build_refute_scaffold, status_of, verify_full
from lean_sandbox import check_source, strip_comments
from run_config import open_run


class ReleaseTests(unittest.TestCase):
    def test_sample_schema_and_private_problem_text(self):
        self.assertTrue(all(row["informal"] for row in load_dataset("sample")))
        for row in json.loads((ROOT / "data/lean_proof_bench_v2_selected.json").read_text())["problems"]:
            clean = normalize_problem(row)
            self.assertNotIn(row["problem"][:16], clean["lean"])
            self.assertNotIn("--", clean["formal"])
        self.assertEqual(strip_comments('"/-x-/" /- outer /-nested-/ -/ z').split(),
                         ['"/-x-/"', 'z'])

    def test_paper_score_and_missing_verdict(self):
        src = "point A; point B; point C; point D; prove (collinear A B D)"
        def score(verdict):
            return score_one("p", "Points A, B and C are given.", src,
                             judge_fn=lambda *_: verdict, threshold=0.6)
        self.assertEqual(score(0.5).score, 0.575)
        self.assertFalse(score(0.5).faithful)
        self.assertIsNone(score(None).score)
        self.assertIsNone(score(None).faithful)

    def test_resume_matches_inputs_and_model(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "run"
            args = Namespace(model="first")
            with open_run(ROOT, "test", out, args, ["one"]):
                with self.assertRaises(SystemExit):
                    with open_run(ROOT, "test", out, args, ["one"]):
                        pass
            with open_run(ROOT, "test", out, args, ["one"]):
                pass
            for model, inputs in [("second", ["one"]), ("first", ["two"])]:
                with self.assertRaises(SystemExit):
                    with open_run(ROOT, "test", out, Namespace(model=model), inputs):
                        pass

    def test_interrupted_sample_write_and_filename_collisions(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "samples.jsonl"
            complete = b'{"sample_key":"a"}\n'
            path.write_bytes(complete + b'{"sample_key":"interrupted')
            self.assertEqual(list(read_jsonl(path, "sample_key")), ["a"])
            self.assertEqual(path.read_bytes(), complete)
        self.assertNotEqual(_ident("A/B::s0"), _ident("A_B::s0"))

    def test_incomplete_polynomial_extraction_abstains(self):
        empty = PolySystem(source_kind="lean", points=[], reals=[])
        partial = PolySystem(source_kind="lean", points=[], reals=[], unsupported=["unknown goal"])
        self.assertEqual(compare_systems(partial, empty, alignment="name")["verdict"], "undetermined")

    def test_geo_ir_numerals_and_cas(self):
        ir = "prove ((1 / 2) > 0)"
        rendered = render_plain("half", ir).statement
        cert = certify("real a; assume (a = 2); prove ((2 * a) = 4)", "double_two")
        self.assertTrue(cert.proved)
        source = (cert.lean_file + f'\nexample : fromExternal GeoIR "{ir}" := by norm_num\n'
                  + f'example : {rendered} := by norm_num\n'
                  + f'example : (fromExternal GeoIR "{ir}") = ({rendered}) := by norm_num\n')
        result = check_source(ROOT, source, 120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_kernel_repair_requires_the_actual_witness(self):
        args = Namespace(lean_timeout=120, require_kernel_refute=True, witness_optional=False)
        problem = normalize_problem({"id": "demo", "lean": "theorem demo (n : Nat) : n = 0 := by sorry"})
        source, expected = build_refute_scaffold(problem)
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            main = work / "demo.lean"
            main.write_text(rewrite_header("theorem demo (n : Nat) (h : n = 0) : n = 0 := by exact h"))
            (work / "Refute.lean").write_text(source.replace(
                ":= by\n  sorry", ":= by\n  intro h\n  have h1 := h 1\n  contradiction"))
            witness = work / "Witness.lean"
            witness.write_text("theorem demo_witness : True := by trivial")
            self.assertFalse(verify_full(problem, work, main, expected, args)["repaired_proved"])
            witness.write_text("theorem demo_witness : witnessFor% demo := by exact ⟨0, rfl, trivial⟩")
            verified = verify_full(problem, work, main, expected, args)
            self.assertEqual(status_of(verified, False, None), "proved_repaired", verified)


if __name__ == "__main__":
    unittest.main()
