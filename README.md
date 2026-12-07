<h1 align="center">MechGeo: Autoformalizing and Proving Euclidean Geometry in Lean 4</h1>


<p align="center">
  Hao Shen<sup>*</sup>, Junyu Guo<sup>*</sup>, Tian Cui, Yuxuan Xiao, Lihong Zhi<sup>†</sup><br>
  <sup>*</sup> Equal contribution &nbsp; · &nbsp; <sup>†</sup> Corresponding author
</p>

<p align="center">
  <a href="https://arxiv.org/abs/2608.02295"><strong>Paper</strong></a> &nbsp;·&nbsp;
  <a href="#method">Method</a> &nbsp;·&nbsp;
  <a href="https://github.com/MechMath/MechGeoBench">MechGeoBench</a> &nbsp;·&nbsp;
  <a href="#quick-start">Quick start</a> &nbsp;·&nbsp;
  <a href="#citation">Citation</a>
</p>

MechGeo takes a Euclidean geometry problem written in natural language and constructs a formal statement and proof in Lean 4. When a formalization admits an unintended configuration, MechGeo can exhibit a counterexample that explains which hypothesis needs attention.

![MechGeo architecture. GeoFormalizer translates and evaluates the statement. GeoProver splits the theorem into geometric and algebraic subgoals and verifies the resulting proof.](docs/figures/mechgeo-overview.png)

## News

- **2026-12-01** · MechGeo was accepted to **AAAI 2027**.
- **2026-08-03** · The MechGeo preprint is available on arXiv. [Read the paper](https://arxiv.org/abs/2608.02295)

## Method

**GeoFormalizer** writes the points, constructions, hypotheses, and goal in GeoIR, a typed geometry language. GeoIR checks and feedback from a semantic judge guide revisions. The Python translator maps each construct to a Lean expression, and Lean type-checks the resulting statement. [GeoIR examples](GeoFormalizer/GeoIR/LLM/prompt.py) · [Translation table](GeoFormalizer/GeoIR/IR/mapping.py)

**GeoProver** plans a proof from the Lean statement and splits it into geometric and algebraic steps. It uses Mathlib for geometric arguments and can apply `to_poly` to selected subgoals. For a polynomial identity, a computer algebra system (CAS) such as Singular or SymPy can compute a certificate that Lean checks as part of the proof. [Proof driver](GeoProver/prove.py) · [Algebraization library](GeoTheorem/)

In the paper’s CAS experiment, GeoProver used DeepSeek-V4-Pro with a two-hour budget per problem. It proved 73 of 231 statements with CAS enabled and 29 with CAS disabled. [Table 3](https://arxiv.org/html/2608.02295v1#S4.SS3.SSS1)

## Quick start

### Install

Use Linux with Python 3.10 or later. Local verification uses Bubblewrap and requires a host that permits user and network namespaces. On Ubuntu or Debian, run the following commands from the repository root.

```bash
sudo apt update
sudo apt install -y python3 python3-venv git curl build-essential bubblewrap
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
```

Install elan if needed, then build the pinned Lean 4.27.0 project. The first build downloads dependencies. Algebraic search can also use the optional `Singular` executable on your `PATH`. [Lean installation guide](https://lean-lang.org/install/manual/)

```bash
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh
source "$HOME/.elan/env"
lake exe cache get
lake build
```

After the build, run the offline tests with `.venv/bin/python -m unittest discover -s tests -v`.

### Try GeoIR without a model

Translate “swapping the endpoints of a segment preserves its midpoint” into a Lean theorem declaration. The command prints the declaration with a `sorry` placeholder for the proof.

```bash
PYTHONPATH=GeoFormalizer .venv/bin/python -m GeoIR transpile midpoint_swap \
  'point A; point B; prove (midpoint A B = midpoint B A)'
```

### Run one problem

Each command below runs independently on the first sample problem. The formalizer reads the problem text. The two prover commands start from the Lean statement in the sample file.

These examples use Claude Code to generate statements and the Codex CLI to judge statements and run proof search. Sign in to the tools used by your command and substitute model names available to your account. [Claude Code setup](https://code.claude.com/docs/en/setup) · [Codex CLI setup](https://developers.openai.com/codex/cli/)

```bash
# Generate and type-check a statement
MODEL='<Claude model>' JUDGE='codex:<Codex model>' WORKERS=1 CHECK_WORKERS=1 \
  bash scripts/run_formalizer.sh --limit 1

# Prove the supplied statement
MODEL='<Codex model>' WORKERS=1 bash scripts/run_prover.sh --limit 1

# Allow a verified statement repair
MODEL='<Codex model>' WORKERS=1 bash scripts/run_prover_repair.sh --limit 1
```

To use your own problems, put them in a JSON file with a `problems` array. For formalization, set `DATASET` to the file path and give each problem an `id` and an `informal` statement. For proving or repair, set `BENCH` to the file path and supply the theorem in `lean`. Add `--dry-run` to preview the selection. [Example input](data/lean_proof_bench_v2_selected.json)

### Inspect or resume a run

Each launcher prints its run directory. Open `summary.json` there for the totals.

- **Formalization.** Read `samples.jsonl` for the generated statements and faithfulness scores. Read `typecheck.jsonl` to see whether Lean accepted each statement. At this stage the proof can still contain `sorry`.
- **Proving and repair.** Open `results/` for each problem’s verdict and `work/` for its Lean files. A verdict of `proved` means Lean verified the original theorem. For `proved_repaired`, Lean verified a refutation of the original theorem, a proof of the revised theorem, and an example satisfying its revised hypotheses.

To resume an interrupted run, set `OUT` to the printed directory and repeat the same command with the same inputs and settings.

## Citation

```bibtex
@misc{shen2026mechgeo,
  title         = {{MechGeo}: Autoformalizing and Proving {Euclidean} Geometry in {Lean} 4},
  author        = {Hao Shen and Junyu Guo and Tian Cui and Yuxuan Xiao and Lihong Zhi},
  year          = {2026},
  eprint        = {2608.02295},
  archivePrefix = {arXiv},
  primaryClass  = {cs.AI},
  url           = {https://arxiv.org/abs/2608.02295}
}
```

## License and related work

MechGeo code is released under the [Apache License 2.0](LICENSE). Third-party problems retain their source licenses.

MechGeo builds on Lean and Mathlib. The separate GeoCert branch contains an experimental extension for certificate search and model finding beyond the paper's experiments. [GeoCert branch](https://github.com/MechMath/MechGeo/tree/GeoCert)
