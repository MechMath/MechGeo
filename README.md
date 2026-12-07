# MechGeo

MechGeo formalizes and proves plane geometry problems in Lean 4. **GeoFormalizer** translates a natural-language problem into GeoIR, a geometry language, and renders it as a Lean theorem statement. **GeoProver** attempts to prove that statement. A separate repair mode can refute a flawed statement and prove a corrected version.

The [main branch](https://github.com/MechMath/MechGeo/tree/main) contains the code and benchmark inputs for the MechGeo paper. All three launchers default to the same two sample problems.

## GeoCert extension

This branch adds **GeoCert**, an experimental package for searching for algebraic certificates and checking candidate geometric configurations. GeoCert is outside the scope of the MechGeo paper. The paper describes GeoProver calling Singular or SymPy to find polynomial identities and checking the resulting proofs in Lean. [MechGeo, Section 3.2.3](https://arxiv.org/html/2608.02295v1#S3.SS2.SSS3)

On this branch, `lake build` also builds the GeoCert tactics. A Lean file can import `GeoCert.GeoCertTactic` to use `geo_cert` on polynomial equality goals.

## Installation

Run the commands below from the repository root. The experiments require Linux, Python 3.10 or later, and Bubblewrap. The host must allow Bubblewrap to create user and network namespaces.

```bash
# Ubuntu or Debian
sudo apt update
sudo apt install -y python3 python3-venv git curl build-essential bubblewrap

python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -m pip check
```

The launchers use `.venv/bin/python` by default. To use an existing environment, install the requirements there and set `PY=/path/to/env/bin/python` when running a launcher.

Install the Lean toolchain manager, elan, and build the project. The first build needs internet access to fetch dependencies. The repository pins Lean 4.27.0 in `lean-toolchain` and dependency revisions in `lake-manifest.json`. [Lean installation guide](https://lean-lang.org/install/manual/)

```bash
# Install elan if needed
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh
source "$HOME/.elan/env"

lake exe cache get
lake build
```

The build includes the geometry definitions and algebraic tactics in `GeoTheorem`, the `GeoIR` language, and the certificate tools in `GeoCert`. Some algebraic search strategies can also use the `Singular` executable if it is on your `PATH`.

## Offline checks

Each dry run loads its input and prints how many problems it selected. The regression suite uses the Lean libraries built above. These checks run without model credentials.

```bash
bash scripts/run_formalizer.sh --dry-run
bash scripts/run_prover.sh --dry-run
bash scripts/run_prover_repair.sh --dry-run
.venv/bin/python -m unittest discover -s tests -v
```

## Run one problem

The formalizer launcher uses Claude Code to generate statements and the Codex CLI to judge their faithfulness to the problem text. Both prover launchers use the Codex CLI. Install and sign in to the relevant CLIs, then replace the model placeholders below with names available to your account. [Claude Code setup](https://code.claude.com/docs/en/setup) · [Codex CLI setup](https://developers.openai.com/codex/cli/)

```bash
# Generate a Lean statement and type-check it
MODEL='<Claude model>' JUDGE='codex:<Codex model>' WORKERS=1 CHECK_WORKERS=1 \
  bash scripts/run_formalizer.sh --limit 1

# Prove the original statement
MODEL='<Codex model>' WORKERS=1 \
  bash scripts/run_prover.sh --limit 1

# Try the original statement, with the option to submit a verified repair
MODEL='<Codex model>' WORKERS=1 \
  bash scripts/run_prover_repair.sh --limit 1
```

The launchers retain the model and budget defaults used in the experiments. `WORKERS` sets the number of problems processed in parallel. For the prover, `TIMEOUT` sets the agent's time budget per problem and `LEAN_TIMEOUT` sets the limit for each final Lean check, both in seconds. Run any launcher with `--help` to see its options.

## Benchmark inputs

| File | Problems | Contents |
| --- | ---: | --- |
| [lean_proof_bench_v2_selected.json](data/lean_proof_bench_v2_selected.json) | 2 | Sample problems selected from the original worksheet. Each has an English problem and a Lean statement for use with any launcher. |
| [informal_200.json](data/informal_200.json) | 200 | The natural-language input to the formalization experiment, with original problem IDs and source tags. |
| [mg200_prover.json](data/mg200_prover.json) | 200 | The generated Lean statements used as fixed input to the MG200 proving experiment, in their original order from `Geoformalizer_generated_our.json`. |
| [imo14_repair.json](data/imo14_repair.json) | 14 | The IMO repair inputs from `Geoformalizer_generated_our_IMO_unsolved14.json`. |

To check the size of a full benchmark, run the corresponding command below. Remove `--dry-run` to run the experiment.

```bash
DATASET=informal200 bash scripts/run_formalizer.sh --dry-run
BENCH=data/mg200_prover.json bash scripts/run_prover.sh --dry-run
BENCH=data/imo14_repair.json bash scripts/run_prover_repair.sh --dry-run
```

For custom inputs, put the problems in a JSON `problems` array. The formalizer also accepts JSONL with one problem per line. It reads the problem text from `informal`, `problem`, or `problem_nl`. The example below works with all three launchers. Pass the file path via `DATASET` for formalization or `BENCH` for proving.

```json
{
  "problems": [
    {
      "id": "mechgeo_half_positive_example",
      "informal": "Prove that one half is positive.",
      "lean": "theorem mechgeo_half_positive_example : (1 / 2 : ℝ) > 0 := by sorry"
    }
  ]
}
```

## Interpreting results

- **Statement type-checking.** The `typecheck` section of `summary.json` reports how many generated statements Lean accepted. A statement can pass with a `by sorry` proof placeholder. Inspect `samples.jsonl` for generation and faithfulness results and `typecheck.jsonl` for Lean outcomes.
- **Faithfulness.** The default score is `0.7 × judge score + 0.3 × point-name coverage`. Coverage is the fraction of point names in the formalization that also appear in the problem text. The launcher uses a threshold of `0.6`. A judge score below `0.3` caps the combined score at `0.3`. Structural checks also flag degenerate statements. If the requested judge returns no valid verdict, the launcher records `judge_error`, reports the error count in the summary, and exits with a nonzero status.
- **Polynomial equivalence.** The optional `--metric polyeq` compares the algebraic constraints of a generated statement with those of a reference statement. It returns `undetermined` when extraction is incomplete or the comparison requires order inequalities.
- **Strict proofs.** `proved` counts original statements whose proofs pass Lean's checks, contain no proof placeholders, and use only allowed axioms. The prover strips comments from the input before showing it to the agent, since comments can contain the informal problem or a solution. The final verifier runs in Bubblewrap with networking disabled and a temporary home directory.
- **Statement repair.** For a repair to count toward `proved_repaired`, Lean must verify a refutation of the original statement, a proof of the repaired statement, and a witness that its hypotheses can all hold for a single choice of parameters. `proved_total` is the sum of `proved` and `proved_repaired`. Cases supported only by a computer algebra diagnostic or missing a witness are excluded from that total. Whether a repair captures the original problem still requires a separate assessment.

The prover benchmarks preserve the Lean statements used in the submission. This release corrects how the formalizer types real-number literals and scores faithfulness. Regenerating statements or rerunning verification can therefore give different results from the submission. When comparing runs, record the input file, model, time budget, and code revision.

## Outputs and resuming runs

By default, each run creates a new directory under `results/` and prints its path. To resume a run, set `OUT` to that directory and repeat the original command with the same problem selection and settings. For example, running the following command twice reuses the saved result.

```bash
OUT=results/mg200-one BENCH=data/mg200_prover.json WORKERS=1 \
  MODEL='<Codex model>' bash scripts/run_prover.sh --limit 1
```

Each run directory contains a `run-config.json` with the settings and an input fingerprint. Use a new directory when you change the model, problem selection, or other settings that affect the results. Only one process can use a run directory at a time.

The prover writes per-problem results to `results/` within the run directory, Lean work files to `work/`, and aggregate results to `summary.json`. It stores agent credentials and resumable sessions in the user's private `~/.mechgeo/sessions/` directory.

## License and data sources

MechGeo's own code is licensed under the [Apache License 2.0](LICENSE). Problem statements and other third-party material in `data/` remain subject to their respective source licenses.

The 200-problem benchmark includes 22 problems tagged `PriminaryBench`, 43 tagged `IMOBench`, 77 tagged `LeanGeoBench_GeoTheorem`, and 58 tagged `OmniGeometry`. The data files preserve the source tags. Check the relevant source's license and attribution requirements before reusing or redistributing its problems. Lean, Mathlib, DSLean, and other dependencies have their own licenses.
