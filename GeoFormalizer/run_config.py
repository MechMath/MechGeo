"""Keep results from different experiment configurations in separate directories."""

import fcntl
import hashlib
import json
import tempfile
from contextlib import contextmanager
from pathlib import Path


def fingerprint(data):
    encoded = json.dumps(data, sort_keys=True, ensure_ascii=False).encode()
    return hashlib.sha256(encoded).hexdigest()


def write_json(path, data):
    # Each result has one writer under the run lock. Rename on the same disk.
    pending = path.with_suffix(".tmp")
    pending.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    pending.replace(path)


@contextmanager
def open_run(root, kind, out, args, inputs):
    results = root / "results"
    if out is None:
        results.mkdir(exist_ok=True)
        out = Path(tempfile.mkdtemp(prefix=f"{kind}-", dir=results))
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    # Keep credentials and machine-specific scheduling choices out of the manifest.
    ignored = {"key_file", "out_dir", "dataset", "bench", "dry_run", "workers",
               "check_workers", "retry_failed"}
    settings = {k: v for k, v in vars(args).items() if k not in ignored}
    for k, v in settings.items():
        if isinstance(v, Path):
            settings[k] = hashlib.sha256(v.read_bytes()).hexdigest()
    config = {"version": 1, "driver": kind, "settings": settings,
              "input_sha256": fingerprint(inputs)}
    with (out / ".run.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit(f"Another process is using {out}") from None
        manifest = out / "run-config.json"
        if manifest.exists():
            saved = json.loads(manifest.read_text())
            if kind == "formalizer" and saved.get("driver") == kind:
                # Earlier manifests recorded extraction settings even for typecheck-only runs.
                for key in ("extract_timeout", "algebra_timeout", "gold_mode"):
                    saved["settings"].pop(key, None)
            if saved != config:
                raise SystemExit(f"Incompatible run configuration in {out}. Choose a new OUT.")
        else:
            if any(p not in (Path(lock.name), manifest.with_suffix(".tmp")) for p in out.iterdir()):
                raise SystemExit(f"Existing output has no run manifest: {out}. Choose a new OUT.")
            write_json(manifest, config)
        yield out
