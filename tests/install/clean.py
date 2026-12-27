"""Smoke-test the register-contract wheel outside the checkout on Linux."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile


def check(wheel, *, emit_only=False, require_arm64=False):
    host = platform.machine()
    if platform.system() != "Linux" or (require_arm64 and host != "aarch64"):
        raise SystemExit(f"unexpected host: {platform.system()} {host}")
    root = Path(__file__).resolve().parents[2]
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env["PYTHONNOUSERSITE"] = "1"
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name in ("bigger.elf", "bigger.c"):
            shutil.copyfile(root / "examples" / name, work / name)
        bindir = work / "venv/bin"
        subprocess.run([sys.executable, "-I", "-m", "venv", work / "venv"],
                       cwd=work, env=env, check=True)
        subprocess.run([bindir / "python", "-I", "-m", "pip", "--isolated",
                        "install", "--no-index", "--no-deps", wheel],
                       cwd=work, env=env, check=True)
        cli = [bindir / "arm2lean"]
        if not emit_only:
            subprocess.run([*cli, "doctor", "--prepare"], cwd=work, env=env, check=True)
        action = "emit" if emit_only else "verify"
        subprocess.run([*cli, action, "bigger.elf", "--symbol", "bigger",
                        "--contracts", "bigger.c", "--output", "Bigger.lean",
                        "--report", "result.json"], cwd=work, env=env, check=True)
        report = json.loads((work / "result.json").read_text())
        expected = {
            "status": "unchecked" if emit_only else "verified",
            "contract": "result == max(w0, w1)",
            "elf_sha256": sha256((work / "bigger.elf").read_bytes()).hexdigest(),
            "proof_sha256": sha256((work / "Bigger.lean").read_bytes()).hexdigest(),
        }
        for key, value in expected.items():
            if report.get(key) != value:
                raise SystemExit(f"unexpected {key} in result")
        print(host, action, expected["status"], "wheel", sha256(wheel.read_bytes()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wheel", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--emit-only", action="store_true")
    mode.add_argument("--require-arm64", action="store_true")
    args = parser.parse_args()
    check(args.wheel.resolve(strict=True), emit_only=args.emit_only,
          require_arm64=args.require_arm64)
