"""Generate and check a certificate without ever executing the input ELF."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from .elf import Image
from .proof import annotation, certificate

ROOT = Path(__file__).resolve().parents[1]
if not (ROOT / "Arm2Lean.lean").is_file():
    ROOT = ROOT / "arm2lean_model"


def save(path: Path, text: str):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", dir=path.parent, delete=False) as f:
        try:
            f.write(text)
            f.close()
            os.replace(f.name, path)
        finally:
            Path(f.name).unlink(missing_ok=True)


def lake(*args):
    result = subprocess.run(["lake", *args], cwd=ROOT, capture_output=True, text=True)
    if result.returncode:
        raise ValueError((result.stdout + result.stderr).strip() or "Lake failed")
    return result.stdout


def scan(image: Image) -> list:
    entries = []
    for name in sorted(image.symbols):
        try:
            entries.append(image.extract(name).metadata())
        except ValueError as error:
            entries.append(dict(symbol=name, rejected=str(error)))
    return entries


def run(args, report):
    image = Image(args.elf.read_bytes())
    report.update(elf_sha256=image.digest)
    if args.action == "scan":
        report.update(status="inventory", functions=scan(image))
        return
    func = image.extract(args.symbol)
    report.update(func.metadata())
    contract = args.contract
    if args.contracts:
        contract = annotation(args.contracts.read_text(encoding="utf-8"), args.symbol)
    report.update(contract=contract)
    source = certificate(func, image.digest, contract)
    if args.action == "verify":
        lake("build", "Arm2Lean")
        with tempfile.TemporaryDirectory() as tmp:
            check = Path(tmp) / "Certificate.lean"
            check.write_text(source, encoding="utf-8")
            report["lean"] = lake("env", "lean", "-DwarningAsError=true", str(check)).strip()
    save(args.output, source)
    report.update(status="verified" if args.action == "verify" else "unchecked",
                  output=str(args.output), proof_sha256=sha256(source.encode()).hexdigest())


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv and argv[0] in ("ports", "rattle", "linked"):
        module = {"ports":"campaign.prove", "rattle":"campaign.rattle", "linked":"campaign.machine"}[argv[0]]
        if not (Path.cwd()/"campaign"/(module.split(".")[-1]+".py")).is_file():
            print("Run this command from an ARM2Lean checkout with benchmark dependencies.",file=sys.stderr)
            return 2
        return subprocess.call([sys.executable, "-m", module, *argv[1:]])
    parser = argparse.ArgumentParser(prog="arm2lean",
        epilog="Checkout commands include linked for instruction proofs, ports for expressions and rattle for .rt input.")
    commands = parser.add_subparsers(dest="action", required=True)
    doctor = commands.add_parser("doctor", help="check the Lean toolchain")
    doctor.add_argument("--prepare", action="store_true", help="build Arm2Lean")
    for action, help_text in [("scan", "inventory function symbols without proof"),
                              ("emit", "generate an unchecked Lean file"),
                              ("verify", "publish a certificate only if Lean accepts it")]:
        command = commands.add_parser(action, help=help_text)
        command.add_argument("elf", type=Path)
        command.add_argument("--report", type=Path, help="also save the JSON result")
        if action != "scan":
            command.add_argument("--symbol", required=True)
            command.add_argument("--output", type=Path, required=True)
            group = command.add_mutually_exclusive_group(required=True)
            group.add_argument("--contract", help="e.g. 'result == max(w0, w1)'")
            group.add_argument("--contracts", type=Path, help="source with //@ arm2lean annotations")
    args = parser.parse_args(argv)
    report = dict(action=args.action, status="failed")
    try:
        if args.action == "doctor":
            print(lake("env", "lean", "--version").strip())
            if args.prepare:
                print(lake("build", "Arm2Lean").strip())
            return 0
        paths = [p.resolve() for p in vars(args).values() if isinstance(p, Path)]
        if len(paths) != len(set(paths)):
            raise ValueError("use distinct input, output and report paths")
        try:
            run(args, report)
        except (OSError, ValueError) as error:
            report.update(error=str(error))
        text = json.dumps(report, indent=2, sort_keys=True) + "\n"
        if args.report:
            save(args.report, text)
        print(text, end="")
        return int(report["status"] == "failed")
    except (OSError, ValueError) as error:
        print(f"arm2lean: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
