#!/usr/bin/env python3
"""Strict project checks. Development checks never certify the release claim."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ENTRY = Path("WMI.lean")
PROJECT = Path("WMI")
VENDOR = Path("OAI")
MANIFEST = Path("sources.sha256")
RELEASE = Path("scripts/Release.lean.in")
PINS = [Path("lean-toolchain"), Path("lakefile.toml"), Path("lake-manifest.json")]


def stop(message: str) -> None:
    raise SystemExit("replay: " + message)


def files() -> list[Path]:
    sources = [ENTRY, *sorted(PROJECT.rglob("*.lean"))]
    if len(sources) <= 1:
        stop("no WMI modules")
    if VENDOR.is_dir():
        sources.extend(sorted(VENDOR.rglob("*.lean")))
    return sources


def digest(sources: list[Path]) -> str:
    audited = [*sources, *PINS, Path("replay.sh"),
               Path("scripts/replay.py"), Path("scripts/Audit.lean"), RELEASE]
    if VENDOR.is_dir():
        audited.extend([Path("LICENSES/OAI-ORIGIN"), Path("LICENSES/OAI-Apache-2.0.txt")])
    lines = []
    for p in sorted(audited):
        if not p.is_file() or p.is_symlink():
            stop(f"missing or non-regular proof input: {p}")
        lines.append(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.as_posix()}\n")
    return "".join(lines)


def run(*args: str, capture: bool = False, source: str | None = None) -> str:
    print("+", *args, flush=True)
    proc = subprocess.run(args, stdout=subprocess.PIPE if capture else None,
                          encoding="utf-8", errors="replace", input=source)
    if capture:
        print(proc.stdout, end="", flush=True)
    if proc.returncode:
        stop(f"{args[0]} exited {proc.returncode}")
    return proc.stdout or ""


def audit(log: str, sources: list[Path]) -> None:
    rows = re.findall(r"^WMI-AUDIT (\S+) (\d+) (\d+)$", log, re.MULTILINE)
    modules = {name for name, _, _ in rows}
    expected = {".".join(p.with_suffix("").parts) for p in sources}
    if missing := expected - modules:
        stop("files outside WMI import closure: " + ", ".join(sorted(missing)))
    if stale := modules - expected:
        stop("imported modules without source: " + ", ".join(sorted(stale)))
    if len(modules) != len(rows):
        stop("duplicate audit markers")
    thms = sum(int(t) for _, _, t in rows)
    if any(name == "WMI" and int(c) for name, c, _ in rows):
        stop("keep WMI.lean import-only; put declarations in WMI submodules")
    if not thms:
        stop("project contains no theorem declarations")
    print(f"Checked axiom dependencies: {len(rows)} modules, "
          f"{sum(int(c) for _, c, _ in rows)} declarations, "
          f"{thms} theorem declarations (includes generated declarations).", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="replay the full imported environment from an empty Lean kernel")
    parser.add_argument("--release", action="store_true",
                        help="also require pinned sources, the exact public theorem and --fresh")
    parser.add_argument("--manifest", action="store_true",
                        help="only write the proof-input checksum inventory to stdout")
    args = parser.parse_args()
    os.chdir(ROOT)
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    sources = files()
    before = digest(sources)
    if args.manifest:
        if args.release or args.fresh:
            parser.error("--manifest only creates the inventory; do not combine with a check")
        print(before, end="")
        return
    if args.release and not MANIFEST.is_file():
        stop("release requires sources.sha256")
    if MANIFEST.exists() and MANIFEST.read_bytes() != before.encode():
        stop("proof-input checksums or file list changed")
    pin = PINS[0].read_text().strip().split(":v")[-1]
    version = run("lake", "env", "lean", "--version", capture=True)
    if not re.search(r"Lean \(version " + re.escape(pin) + r"[,)]", version):
        stop("Lean version does not match lean-toolchain")
    run("lake", "--rehash", "build")
    lean = ("lake", "env", "lean", "-j1", "-DwarningAsError=true")
    run(*lean, str(ENTRY))
    audit(run(*lean, "scripts/Audit.lean", capture=True), sources)
    if args.release:
        run(*lean, "--stdin", source=RELEASE.read_text(encoding="utf-8"))
    if args.fresh or args.release:
        # This replay subsumes the project-only replay and also checks the
        # imported dependency closure in a single kernel environment.
        run("lake", "env", "leanchecker", "-v", "--fresh", "WMI")
    else:
        # A bare WMI argument schedules one replay task per module. Avoid
        # materializing many independent copies of the whole import graph.
        targets = [".".join(p.with_suffix("").parts) for p in sources
                   if p.parts[0] == "WMI"]
        for start in range(0, len(targets), 2):
            run("lake", "env", "leanchecker", "-v", *targets[start:start + 2])
    if before != digest(files()):
        stop("source tree changed during replay")
    if args.release:
        print("Release statement and project checks passed.")
    else:
        print("Development checks passed. This is NOT a release theorem check.")


if __name__ == "__main__":
    try:
        main()
    except OSError as e:
        sys.exit(f"replay: {e}")
