#!/usr/bin/env python3
from __future__ import annotations

import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

LEAN_LIBS = [
    ROOT / ".lake/packages/Cli/.lake/build/lib/lean",
    ROOT / ".lake/packages/batteries/.lake/build/lib/lean",
    ROOT / ".lake/packages/Qq/.lake/build/lib/lean",
    ROOT / ".lake/packages/aesop/.lake/build/lib/lean",
    ROOT / ".lake/packages/proofwidgets/.lake/build/lib/lean",
    ROOT / ".lake/packages/importGraph/.lake/build/lib/lean",
    ROOT / ".lake/packages/LeanSearchClient/.lake/build/lib/lean",
    ROOT / ".lake/packages/plausible/.lake/build/lib/lean",
    ROOT / ".lake/packages/mathlib/.lake/build/lib/lean",
    # The shared analysis base: a Lake *path* dependency (`../AnalysisBase`), so
    # depending on the Lake version its oleans are found either under this repo's
    # packages dir or in the sibling checkout itself. Both are listed; missing or
    # empty entries are dropped by `existing_nonempty`.
    ROOT / ".lake/packages/AnalysisBase/.lake/build/lib/lean",
    ROOT.parent / "AnalysisBase/.lake/build/lib/lean",
    ROOT / ".lake/build/lib/lean",
]

DEFAULT_LEAN_SYSROOTS = [
    *( [Path(os.environ["LEAN_SYSROOT"])] if os.environ.get("LEAN_SYSROOT") else [] ),
    Path.home() / ".elan/toolchains/leanprover--lean4---v4.29.1/lib/lean",
    Path.home() / ".elan/toolchains/leanprover--lean4---v4.23.0-rc2/lib/lean",
]

DEFAULT_LEAN_EXES = [
    *( [Path(os.environ["LEAN_EXE"])] if os.environ.get("LEAN_EXE") else [] ),
    Path.home() / ".elan/toolchains/leanprover--lean4---v4.29.1/bin/lean.exe",
    Path.home() / ".elan/toolchains/leanprover--lean4---v4.23.0-rc2/bin/lean.exe",
    Path.home() / ".elan/bin/lean.exe",
    Path("lean"),
]

def existing_nonempty(paths: list[Path]) -> list[str]:
    return [str(p) for p in paths if str(p) and p.exists()]

def first_existing(paths: list[Path]) -> str:
    for p in paths:
        if str(p) and (p.exists() or str(p) == "lean"):
            return str(p)
    raise SystemExit("Could not find Lean executable. Set LEAN_EXE or install/configure elan.")

def module_name_from_path(path: Path) -> str:
    rel = path.with_suffix("")
    try:
        rel = rel.relative_to(ROOT)
    except ValueError:
        pass
    return ".".join(rel.parts)

def run(cmd: list[str], env: dict[str, str], timeout: int) -> int:
    print("+", " ".join(cmd))
    proc = subprocess.run(cmd, cwd=ROOT, env=env, text=True, timeout=timeout)
    return proc.returncode

def main() -> None:
    parser = argparse.ArgumentParser(
        description="Check only the Lean files/modules relevant to the current edit."
    )
    parser.add_argument(
        "targets",
        nargs="*",
        help=(
            "Lean files to check, e.g. PDE/HarmonicAnalysis/CylinderVelocityWeights.lean. "
            "If omitted, checks PDE/Scratch.lean if it exists, otherwise MyProject/Scratch.lean."
        ),
    )
    parser.add_argument("--timeout", type=int, default=300)
    parser.add_argument(
        "--skip-no-sorry",
        action="store_true",
        help="Do not run forbidden-token scan first.",
    )
    parser.add_argument(
        "--import-only",
        action="store_true",
        help="Check a temporary file importing each target as a module instead of checking the target file directly.",
    )
    args = parser.parse_args()

    lean_exe = first_existing(DEFAULT_LEAN_EXES)
    lean_path_parts = existing_nonempty(LEAN_LIBS)
    lean_path_parts.extend(existing_nonempty(DEFAULT_LEAN_SYSROOTS))

    env = os.environ.copy()
    if lean_path_parts:
        sep = ";" if os.name == "nt" else ":"
        env["LEAN_PATH"] = sep.join(lean_path_parts)

    targets = [Path(t) for t in args.targets]
    if not targets:
        if (ROOT / "PDE/Scratch.lean").exists():
            targets = [Path("PDE/Scratch.lean")]
        elif (ROOT / "MyProject/Scratch.lean").exists():
            targets = [Path("MyProject/Scratch.lean")]
        else:
            raise SystemExit(
                "No targets provided and no PDE/Scratch.lean or MyProject/Scratch.lean exists."
            )

    if not args.skip_no_sorry:
        rc = run(
            [sys.executable, "scripts/check_no_sorry.py", *map(str, targets)],
            env,
            args.timeout,
        )
        if rc != 0:
            raise SystemExit(rc)

    print("LEAN_PATH =", env.get("LEAN_PATH", ""))

    if args.import_only:
        imports = []
        for target in targets:
            if target.suffix != ".lean":
                raise SystemExit(f"--import-only target must be a .lean file: {target}")
            imports.append(f"import {module_name_from_path(target)}")

        code = "\n".join(imports) + "\n\n#check True\n"
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td) / "CheckImports.lean"
            tmp.write_text(code, encoding="utf-8")
            rc = run([lean_exe, str(tmp)], env, args.timeout)
            raise SystemExit(rc)

    for target in targets:
        if not target.exists():
            raise SystemExit(f"Target does not exist: {target}")
        rc = run([lean_exe, str(target)], env, args.timeout)
        if rc != 0:
            raise SystemExit(rc)

    raise SystemExit(0)

if __name__ == "__main__":
    main()
