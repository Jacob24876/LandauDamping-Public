#!/usr/bin/env python3
"""File-size discipline gate for AnalysisBase Lean sources.

The source repos (Armstrong's and the Landau-damping repo) all *documented* a
"small, layered files" policy but enforced it nowhere — and the Landau-damping
`HarmonicAnalysis/` corner drifted to a 7,404-line file as a result. This gate
makes the policy real:

  - WARN  at > 800 lines   (consider splitting into a subdirectory)
  - FAIL  at > 1500 lines  (hard cap)

Exit 0 if no file exceeds the hard cap (warnings do not fail), 1 otherwise.
"""
from __future__ import annotations

import sys
from pathlib import Path

WARN = 800
HARD = 1500
ROOT = Path("LandauDamping")


def main() -> None:
    files = sorted(ROOT.rglob("*.lean")) if ROOT.is_dir() else []
    if not files:
        print("No Lean files found to size-check.", file=sys.stderr)
        raise SystemExit(0)

    warnings: list[str] = []
    failures: list[str] = []
    for f in files:
        n = sum(1 for _ in f.open("r", encoding="utf-8", errors="replace"))
        if n > HARD:
            failures.append(f"{f}: {n} lines (> hard cap {HARD})")
        elif n > WARN:
            warnings.append(f"{f}: {n} lines (> soft cap {WARN}; consider splitting)")

    for w in warnings:
        print(f"WARN  {w}")
    for e in failures:
        print(f"FAIL  {e}")

    if failures:
        print(f"\n{len(failures)} file(s) exceed the {HARD}-line hard cap.", file=sys.stderr)
        raise SystemExit(1)
    print(f"OK: {len(files)} files, none over the {HARD}-line hard cap"
          f" ({len(warnings)} over the soft cap).")
    raise SystemExit(0)


if __name__ == "__main__":
    main()
