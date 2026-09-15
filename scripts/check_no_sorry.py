#!/usr/bin/env python3
"""Scan Lean sources for forbidden proof placeholders — in CODE, not comments.

Flags, on comment-stripped code lines:
  - `sorry`, `admit`               (proof holes)
  - `axiom`, `unsafe`              (custom axioms / unsafe declarations)
  - `native_decide`                (kernel-trust escape)
  - `set_option autoImplicit true` (hygiene escape)

Lean comments (`--` line, and nestable `/- ... -/` / `/-! ... -/` block comments)
are stripped before matching, so docstrings may freely discuss "sorry"/"axiom".
This fixes the false positive that made the analogous TestProject gate fail on
its own axiom-audit file.

Exit 0 if clean, 1 if any forbidden token is found, 2 if no files scanned.
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

DEFAULT_ROOTS = [Path("LandauDamping")]

BAD = re.compile(
    r"\b(sorry|admit|axiom|unsafe|native_decide)\b"
    r"|set_option\s+autoImplicit\s+true"
)


def strip_comments(text: str) -> list[str]:
    """Return per-line code with comments removed, preserving the line count."""
    out: list[str] = []
    depth = 0
    for line in text.splitlines():
        buf: list[str] = []
        i, n = 0, len(line)
        while i < n:
            two = line[i:i + 2]
            if depth > 0:
                if two == "-/":
                    depth -= 1; i += 2; continue
                if two == "/-":
                    depth += 1; i += 2; continue
                i += 1; continue
            if two == "/-":            # opens block or doc comment (/-!)
                depth += 1; i += 2; continue
            if two == "--":            # line comment: rest of line is comment
                break
            buf.append(line[i]); i += 1
        out.append("".join(buf))
    return out


def lean_files_under(path: Path) -> list[Path]:
    if path.is_file() and path.suffix == ".lean":
        return [path]
    if path.is_dir():
        return sorted(path.rglob("*.lean"))
    return []


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="*",
                        help="Lean files/dirs to scan (default: AnalysisBase/).")
    args = parser.parse_args()

    roots = [Path(p) for p in args.paths] if args.paths else DEFAULT_ROOTS
    files: list[Path] = []
    for root in roots:
        files.extend(lean_files_under(root))
    files = sorted(set(files))

    if not files:
        print("No Lean files found to scan.", file=sys.stderr)
        raise SystemExit(2)

    ok = True
    for path in files:
        try:
            text = path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            text = path.read_text()
        for i, code in enumerate(strip_comments(text), start=1):
            if BAD.search(code):
                print(f"{path}:{i}: forbidden token: {code.strip()}")
                ok = False

    raise SystemExit(0 if ok else 1)


if __name__ == "__main__":
    main()
