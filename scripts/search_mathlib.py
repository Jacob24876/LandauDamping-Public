#!/usr/bin/env python3
from __future__ import annotations

import argparse
import subprocess
from pathlib import Path


DEFAULT_ROOTS = [
    Path(".lake/packages/mathlib/Mathlib"),
    Path(".lake/packages/std/Std"),
]

MAX_CHARS = 12_000


def existing_roots() -> list[str]:
    roots = [str(p) for p in DEFAULT_ROOTS if p.exists()]
    if not roots:
        raise SystemExit(
            "Could not find .lake/packages/mathlib/Mathlib. "
            "Run this from the Lake project root after fetching mathlib."
        )
    return roots


def run_rg(query: str, regex: bool, context: int, max_count: int | None) -> str:
    pattern = query if regex else rf"{query}"

    cmd = [
        "rg",
        "-n",
        "-C",
        str(context),
        "--glob",
        "*.lean",
    ]

    if not regex:
        cmd.append("-F")

    if max_count is not None:
        cmd += ["-m", str(max_count)]

    cmd += [pattern, *existing_roots()]

    proc = subprocess.run(cmd, text=True, capture_output=True)

    out = proc.stdout.strip()
    err = proc.stderr.strip()

    if not out and err:
        return err

    if len(out) > MAX_CHARS:
        out = out[:MAX_CHARS] + "\n\n[truncated]"
    return out or "[no matches]"


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("query", help="Text or regex to search for.")
    parser.add_argument("--regex", action="store_true", help="Treat query as regex.")
    parser.add_argument("-C", "--context", type=int, default=2)
    parser.add_argument("-m", "--max-count", type=int, default=40)
    args = parser.parse_args()

    print(run_rg(args.query, args.regex, args.context, args.max_count))


if __name__ == "__main__":
    main()