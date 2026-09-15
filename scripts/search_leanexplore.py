#!/usr/bin/env python3
from __future__ import annotations

import argparse
import json
import subprocess
import sys

MAX_CHARS = 12_000


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("query", help="Natural-language or Lean-ish search query.")
    parser.add_argument("-n", "--limit", type=int, default=10)
    args = parser.parse_args()

    cmd = [
        "lean-explore",
        "search",
        args.query,
        "--limit",
        str(args.limit),
    ]

    try:
        proc = subprocess.run(cmd, text=True, capture_output=True, check=False)
    except FileNotFoundError:
        raise SystemExit(
            "lean-explore is not installed. Install only if explicitly authorized: "
            "pip install lean-explore"
        )

    out = proc.stdout.strip()
    err = proc.stderr.strip()

    if proc.returncode != 0:
        print(err or out or f"lean-explore failed with code {proc.returncode}", file=sys.stderr)
        raise SystemExit(proc.returncode)

    if len(out) > MAX_CHARS:
        out = out[:MAX_CHARS] + "\n\n[truncated]"

    print(out or "[no matches]")


if __name__ == "__main__":
    main()