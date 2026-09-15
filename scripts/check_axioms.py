#!/usr/bin/env python3
"""Axiom-cleanliness gate for the headline results.

`LandauDamping/Meta/AxiomsAudit/{Core,Limit,GlobalData}.lean` hold one
`#print axioms` line per headline result, behind the zero-declaration re-export
shell `LandauDamping/Meta/AxiomsAudit.lean` (`DEC-P23-audit-file-split`; the
single file had passed `check_file_sizes.py`'s 1 500-line hard cap).
**Building those files is not a gate**: `#print axioms` emits an *info* message,
so `lake build LandauDamping.Meta.AxiomsAudit` exits 0 even when a line reads
`depends on axioms: [sorryAx]`. Verified locally -- a theorem proved by `sorry`
prints `'dirty' depends on axioms: [sorryAx]` and `lean` still exits 0.

This script makes the audit real. For each audit file it

  1. reads the `#print axioms <name>` lines out of the file to learn which
     names are *expected* to be reported,
  2. runs `lake env lean` on the file and parses the reported axiom sets,

and then, over the union of all files, it

  3. fails if any reported set contains an axiom outside the allowed three, and
  4. fails if any expected name went unreported.

Step 4 matters as much as step 3: without it, deleting a `#print axioms` line
(or typoing a name so the elaborator errors out) would quietly shrink the audit
while keeping CI green.

⚠ The shell itself carries no `#print axioms` line and is deliberately NOT in the
default list: pointing the gate at it would enumerate zero expected names and pass.

Exit 0 if every headline result reduces to `propext` / `Classical.choice` /
`Quot.sound` (or to no axioms at all), 1 otherwise.

Usage:  python3 scripts/check_axioms.py [path/to/AxiomsAudit.lean ...]

⚠ This script is shared with the sibling repository `AnalysisBase`; the two copies
are meant to be identical apart from `DEFAULT_AUDITS` and the module names in this
docstring. They silently drifted for several packets (AGENTS.md, known issues).
**If you edit one, edit both.**
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

DEFAULT_AUDITS = [
    Path("LandauDamping/Meta/AxiomsAudit/Core.lean"),
    Path("LandauDamping/Meta/AxiomsAudit/Limit.lean"),
    Path("LandauDamping/Meta/AxiomsAudit/GlobalData.lean"),
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

PRINT_RE = re.compile(r"^#print\s+axioms\s+(\S+)\s*$", re.M)
# The name is captured greedily up to the fixed suffix, NOT as `[^']+`. Lean reports a declaration
# whose name ends in a prime as `'Foo.bar'' depends on axioms: [...]`, and `[^']+` stops at that
# inner quote, so the line never matches and the declaration is reported as "expected in the audit
# but never reported" -- i.e. **this gate silently could not audit any primed declaration at all.**
# Found at the P08 audit, on `LandauDamping.abs_symbolB_sub_commutator_le'`; primed variants are a
# normal Lean idiom, so this was a standing blind spot rather than a one-off. `.` does not match a
# newline, so the greedy capture cannot run past the end of its own line.
DEPENDS_RE = re.compile(r"'(?P<name>.+)' depends on axioms: \[(?P<axioms>[^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"'(?P<name>.+)' does not depend on any axioms")


def main() -> None:
    audits = [Path(a) for a in sys.argv[1:]] or DEFAULT_AUDITS

    expected: list[str] = []
    reported: dict[str, set[str]] = {}

    for audit in audits:
        if not audit.is_file():
            print(f"FAIL: audit file not found: {audit}", file=sys.stderr)
            raise SystemExit(1)

        text = audit.read_text(encoding="utf-8")
        names = PRINT_RE.findall(text)
        if not names:
            print(f"FAIL: {audit} contains no `#print axioms` lines.", file=sys.stderr)
            raise SystemExit(1)
        expected.extend(names)

        proc = subprocess.run(
            ["lake", "env", "lean", str(audit)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        # Lean prints diagnostics to stdout, but parse both streams so a `lake` that
        # redirects differently cannot make the audit silently report nothing.
        out = (proc.stdout or "") + "\n" + (proc.stderr or "")

        for m in DEPENDS_RE.finditer(out):
            axioms = {a.strip() for a in m.group("axioms").split(",") if a.strip()}
            reported[m.group("name")] = axioms
        for m in NO_AXIOMS_RE.finditer(out):
            reported[m.group("name")] = set()

        if proc.returncode != 0:
            # A nonzero exit makes the enumeration below inconclusive: the run may have been killed
            # part-way (SIGTERM/143 from a `timeout`, host memory pressure) so the names it did not
            # reach look "missing" when nothing is wrong with them. Report a RUN failure and stop --
            # a partial kill enumerating 12 clean theorems as defects is precisely the "a timeout is
            # not a failure, never record one as a build failure" trap in AGENTS.md. A genuinely
            # dirty axiom does NOT come through here: `#print axioms [sorryAx]` exits 0 (measured).
            print(
                f"AXIOM AUDIT DID NOT COMPLETE on {audit}: `lake env lean` exited "
                f"{proc.returncode} after reporting {len(reported)} result(s) in total. This is a "
                f"run failure, not an axiom failure -- re-run with a longer timeout before "
                f"believing it.",
                file=sys.stderr,
            )
            print(f"  - {(proc.stderr or '').strip()[:400]}", file=sys.stderr)
            raise SystemExit(1)

    failures: list[str] = []

    # A `#print axioms Foo.bar` reports the resolved name, which may be shorter than
    # what was written when the audit file has an `open`; match on suffix.
    for name in expected:
        hit = name if name in reported else next(
            (r for r in reported if r == name or r.endswith("." + name.split(".")[-1])), None
        )
        if hit is None:
            failures.append(f"{name}: expected in the audit but never reported")
            continue
        dirty = reported[hit] - ALLOWED
        if dirty:
            failures.append(f"{hit}: depends on {', '.join(sorted(dirty))}")

    if failures:
        print(f"AXIOM AUDIT FAILED: {len(failures)} problem(s):", file=sys.stderr)
        for f in failures:
            print(f"  - {f}", file=sys.stderr)
        raise SystemExit(1)

    print(
        f"AXIOM AUDIT OK: {len(expected)} headline result(s) across {len(audits)} audit file(s), "
        f"each reducing to propext / Classical.choice / Quot.sound."
    )


if __name__ == "__main__":
    main()
