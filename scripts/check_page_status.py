#!/usr/bin/env python3
"""Page-status gate: a module page marked `production` must not hide a conditional
theorem.

THE CRITERION, established at the Stage-7 close and applied corpus-wide here:

    `production` iff the module assumes nothing.
    `partial`    when its mathematical content is conditional on an undischarged
                 hypothesis.

Page status and row status answer DIFFERENT questions -- module maturity versus
fidelity to the source -- so `partial` rows do not by themselves demote a page. A
page whose rows record a *representation* or *scope* divergence (`Carrier/Graph`'s
`g`-parametrization; `NeumannSeries`' fixed exponent `p = 2`) is correctly
`production`: nothing there is conditional, the theorems are unqualified. A page
whose theorems take an undischarged hypothesis as an argument is not -- that was
`CarrierBridge`, which read `production` through five slices while all three of its
theorems took the physical recovery as data.

WHAT "UNDISCHARGED" MEANS -- SHARPENED AT STAGE-8 SLICE 3, BY APPLYING IT.

The criterion above could not settle the five pages slice 3 had to read, because
it does not say whose job the discharging is. `CarrierBridge` could not expose the
ambiguity: its `hdom` was BOTH taken as an argument AND never supplied anywhere, so
either reading demoted it. `DecayTransfer` and `SummaryExport` separate the two, and
the separation matters -- they take hypotheses of the same syntactic shape with
opposite standing. The test that decides them:

    Does the repo contain a proof of the hypothesis for a concrete instance?

    YES -> the conditionality is REUSABILITY. The theorem is stated for an
           arbitrary object so it can be applied to more than one; the case that
           matters is proved and closes. `SummaryExport`'s `hρ` (`A·‖ρ‖ ∈ L²`) is
           `NeumannSeries.memLp_A_rhoNeumann` verbatim at `ρ = rhoNeumann`, and
           `GaussianMain.K_VP_rhoNeumann_Xnorm_bound` states the conclusion with no
           `hρ` at all. Correctly `production`.

    NO  -> the conditionality is a GAP, and possibly a vacuous one: nothing
           establishes the hypothesis is satisfiable, so nothing establishes the
           theorem says anything. `DecayTransfer`'s `hR` (the a-priori weighted sup
           bound) has no witness in this repo, and the three theorems carrying it
           have no consumers outside their own file. Demoted to `partial` at slice 3.

Note which way this cuts: the sharpened test demotes strictly FEWER pages than the
loose reading, so it had to be checked against the case that motivated the gate.
`CarrierBridge` still fails it -- nothing constructs a `physRep` satisfying `hdom` --
which is the point. A test that exonerated the defect it was built for would be
worthless.

The vacuity clause is the operative half. `hvolt` ("ρ solves the Volterra equation")
is also an argument, also undischarged in `DecayTransfer` itself, and does NOT demote
anything: Paper A states it as a standing hypothesis, so assuming it is transcription,
and `NeumannSeries.rhoNeumann_solves_volterra` witnesses it besides. A hypothesis the
SOURCE also assumes is never a demotion. Only one the source DISCHARGES and the Lean
does not can be.

WHY THIS NEEDS A HUMAN AND AN ALLOWLIST. "Assumes nothing" is not decidable from
the page: it is a statement about what the Lean theorems quantify over. So this
script cannot classify -- it can only insist that every `production` page carrying
`partial` rows has been *looked at*, and that the verdict is written down. New
drift fails the gate; the reviewed set passes with its reason on the record.

Allowlist: Docs/formalization_map/page_status_reviewed.txt
    <module_path>    <reason>
A reason beginning `PENDING` is a backlog marker: it warns and does not fail, so
the gate can land before the backlog is worked. See the Stage-8 blueprint, slice 3.

Usage:
    python scripts/check_page_status.py            # gate
    python scripts/check_page_status.py --list     # print the current offenders
"""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import formalization_index as fx  # the REAL page parser; do not write a second one

REVIEWED = os.path.join(fx.FMAP_DIR, "page_status_reviewed.txt")


def load_reviewed():
    """module_path -> reason. Missing file => empty."""
    out = {}
    if not os.path.isfile(REVIEWED):
        return out
    with open(REVIEWED, "r", encoding="utf-8") as f:
        for line in f:
            line = line.split("#", 1)[0].strip()
            if not line:
                continue
            parts = line.split(None, 1)
            out[parts[0]] = (parts[1].strip() if len(parts) > 1 else "")
    return out


def offenders(entries):
    """[(module_path, n_partial, n_rows)] for `production` pages with partial rows."""
    out = []
    for e in entries:
        if e.get("status") != "production":
            continue
        rows = e.get("alignment", [])
        npart = sum(1 for r in rows if (r.get("status") or "").strip() == "partial")
        if npart:
            out.append((e.get("module_path", e.get("page", "?")), npart, len(rows)))
    return sorted(out)


def main(argv):
    entries, parse_errors = fx.load_entries()
    if parse_errors:
        for e in parse_errors:
            print("FAIL parse: %s" % e)
        return 1

    offs = offenders(entries)
    reviewed = load_reviewed()

    if "--list" in argv:
        print("`production` pages carrying `partial` rows: %d" % len(offs))
        for path, npart, nrows in offs:
            mark = reviewed.get(path)
            state = ("UNREVIEWED" if mark is None
                     else ("PENDING" if mark.upper().startswith("PENDING") else "reviewed"))
            print("  %-64s %d/%d  %s" % (path, npart, nrows, state))
        return 0

    unreviewed = [o for o in offs if o[0] not in reviewed]
    pending = [o for o in offs
               if o[0] in reviewed and reviewed[o[0]].upper().startswith("PENDING")]
    stale = [p for p in reviewed if p not in {o[0] for o in offs}]

    if unreviewed:
        print("PAGE-STATUS GATE FAILED -- %d `production` page(s) carry `partial` "
              "rows and have no recorded review:" % len(unreviewed))
        for path, npart, nrows in unreviewed:
            print("  %-64s %d/%d partial" % (path, npart, nrows))
        print("\nDecide each against the criterion at the top of this script, then\n"
              "either re-status the page or add a line to\n"
              "  %s\n"
              "with the reason it is correctly `production`."
              % os.path.relpath(REVIEWED, fx.REPO_ROOT))
        return 1

    if stale:
        print("PAGE-STATUS GATE FAILED -- %d allowlist entr(ies) no longer apply "
              "(the page is no longer `production`-with-`partial`-rows); remove "
              "them:" % len(stale))
        for p in sorted(stale):
            print("  %s" % p)
        return 1

    print("PAGE-STATUS GATE OK: %d `production` page(s) carry `partial` rows, all "
          "reviewed." % len(offs))
    for path, npart, nrows in pending:
        print("  PENDING REVIEW  %-58s %d/%d partial" % (path, npart, nrows))
    if pending:
        print("  ^ %d page(s) carry a PENDING marker -- backlog, not drift. "
              "Stage-8 slice 3." % len(pending))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
