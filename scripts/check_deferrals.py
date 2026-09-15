#!/usr/bin/env python3
"""Deferral-register gate.

`_formalization/deferrals.yaml` is the enforced index over what this project has knowingly
postponed. Prose channels (module-page "Deferred tasks", the staging plan's Debt register, the
promotion ledger) hold the *reasoning*; this gate holds the register to three things prose cannot
be held to:

  1. **Schema.** Unknown keys, bad statuses and missing required fields fail. A register nobody can
     parse is a fifth prose channel.
  2. **Non-staleness.** Every `channel:` file must exist and still contain its literal anchor, and
     every `evidence:` entry must still name a file that exists or a declaration some module page
     declares. This is what catches the "stale until re-checked" class: a deferral whose subject was
     renamed or deleted is worse than no deferral, because it reads as live.
  3. **Triggers.** A `grep` trigger says what would end the deferral. When it fires while the item
     is still `open`, this exits nonzero. That is the whole point: the project has measured that a
     deferral which nothing enforces gets lost (the axiom audit sat unwritten in CONTRIBUTING.md for
     four slices), while `alignment:` rows never do, because `check` fails without them.

Usage:
    python3 scripts/check_deferrals.py                  # full gate; CI runs this
    python3 scripts/check_deferrals.py --relevant <path>...   # list open items touching these paths
    python3 scripts/check_deferrals.py --list           # one line per open item

`--relevant` is the form the formalization pipeline uses. Scope matters: a list of two items
touching the module you are about to edit gets read; a list of twenty-five does not.
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

# Titles and `why` text contain mathematics (`ε`, `ℓ^q`, en dashes). Windows consoles default to
# cp1252, which raises UnicodeEncodeError mid-print — and `--list`/`--relevant` are precisely the
# paths a local contributor uses. Force UTF-8 rather than sanitising the register's prose.
for _stream in (sys.stdout, sys.stderr):
    try:
        _stream.reconfigure(encoding="utf-8")
    except (AttributeError, ValueError):  # pragma: no cover - non-reconfigurable stream
        pass

try:
    import yaml
except ImportError:  # pragma: no cover
    print("FAIL: pyyaml is required (`pip install pyyaml`)", file=sys.stderr)
    raise SystemExit(1)

REGISTER = Path("_formalization/deferrals.yaml")
PAGES = Path("Docs/formalization_map/modules")

ALLOWED_KEYS = {
    "id", "title", "why", "channel", "status", "owner", "trigger", "evidence",
    # Optional. Declarations the entry asserts are NOT yet landed; `check_claims_absent`
    # fails when one of them appears in the index. See that function for why it exists.
    "claims_absent",
}
REQUIRED_KEYS = {"id", "title", "why", "channel", "status", "owner"}
ALLOWED_STATUS = {"open", "standing", "closed"}
TRIGGER_KEYS = {"kind", "pattern", "paths", "expect", "when", "each"}
IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z_0-9'!?ₐ-ₜ₀-₉.]*$")


def module_page_declarations() -> set[str]:
    """Every identifier named by a `## Main …` bullet, i.e. what `formalization_index` indexes."""
    decls: set[str] = set()
    if not PAGES.is_dir():
        return decls
    bullet = re.compile(r"^-\s+`([^`]+)`")
    for page in PAGES.glob("*.md"):
        in_main = False
        for line in page.read_text(encoding="utf-8").splitlines():
            if line.startswith("## "):
                in_main = line.startswith("## Main")
                continue
            if in_main:
                m = bullet.match(line)
                if m:
                    for part in m.group(1).split(","):
                        name = part.strip().strip("`")
                        if IDENT_RE.match(name):
                            decls.add(name)
                # a grouped bullet may name several on the same line
                for extra in re.findall(r"`([^`]+)`", line[m.end():] if m else ""):
                    if IDENT_RE.match(extra):
                        decls.add(extra)
    return decls


def iter_paths(globs: list[str]) -> list[Path]:
    out: list[Path] = []
    for g in globs:
        # Path.glob does not accept a leading directory in the pattern portably; use rglob on the
        # first literal segment when the glob is recursive.
        if "**" in g:
            head, _, tail = g.partition("**/")
            base = Path(head) if head else Path(".")
            if base.is_dir():
                out.extend(p for p in base.rglob(tail) if p.is_file())
        else:
            for p in Path(".").glob(g):
                if p.is_file():
                    out.append(p)
                elif p.is_dir():
                    # A bare directory means "everything under it". Measured 2026-08-14: five
                    # entries wrote `paths: [LandauDamping]` and, because the old code kept only
                    # `is_file()` matches, their grep triggers scanned ZERO files and could never
                    # fire -- a silently vacuous gate, which is the exact failure the register
                    # exists to prevent. Expanding here fixes every such entry at once.
                    out.extend(q for q in p.rglob("*") if q.is_file())
    return out


def check_trigger(entry: dict, problems: list[str]) -> None:
    trig = entry.get("trigger")
    if trig is None:
        return
    where = f"{entry['id']}"
    unknown = set(trig) - TRIGGER_KEYS
    if unknown:
        problems.append(f"{where}: trigger has unknown key(s) {sorted(unknown)}")
        return
    kind = trig.get("kind")
    if kind == "manual":
        if not trig.get("when"):
            problems.append(f"{where}: a manual trigger needs a `when:` line")
        return
    if kind != "grep":
        problems.append(f"{where}: trigger kind must be 'grep' or 'manual', got {kind!r}")
        return
    for key in ("pattern", "paths", "expect"):
        if key not in trig:
            problems.append(f"{where}: grep trigger needs `{key}`")
            return
    if trig["expect"] not in {"absent", "present"}:
        problems.append(f"{where}: trigger `expect` must be 'absent' or 'present'")
        return
    if entry["status"] == "closed":
        return

    # MULTILINE so a pattern can anchor to a line (`^label: eq:K0$`). Without it, `eq:K0$` cannot
    # be expressed and an unanchored `eq:K0` false-positives on `eq:K0-control` -- which is exactly
    # how this gate's first live run reported a trigger that had not fired.
    rx = re.compile(trig["pattern"], re.MULTILINE)

    # `each: true` (only meaningful with `expect: present`): every glob must match at least one
    # file containing the pattern, rather than the union being non-empty. This is what makes a
    # self-guard over several named files real -- without it, deleting the guarded text from three
    # of four files still passes because the fourth matches.
    if trig.get("each") and trig["expect"] == "present":
        missing = [
            g for g in trig["paths"]
            if not any(rx.search(p.read_text(encoding="utf-8", errors="replace"))
                       for p in iter_paths([g]))
        ]
        if missing:
            problems.append(
                f"{where}: TRIGGER FIRED - /{trig['pattern']}/ no longer appears in "
                f"{missing}. The deferral's subject is gone; close or restate it."
            )
        return

    files = iter_paths(trig["paths"])
    hits = [p for p in files if rx.search(p.read_text(encoding="utf-8", errors="replace"))]

    # A grep trigger whose paths resolve to nothing is not a passing gate, it is no gate at all.
    if not iter_paths(trig["paths"]):
        problems.append(
            f"{where}: grep trigger's `paths` {trig['paths']} match no files, so the trigger can "
            f"never fire. Point it at existing files or a directory."
        )
        return
    if trig["expect"] == "absent" and hits:
        problems.append(
            f"{where}: TRIGGER FIRED — /{trig['pattern']}/ now appears in "
            f"{', '.join(str(p) for p in hits[:3])}"
            f"{' ...' if len(hits) > 3 else ''}. Resolve the deferral or restate it, in this commit."
        )
    if trig["expect"] == "present" and not hits:
        problems.append(
            f"{where}: TRIGGER FIRED — /{trig['pattern']}/ no longer appears in "
            f"{trig['paths']}. The deferral's subject is gone; close or restate it."
        )


# `[\w-]+`, not `\w+`: widened 2026-08-14 with `_WORDS` below, when the count reached
# twenty-three and the hyphen made the sentence unmatchable -- the check then reported the
# sentence "missing or reworded" on a sentence that was neither.
GREP_COUNT_RE = re.compile(
    r"^#\s*HOW MUCH IS MECHANICAL\.\s*([\w-]+) of the (\d+) entries have a `grep` trigger",
    re.MULTILINE,
)
_WORDS = {
    "One": 1, "Two": 2, "Three": 3, "Four": 4, "Five": 5, "Six": 6, "Seven": 7,
    "Eight": 8, "Nine": 9, "Ten": 10, "Eleven": 11, "Twelve": 12, "Thirteen": 13,
    "Fourteen": 14, "Fifteen": 15, "Sixteen": 16, "Seventeen": 17, "Eighteen": 18,
    "Nineteen": 19, "Twenty": 20,
    # Extended past twenty on 2026-08-14, at the P11 slice-1 landing, because the register
    # crossed twenty `grep` triggers and `_NUMERALS.get(23, 23).lower()` raised
    # `AttributeError: 'int' object has no attribute 'lower'` -- i.e. the gate crashed instead
    # of reporting, on the one input it was built to report on. Hyphenated forms only, matching
    # `_MR_GREP_RE`'s `[A-Za-z-]+`.
    "Twenty-one": 21, "Twenty-two": 22, "Twenty-three": 23, "Twenty-four": 24,
    "Twenty-five": 25, "Twenty-six": 26, "Twenty-seven": 27, "Twenty-eight": 28,
    "Twenty-nine": 29, "Thirty": 30, "Thirty-one": 31, "Thirty-two": 32,
    "Thirty-three": 33, "Thirty-four": 34, "Thirty-five": 35,
    # Extended again 2026-08-21, at the `MATH-P16-nondegeneracy` close, which took the count to
    # exactly 35 -- i.e. to the old ceiling, so the *next* `grep` trigger anyone added would have
    # crashed this gate rather than reported. That is the failure two entries in the register
    # already record ("the count check has no word for twenty-one `grep` triggers, so one cannot
    # be added without editing the gate"), and it had been re-created silently by landing on the
    # last word in the table. Widened with headroom rather than by one.
    "Thirty-six": 36, "Thirty-seven": 37, "Thirty-eight": 38, "Thirty-nine": 39,
    "Forty": 40, "Forty-one": 41, "Forty-two": 42, "Forty-three": 43, "Forty-four": 44,
    "Forty-five": 45, "Forty-six": 46, "Forty-seven": 47, "Forty-eight": 48,
    "Forty-nine": 49, "Fifty": 50,
    # Extended again 2026-08-30, at the P23 Layer I landing, which took the count to 53 -- i.e.
    # past the old ceiling of exactly 50, so this gate crashed with
    # `AttributeError: 'int' object has no attribute 'lower'` instead of reporting the drift, for
    # the THIRD time and for the identical reason. The two earlier widenings each stopped at the
    # first round number above the then-current count, which re-creates the trap immediately.
    # Widened to 100 this time so that the next widening is a decision, not an accident.
    "Fifty-one": 51, "Fifty-two": 52, "Fifty-three": 53, "Fifty-four": 54,
    "Fifty-five": 55, "Fifty-six": 56, "Fifty-seven": 57, "Fifty-eight": 58,
    "Fifty-nine": 59, "Sixty": 60, "Sixty-one": 61, "Sixty-two": 62,
    "Sixty-three": 63, "Sixty-four": 64, "Sixty-five": 65, "Sixty-six": 66,
    "Sixty-seven": 67, "Sixty-eight": 68, "Sixty-nine": 69, "Seventy": 70,
    "Seventy-one": 71, "Seventy-two": 72, "Seventy-three": 73, "Seventy-four": 74,
    "Seventy-five": 75, "Seventy-six": 76, "Seventy-seven": 77, "Seventy-eight": 78,
    "Seventy-nine": 79, "Eighty": 80, "Eighty-one": 81, "Eighty-two": 82,
    "Eighty-three": 83, "Eighty-four": 84, "Eighty-five": 85, "Eighty-six": 86,
    "Eighty-seven": 87, "Eighty-eight": 88, "Eighty-nine": 89, "Ninety": 90,
    "Ninety-one": 91, "Ninety-two": 92, "Ninety-three": 93, "Ninety-four": 94,
    "Ninety-five": 95, "Ninety-six": 96, "Ninety-seven": 97, "Ninety-eight": 98,
    "Ninety-nine": 99, "One hundred": 100,
}
_NUMERALS = {v: k for k, v in _WORDS.items()}


def check_header_counts(entries: list, problems: list[str]) -> None:
    """The register's own header states two counts. Check them against the file.

    Added at Stage-8 slice 3, because both were wrong. The header claimed "Twelve of
    the 32 entries have a `grep` trigger" when the true count was eleven, and the
    slice-2 commit message propagated the same wrong delta. Nobody noticed, for the
    ordinary reason: the numbers are prose in a comment, and prose in a comment is
    not read by anything that can exit nonzero -- which is the exact failure this
    register was built to stop, reproduced inside the register's own documentation.

    Not a lint. A reader deciding whether to trust a green gate is told here how much
    of it is mechanical; if that fraction is overstated, the gate is more reassuring
    than it has earned. So the number has to be checked, not maintained.
    """
    text = REGISTER.read_text(encoding="utf-8")
    m = GREP_COUNT_RE.search(text)
    if not m:
        problems.append(
            "register header: the `HOW MUCH IS MECHANICAL.` sentence stating how many "
            "entries have a `grep` trigger is missing or reworded - this check reads it, "
            "so keep the shape `<Word> of the <N> entries have a `grep` trigger`"
        )
        return
    claimed_grep, claimed_total = _WORDS.get(m.group(1)), int(m.group(2))
    actual_grep = sum(
        1 for e in entries
        if isinstance(e, dict) and isinstance(e.get("trigger"), dict)
        and e["trigger"].get("kind") == "grep"
    )
    actual_total = len(entries)
    if claimed_grep != actual_grep:
        problems.append(
            f"register header claims {m.group(1).lower()} `grep`-triggered entr(ies); "
            f"there are {actual_grep} (write "
            f"'{_NUMERALS.get(actual_grep, actual_grep)}')"
        )
    if claimed_total != actual_total:
        problems.append(
            f"register header claims {claimed_total} entries; there are {actual_total}"
        )


def check_claims_absent(entries: list, decls: set[str], problems: list[str]) -> None:
    """An entry that says "declaration X is not yet landed" must be wrong when X lands.

    Added 2026-08-08, at the item-73 landing. `MATH-P08-slices4to11`'s `title:` had gone
    stale **six** times (Audit 2 B3, Audit 3 A1, Audit 6 B2, and three more), each time
    because a slice landed and the entry went on describing it as remaining. Six
    restatements diagnosed the mechanism correctly and none of them closed it, for the
    reason this register exists to name: a diagnosis in prose is exactly the channel that
    has no gate.

    The staleness was always mechanically detectable. These entries *name declarations* --
    "this entry now retains `abs_Sout_le`, `abs_Sin_le`" -- and whether a declaration
    exists is a fact `formalization_index` already computes. Nothing read the claim.

    So: an entry may carry `claims_absent: [names]`, the declarations it asserts are not
    yet in the tree. If any of them appears among the module pages' declarations, the
    entry is describing landed work as outstanding and this fails. Cheap to maintain --
    when a slice lands you delete the name, which is the edit you were supposed to make
    anyway, and now cannot forget.

    Deliberately not automatic over every backticked identifier in `why:`: those bodies
    quote landed declarations constantly as historical record, so an automatic rule would
    fire on the entry's own correct prose. The opt-in field is what makes the claim
    checkable without making it noisy.
    """
    for e in entries:
        if not isinstance(e, dict):
            continue
        names = e.get("claims_absent")
        if names is None:
            continue
        if not isinstance(names, list):
            problems.append(f"{e.get('id')}: `claims_absent` must be a list of declaration names")
            continue
        for name in names:
            name = str(name)
            if name in decls:
                problems.append(
                    f"{e.get('id')}: `claims_absent` names '{name}', but it is now declared "
                    f"(a module page lists it). The entry is describing landed work as "
                    f"outstanding - re-scope the entry and drop the name"
                )


MAINRESULTS = Path("LandauDamping/Book/MainResults.lean")
_MR_TOTAL_RE = re.compile(r"`_formalization/deferrals\.yaml`,\s*(\d+)\s+entries")
_MR_GREP_RE = re.compile(r"machine-checkable trigger on\s+([A-Za-z-]+)\s+of them")


def check_mainresults_counts(entries: list, problems: list[str]) -> None:
    """`Book/MainResults.lean` states the register's size and its mechanical fraction.

    Added 2026-08-07, at the item-69 landing, because these two numerals had gone
    stale for the **third** time (33/eleven, then 58/thirteen, then 70/fourteen against
    an actual 75). `MainResults`' own docstring had already diagnosed it and named the
    fix: "The right fix is to extend the gate ... rather than to correct these by hand
    a third time." This is that extension.

    The failure mode is worth stating precisely, because correcting the numerals by
    hand would not have addressed it: these two sat *beside* five counts that
    `formalization_index.py` does check, and an unchecked numeral in a row of checked
    ones is read as checked. The asymmetry is the defect, not the arithmetic.

    Counts `grep` triggers for the mechanical figure -- the same population
    `check_header_counts` uses for the register's own header, so the two cannot drift
    apart and disagree about what "machine-checkable" means.
    """
    if not MAINRESULTS.is_file():
        problems.append(f"MainResults not found: {MAINRESULTS}")
        return
    text = " ".join(MAINRESULTS.read_text(encoding="utf-8").split())
    actual_total = len(entries)
    actual_grep = sum(
        1 for e in entries
        if isinstance(e, dict) and isinstance(e.get("trigger"), dict)
        and e["trigger"].get("kind") == "grep"
    )
    m = _MR_TOTAL_RE.search(text)
    if not m:
        problems.append(
            "MainResults: the register-size sentence is missing or reworded - this check "
            "reads it, so keep the shape '`_formalization/deferrals.yaml`, <N> entries'"
        )
    elif int(m.group(1)) != actual_total:
        problems.append(
            f"MainResults docstring claims the register has {m.group(1)} entries; "
            f"there are {actual_total}"
        )
    m = _MR_GREP_RE.search(text)
    if not m:
        problems.append(
            "MainResults: the mechanical-fraction sentence is missing or reworded - keep "
            "the shape 'machine-checkable trigger on <word> of them'"
        )
    elif _WORDS.get(m.group(1).capitalize()) != actual_grep:
        problems.append(
            f"MainResults docstring claims a machine-checkable trigger on "
            f"{m.group(1).lower()} entries; there are {actual_grep} (write "
            f"'{_NUMERALS.get(actual_grep, actual_grep).lower()}')"
        )


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--relevant", nargs="*", metavar="PATH",
                    help="report open items whose channel/evidence touches these paths")
    ap.add_argument("--list", action="store_true", help="one line per open item, then exit 0")
    args = ap.parse_args()

    if not REGISTER.is_file():
        print(f"FAIL: register not found: {REGISTER}", file=sys.stderr)
        raise SystemExit(1)

    doc = yaml.safe_load(REGISTER.read_text(encoding="utf-8")) or {}
    entries = doc.get("deferrals")
    if not isinstance(entries, list) or not entries:
        print(f"FAIL: {REGISTER} has no `deferrals:` list", file=sys.stderr)
        raise SystemExit(1)

    decls = module_page_declarations()
    problems: list[str] = []
    seen: set[str] = set()

    for entry in entries:
        if not isinstance(entry, dict):
            problems.append(f"malformed entry (not a mapping): {entry!r}")
            continue
        eid = entry.get("id", "<no id>")
        unknown = set(entry) - ALLOWED_KEYS
        if unknown:
            problems.append(f"{eid}: unknown key(s) {sorted(unknown)}")
        missing = REQUIRED_KEYS - set(entry)
        if missing:
            problems.append(f"{eid}: missing required key(s) {sorted(missing)}")
            continue
        if eid in seen:
            problems.append(f"{eid}: duplicate id")
        seen.add(eid)
        if entry["status"] not in ALLOWED_STATUS:
            problems.append(f"{eid}: status must be one of {sorted(ALLOWED_STATUS)}")

        # channel: `<path>#<literal anchor>`
        chan = str(entry["channel"])
        path_s, _, anchor = chan.partition("#")
        cpath = Path(path_s)
        if not cpath.is_file():
            problems.append(f"{eid}: channel file does not exist: {path_s}")
        elif anchor and anchor not in cpath.read_text(encoding="utf-8", errors="replace"):
            problems.append(
                f"{eid}: channel anchor {anchor!r} no longer appears in {path_s} "
                f"(the prose moved or was reworded - repoint it)"
            )

        for ev in entry.get("evidence") or []:
            ev = str(ev)
            if "/" in ev or ev.endswith(".lean") or ev.endswith(".py"):
                if not Path(ev).is_file():
                    problems.append(f"{eid}: evidence path does not exist: {ev}")
            elif ev not in decls:
                problems.append(
                    f"{eid}: evidence declaration '{ev}' is not named by any module page "
                    f"(renamed, deleted, or missing from a '## Main ...' section)"
                )

        check_trigger(entry, problems)

    open_items = [e for e in entries if isinstance(e, dict) and e.get("status") == "open"]
    check_header_counts(entries, problems)
    check_mainresults_counts(entries, problems)
    check_claims_absent(entries, decls, problems)

    if args.list:
        for e in open_items:
            print(f"{e['id']:<16} [{e.get('owner', '?')}] {e['title']}")
        raise SystemExit(0)

    if args.relevant is not None:
        targets = [str(Path(p).as_posix()) for p in args.relevant]
        hit = []
        for e in open_items:
            touched = [str(e["channel"]).partition("#")[0]] + [str(x) for x in (e.get("evidence") or [])]
            if any(any(t in str(Path(x).as_posix()) or str(Path(x).as_posix()) in t
                       for x in touched) for t in targets):
                hit.append(e)
        if hit:
            print(f"OPEN DEFERRALS touching {', '.join(targets)}:")
            for e in hit:
                print(f"  {e['id']} [{e.get('owner')}] {e['title']}")
                print(f"      {' '.join(str(e['why']).split())[:200]}")
        else:
            print(f"No open deferrals touch {', '.join(targets)}.")
        # still run the gate, so --relevant cannot be used to skip it

    if problems:
        print(f"DEFERRAL REGISTER FAILED: {len(problems)} problem(s):", file=sys.stderr)
        for p in problems:
            print(f"  - {p}", file=sys.stderr)
        raise SystemExit(1)

    standing = sum(1 for e in entries if e.get("status") == "standing")
    closed = sum(1 for e in entries if e.get("status") == "closed")
    print(
        f"DEFERRAL REGISTER OK: {len(entries)} entr(ies) - {len(open_items)} open, "
        f"{standing} standing, {closed} closed; every channel anchor and evidence pointer resolves, "
        f"no trigger fired."
    )


if __name__ == "__main__":
    main()
