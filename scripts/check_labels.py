#!/usr/bin/env python3
"""Label gate: every `alignment:` row must cite a label that really exists in the
source it names, and the vendored label snapshot must match the tex.

WHY THIS EXISTS. `formalization_index.py check` validates that a row is
well-formed and that its `declaration:` names something a page declares. Nothing
checked the *other* half of a row -- that its `label:` exists in the tex it claims
to come from. Five provenance defects have been found by hand so far, every one of
them by resolving a citation rather than by reading it (`AGENTS.md`), and the fifth
was found only when the Stage-7 close check was widened to the whole corpus: a row
citing `lem:P06-nonres` under the wrong packet slug.

WHY A SNAPSHOT. The tex lives in a sibling repository (`TestProject`) that CI does
not check out, so a gate that reads the tex directly would skip on every CI run --
a permanently green check that never executed. Instead `labels.json` vendors the
label sets, and CI gates against it. Stage-8 sign-off Q5-C.

    THE VENDORED SNAPSHOT IS A DERIVATIVE OF ANOTHER REPOSITORY AND CAN ROT.
    That is not hypothetical: `Docs/formalization_map/generated/**` sat stale for
    eleven commits before the Stage-7 close noticed. So this script has TWO
    failure modes, and shipping only the first would make the gate weaker than the
    manual check it replaces:

      (1) a row cites a label absent from the snapshot;
      (2) the snapshot disagrees with the tex -- checked whenever the tex is
          reachable, which is every local run and no CI run.

THE PARENTHETICAL RULE. This repo annotates multi-part lemmas as
`lem:pre-b-echo-col (11a)` to say *which* part a declaration realizes. The tex
label is the part before the parenthetical. Exact-matching the annotated string
reports six false defects -- measured, in the first run of the Stage-8 recon sweep,
which is the same instrument failure the Stage-7 recon logged. Strip a trailing
parenthetical before comparing, and never re-tighten this without re-measuring.

Usage:
    python scripts/check_labels.py              # gate (both checks; exits nonzero)
    python scripts/check_labels.py --report     # + per-source coverage, still gates
    python scripts/check_labels.py --update     # regenerate labels.json from tex
"""

import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import formalization_index as fx  # the REAL page parser; do not write a second one

REPO_ROOT = fx.REPO_ROOT
FMAP_DIR = fx.FMAP_DIR
SNAPSHOT = os.path.join(FMAP_DIR, "labels.json")
EQUIV = os.path.join(FMAP_DIR, "label_equivalences.txt")

# Where the packet tex lives when it is reachable. Overridable so a checkout in a
# different layout can still run the drift half.
TEX_ROOT = os.environ.get(
    "LANDAU_TEX_ROOT",
    os.path.abspath(os.path.join(REPO_ROOT, os.pardir, "TestProject")),
)

# Theorem-like label prefixes. `rem:` is deliberately excluded: a remark is prose,
# and requiring a row for one would manufacture work rather than record it.
THM_PREFIX = re.compile(r"^(lem|thm|prop|cor|ass|defn?|def)[:\-]")

LABEL_RE = re.compile(r"\\label\{([^}]*)\}")
TEXNAME_RE = re.compile(r"\(([^()]*\.tex)[^()]*\)")
PAREN_SUFFIX_RE = re.compile(r"\s*\(.*\)\s*$")


def base_label(label):
    """Strip a trailing `(...)` sub-part annotation. See THE PARENTHETICAL RULE."""
    return PAREN_SUFFIX_RE.sub("", label).strip()


def source_tex_names():
    """slug -> tex filename, read out of the sources.txt titles."""
    out = {}
    for slug, title in fx.load_sources().items():
        m = TEXNAME_RE.search(title)
        if m:
            out[slug] = m.group(1).strip()
    return out


def find_tex(filename):
    """Resolve a tex filename under TEX_ROOT, then under this repo. Returns a path or None.

    TWO ROOTS, on purpose. Most packet tex lives in the sibling `TestProject`
    checkout, but a packet matured through the tex ladder *inside this repo* lives
    here -- P07's pedantic revision is the first (`IntakeTex/P07_...pedantic.tex`).
    With a single root the snapshot could never cover both, so P07's twenty-odd
    labels would sit permanently unresolvable and the drift half of this gate would
    silently skip them: exactly the "permanently green check that never executed"
    this script's docstring exists to prevent.
    """
    for root in (TEX_ROOT, REPO_ROOT):
        if "/" in filename:
            p = os.path.join(root, filename.replace("/", os.sep))
            if os.path.isfile(p):
                return p
        for sub in ("IntakeTex", "", "infra"):
            p = os.path.join(root, sub, os.path.basename(filename))
            if os.path.isfile(p):
                return p
    return None


def read_tex_labels():
    """slug -> sorted label list, read from the tex. Returns (labels, unresolved)."""
    labels, unresolved = {}, []
    for slug, fn in sorted(source_tex_names().items()):
        path = find_tex(fn)
        if path is None:
            unresolved.append((slug, fn))
            continue
        with open(path, "r", encoding="utf-8", errors="replace") as f:
            labels[slug] = sorted(set(LABEL_RE.findall(f.read())))
    return labels, unresolved


def tex_reachable():
    return os.path.isdir(TEX_ROOT)


def load_snapshot():
    if not os.path.isfile(SNAPSHOT):
        return None
    with open(SNAPSHOT, "r", encoding="utf-8") as f:
        return json.load(f)


def write_snapshot(labels, unresolved):
    payload = {
        "_comment": [
            "GENERATED by scripts/check_labels.py --update -- DO NOT EDIT BY HAND.",
            "Vendored label sets for the source tex, which lives in the sibling",
            "TestProject repository that CI does not check out. Regenerate with:",
            "    python scripts/check_labels.py --update",
            "Staleness is checked automatically whenever the tex is reachable.",
        ],
        "tex_root_hint": "../TestProject, then this repo (override the first with LANDAU_TEX_ROOT)",
        "sources": {
            slug: {"file": source_tex_names().get(slug, ""), "labels": labs}
            for slug, labs in sorted(labels.items())
        },
    }
    if unresolved:
        payload["unresolved"] = sorted(slug for slug, _ in unresolved)
    with open(SNAPSHOT, "w", encoding="utf-8", newline="\n") as f:
        json.dump(payload, f, indent=2, ensure_ascii=False)
        f.write("\n")
    return payload


def load_equivalences():
    """(slug, label) -> (verdict, detail). Explains why a label carries no row.

    Explanatory only: an entry never suppresses a line in --report and never affects
    the gate. Suppressing would make the record invisible, which is the opposite of
    the point -- these entries exist so a later sweep reads a label as settled rather
    than re-deriving the same triage."""
    out = {}
    if not os.path.isfile(EQUIV):
        return out
    with open(EQUIV, "r", encoding="utf-8") as f:
        for line in f:
            line = line.split("#", 1)[0].strip()
            if not line:
                continue
            key, _, rest = line.partition(":")
            parts = rest.split(None, 1)
            if not parts:
                continue
            label = parts[0]
            tail = (parts[1].strip() if len(parts) > 1 else "").split(None, 1)
            verdict = tail[0] if tail else ""
            detail = tail[1].strip() if len(tail) > 1 else ""
            out[(key.strip(), label)] = (verdict, detail)
    return out


def snapshot_labels(snap):
    return {slug: set(rec.get("labels", []))
            for slug, rec in (snap or {}).get("sources", {}).items()}


def collect_rows(entries):
    """[(page, slug, raw_label, base_label, status)] over every alignment row."""
    rows = []
    for e in entries:
        for r in e.get("alignment", []):
            slug = (r.get("source") or e.get("source") or "").strip()
            lab = (r.get("label") or "").strip()
            if lab:
                rows.append((e.get("module_path", e.get("page", "?")), slug, lab,
                             base_label(lab), (r.get("status") or "").strip()))
    return rows


def main(argv):
    report = "--report" in argv
    update = "--update" in argv

    if update:
        if not tex_reachable():
            print("FAIL: --update needs the tex, and TEX_ROOT does not exist: %s"
                  % TEX_ROOT)
            return 2
        labels, unresolved = read_tex_labels()
        write_snapshot(labels, unresolved)
        print("Wrote %s: %d source(s), %d label(s)."
              % (os.path.relpath(SNAPSHOT, REPO_ROOT), len(labels),
                 sum(len(v) for v in labels.values())))
        for slug, fn in unresolved:
            print("  WARN unresolved (no tex found): %-34s %s" % (slug, fn))
        return 0

    snap = load_snapshot()
    if snap is None:
        print("FAIL: no label snapshot at %s.\n"
              "      Generate it with: python scripts/check_labels.py --update"
              % os.path.relpath(SNAPSHOT, REPO_ROOT))
        return 1

    snap_labels = snapshot_labels(snap)
    entries, parse_errors = fx.load_entries()
    if parse_errors:
        for e in parse_errors:
            print("FAIL parse: %s" % e)
        return 1

    problems = []

    # ---- check (1): every row's label exists in the source it names ----------
    rows = collect_rows(entries)
    for page, slug, raw, base, _status in rows:
        if not slug:
            continue  # `check` already requires a source for pages with rows
        if slug not in snap_labels:
            problems.append(
                "%s: row '%s' names source '%s', which is not in the snapshot "
                "(stale snapshot? run --update)" % (page, raw, slug))
            continue
        if base not in snap_labels[slug]:
            elsewhere = sorted(s for s, L in snap_labels.items() if base in L)
            hint = (" -- it exists in: %s" % ", ".join(elsewhere)) if elsewhere \
                else " -- it exists in no registered source"
            problems.append("%s: row cites '%s' under source '%s', but that label "
                            "is not there%s" % (page, base, slug, hint))

    # ---- check (2): the snapshot still matches the tex ----------------------
    drift_checked = False
    if tex_reachable():
        tex_labels, unresolved = read_tex_labels()
        drift_checked = True
        for slug, fn in unresolved:
            problems.append("source '%s' has no tex under %s (%s) -- snapshot "
                            "cannot be verified" % (slug, TEX_ROOT, fn))
        for slug in sorted(set(tex_labels) | set(snap_labels)):
            got, want = set(tex_labels.get(slug, ())), snap_labels.get(slug, set())
            if slug not in snap_labels:
                problems.append("snapshot is missing source '%s' (run --update)" % slug)
            elif slug not in tex_labels:
                pass  # already reported as unresolved
            elif got != want:
                only_tex, only_snap = sorted(got - want), sorted(want - got)
                bits = []
                if only_tex:
                    bits.append("%d in tex but not snapshot %s"
                                % (len(only_tex), only_tex[:5]))
                if only_snap:
                    bits.append("%d in snapshot but not tex %s"
                                % (len(only_snap), only_snap[:5]))
                problems.append("snapshot for '%s' is stale (run --update): %s"
                                % (slug, "; ".join(bits)))

    # ---- coverage report (informational; never fails the gate) --------------
    if report:
        equiv = load_equivalences()
        verdicts = {}
        claimed = {}
        for _page, slug, _raw, base, _st in rows:
            claimed.setdefault(slug, set()).add(base)
        print("-" * 74)
        print("Coverage: theorem-like labels claimed by an alignment row")
        print("-" * 74)
        tot_c = tot_t = 0
        for slug in sorted(snap_labels):
            thm = {l for l in snap_labels[slug] if THM_PREFIX.match(l)}
            if not thm:
                continue
            cl = thm & claimed.get(slug, set())
            tot_c += len(cl)
            tot_t += len(thm)
            note = "" if len(cl) == len(thm) else "   <-- %d unclaimed" % (len(thm) - len(cl))
            print("  %-36s %3d/%-3d%s" % (slug, len(cl), len(thm), note))
            for l in sorted(thm - cl):
                verdict, detail = equiv.get((slug, l), ("", ""))
                verdicts[verdict or "UNTRIAGED"] = verdicts.get(verdict or "UNTRIAGED", 0) + 1
                tag = ("[%s] %s" % (verdict, detail[:88])) if verdict else "[UNTRIAGED]"
                print("        unclaimed: %-34s %s" % (l, tag))
        print("\n  TOTAL %d/%d theorem-like labels claimed (%d unclaimed)."
              % (tot_c, tot_t, tot_t - tot_c))
        print("  Unclaimed is NOT a defect count: a label may be claimed through its\n"
              "  enclosing result's row, held by a sibling packet, or explained in the\n"
              "  Debt register. Triage per label by opening the tex.")
        print("  Verdicts (Docs/formalization_map/label_equivalences.txt): %s"
              % ", ".join("%s=%d" % kv for kv in sorted(verdicts.items())))
        print()

    if problems:
        print("LABEL GATE FAILED -- %d problem(s):" % len(problems))
        for p in problems:
            print("  %s" % p)
        return 1

    print("LABEL GATE OK: %d alignment row(s) across %d source(s); every cited label "
          "resolves.\n%s"
          % (len(rows), len(snap_labels),
             "Snapshot verified against the tex." if drift_checked else
             "Tex not reachable (%s), so the snapshot was NOT re-verified -- "
             "expected in CI." % TEX_ROOT))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
