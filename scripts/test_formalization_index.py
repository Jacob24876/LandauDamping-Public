"""Self-test for formalization_index.py's `alignment:` (fidelity/divergence)
schema. Builds a synthetic repo in a temp dir, repoints the index module's path
globals at it, and exercises the happy path, every validation rule, and
backwards compatibility with pages that predate the block.

Standard-library only (PyYAML, if installed, additionally round-trips the
generated fidelity.yaml). Touches nothing outside a temp dir. Run:

    python scripts/test_formalization_index.py
"""
import importlib.util
import os
import shutil
import sys
import tempfile

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "formalization_index.py")

spec = importlib.util.spec_from_file_location("fidx", SRC)
fidx = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fidx)

ROOT = tempfile.mkdtemp(prefix="fidx_test_")


def repoint():
    fidx.REPO_ROOT = ROOT
    fidx.FMAP_DIR = os.path.join(ROOT, "Docs", "formalization_map")
    fidx.MODULES_DIR = os.path.join(fidx.FMAP_DIR, "modules")
    fidx.GENERATED_DIR = os.path.join(fidx.FMAP_DIR, "generated")
    # The figures gate reads this; repointed so the synthetic corpus is never checked
    # against the real repo's docstring. Absent in the temp dir, which the gate skips.
    fidx.MAINRESULTS = os.path.join(ROOT, "LandauDamping", "Book", "MainResults.lean")


def reset():
    for sub in ("Docs", "Lib"):
        shutil.rmtree(os.path.join(ROOT, sub), ignore_errors=True)
    os.makedirs(fidx.MODULES_DIR, exist_ok=True)
    os.makedirs(os.path.join(ROOT, "Lib"), exist_ok=True)


def page(slug, text, lean="Lib/Thing.lean"):
    with open(os.path.join(ROOT, lean), "w", encoding="utf-8") as f:
        f.write("-- stub\n")
    with open(os.path.join(fidx.MODULES_DIR, slug + ".md"), "w", encoding="utf-8") as f:
        f.write(text)


def sources(text):
    with open(os.path.join(fidx.FMAP_DIR, "sources.txt"), "w", encoding="utf-8") as f:
        f.write(text)


def run():
    entries, errs = fidx.load_entries()
    return entries, fidx.validate(entries, errs)


BODY = """
# Thing

## Main theorems
- `Thing.trace_bound` — the trace bound on the line.
- `Thing.decay` — decay of the profile.

## Mathematical role
Testing.
"""

GOOD = """---
module_path: Lib/Thing.lean
import_path: Lib.Thing
namespace: Thing
dependency_layer: HarmonicAnalysis
status: production
source: landau-damping
alignment:
  - label: Lemma 4.2
    declaration: Thing.trace_bound
    status: proved
    chapter: 4
  - label: Prop 4.5
    declaration: Thing.decay
    status: partial
    chapter: 4
    divergence: Lean fixes the exponent p = 2; the paper states the estimate
      for every p in (1, infinity), and assumes compact support.
  - label: Thm 7.1
    status: not-formalized
    chapter: 7
tags:
  - trace
---
""" + BODY

failures = []


def expect(name, cond, detail=""):
    print(("PASS  " if cond else "FAIL  ") + name + ("" if cond else "  <- " + str(detail)))
    if not cond:
        failures.append(name)


repoint()

# ---- 1. happy path -------------------------------------------------------
reset()
page("thing", GOOD)
sources("landau-damping: Nonlinear Landau damping (arXiv:XXXX.XXXXX)\n")
entries, problems = run()
expect("happy path validates clean", problems == [], problems)
e = entries[0]
expect("3 alignment rows parsed", len(e["alignment"]) == 3, e["alignment"])
expect("source parsed", e["source"] == "landau-damping", e["source"])
expect("chapter parsed", e["alignment"][0]["chapter"] == "4")
expect("folded divergence joined across lines",
       e["alignment"][1]["divergence"].endswith("assumes compact support."),
       e["alignment"][1]["divergence"])
expect("folding did not swallow the next record",
       e["alignment"][2]["label"] == "Thm 7.1", e["alignment"][2])
expect("not-formalized row may omit declaration",
       e["alignment"][2]["declaration"] == "")
expect("tags block still parses after alignment block", e["tags"] == ["trace"], e["tags"])
expect("declarations still parse", len(e["declarations"]) == 2, e["declarations"])

index = fidx.write_generated(entries)
expect("schema_version bumped", index["schema_version"] == "1.1")
expect("summary counts rows", index["alignment_summary"]["row_count"] == 3)
expect("summary counts divergences", index["alignment_summary"]["divergence_count"] == 1)

corr = open(os.path.join(fidx.GENERATED_DIR, "CORRESPONDENCE.md"), encoding="utf-8").read()
expect("CORRESPONDENCE written", "Lemma 4.2" in corr and "Chapter 7" in corr)
expect("CORRESPONDENCE uses source title from registry",
       "Nonlinear Landau damping" in corr)
expect("CORRESPONDENCE pulls the Statement column from the decl role",
       "the trace bound on the line" in corr)
expect("CORRESPONDENCE lists divergences", "**Divergences**" in corr
       and "compact support" in corr)
expect("not-formalized row rendered with em dash for missing decl",
       "| Thm 7.1 |" in corr and "| — | — | not-formalized |" in corr, corr)

yml = open(os.path.join(fidx.GENERATED_DIR, "fidelity.yaml"), encoding="utf-8").read()
expect("fidelity.yaml has alignment.statements", "alignment:" in yml
       and "statements:" in yml)
expect("fidelity.yaml has fidelity.divergences", "divergences:" in yml
       and "note:" in yml)
expect("fidelity.yaml quotes labels", '"Lemma 4.2"' in yml)
try:
    import yaml as _yaml
    parsed = _yaml.safe_load(yml)
    expect("fidelity.yaml is valid YAML", isinstance(parsed, dict), parsed)
    expect("YAML: 3 statements", len(parsed["alignment"]["statements"]) == 3)
    expect("YAML: 1 divergence", len(parsed["fidelity"]["divergences"]) == 1)
except ImportError:
    print("SKIP  PyYAML not installed — YAML round-trip not checked")

# ---- 2. validation rules -------------------------------------------------
def case(name, fm_block, needle, extra_sources=None):
    reset()
    page("thing", "---\n" + fm_block + "---\n" + BODY)
    sources(extra_sources if extra_sources is not None
            else "landau-damping: Nonlinear Landau damping\n")
    _, problems = run()
    hit = any(needle in p for p in problems)
    expect(name, hit, problems)


BASE = """module_path: Lib/Thing.lean
import_path: Lib.Thing
namespace: Thing
dependency_layer: HarmonicAnalysis
status: production
"""

case("partial without divergence is rejected",
     BASE + "source: landau-damping\nalignment:\n  - label: L1\n"
     "    declaration: Thing.decay\n    status: partial\n",
     "requires a 'divergence'")

case("alignment without source is rejected",
     BASE + "alignment:\n  - label: L1\n    declaration: Thing.decay\n"
     "    status: proved\n",
     "no 'source' front-matter key")

case("unknown source slug is rejected",
     BASE + "source: nope\nalignment:\n  - label: L1\n"
     "    declaration: Thing.decay\n    status: proved\n",
     "unknown source 'nope'")

case("typo'd declaration is rejected",
     BASE + "source: landau-damping\nalignment:\n  - label: L1\n"
     "    declaration: Thing.dekay\n    status: proved\n",
     "is not declared by any module page")

case("missing status is rejected",
     BASE + "source: landau-damping\nalignment:\n  - label: L1\n"
     "    declaration: Thing.decay\n",
     "missing required 'status'")

case("bogus status is rejected",
     BASE + "source: landau-damping\nalignment:\n  - label: L1\n"
     "    declaration: Thing.decay\n    status: done\n",
     "unknown status 'done'")

case("proved row without declaration is rejected",
     BASE + "source: landau-damping\nalignment:\n  - label: L1\n    status: proved\n",
     "requires a 'declaration'")

case("missing label is rejected",
     BASE + "source: landau-damping\nalignment:\n  - declaration: Thing.decay\n"
     "    status: proved\n",
     "missing required 'label'")

case("typo'd field name is rejected",
     BASE + "source: landau-damping\nalignment:\n  - label: L1\n"
     "    declaration: Thing.decay\n    status: partial\n    divergences: oops\n",
     "unknown key 'divergences'")

case("duplicate alignment row is rejected",
     BASE + "source: landau-damping\nalignment:\n  - label: L1\n"
     "    declaration: Thing.decay\n    status: proved\n  - label: L1\n"
     "    declaration: Thing.decay\n    status: proved\n",
     "duplicate alignment row")

# empty registry => slugs unconstrained
reset()
page("thing", "---\n" + BASE + "source: whatever\nalignment:\n  - label: L1\n"
     "    declaration: Thing.decay\n    status: proved\n---\n" + BODY)
_, problems = run()
expect("no sources.txt => any slug allowed", problems == [], problems)

# ---- 2b. per-row `source:` override -------------------------------------
# A module split by proof milestone can hold declarations from two papers; a row
# may name its own source so none of them fall out of the fidelity record.
TWO_SOURCES = "paper-a: Paper A\npaper-b: Paper B\n"

reset()
page("thing", "---\n" + BASE + "source: paper-a\nalignment:\n"
     "  - label: lem:from-a\n    declaration: Thing.trace_bound\n    status: proved\n"
     "  - label: prop:from-b\n    source: paper-b\n"
     "    declaration: Thing.decay\n    status: proved\n---\n" + BODY)
sources(TWO_SOURCES)
entries, problems = run()
expect("row-level source override validates clean", problems == [], problems)
expect("override parsed onto the row",
       entries[0]["alignment"][1]["source"] == "paper-b", entries[0]["alignment"])
expect("un-overridden row keeps the page source",
       entries[0]["alignment"][0]["source"] == "", entries[0]["alignment"])
rows = fidx.alignment_rows(entries)
by_label = {r["label"]: r["source"] for r in rows}
expect("flattened rows resolve the effective source",
       by_label == {"lem:from-a": "paper-a", "prop:from-b": "paper-b"}, by_label)
fidx.write_generated(entries)
corr = open(os.path.join(fidx.GENERATED_DIR, "CORRESPONDENCE.md"), encoding="utf-8").read()
expect("CORRESPONDENCE groups the override under its own paper",
       "Paper A" in corr and "Paper B" in corr, corr)

# The same label under two different papers is NOT a duplicate.
reset()
page("thing", "---\n" + BASE + "source: paper-a\nalignment:\n"
     "  - label: thm:main\n    declaration: Thing.trace_bound\n    status: proved\n"
     "  - label: thm:main\n    source: paper-b\n"
     "    declaration: Thing.trace_bound\n    status: proved\n---\n" + BODY)
sources(TWO_SOURCES)
_, problems = run()
expect("same label under a different source is not a duplicate", problems == [], problems)

# ...but a genuine duplicate within one overridden source still trips.
case("duplicate within an overridden source is rejected",
     BASE + "source: paper-a\nalignment:\n"
     "  - label: thm:main\n    source: paper-b\n"
     "    declaration: Thing.decay\n    status: proved\n"
     "  - label: thm:main\n    source: paper-b\n"
     "    declaration: Thing.decay\n    status: proved\n",
     "duplicate alignment row", extra_sources=TWO_SOURCES)

case("unknown row-level source is rejected",
     BASE + "source: paper-a\nalignment:\n  - label: L1\n    source: nope\n"
     "    declaration: Thing.decay\n    status: proved\n",
     "unknown source 'nope'", extra_sources=TWO_SOURCES)

# A page may omit `source:` entirely if EVERY row carries its own.
reset()
page("thing", "---\n" + BASE + "alignment:\n"
     "  - label: lem:a\n    source: paper-a\n"
     "    declaration: Thing.trace_bound\n    status: proved\n"
     "  - label: lem:b\n    source: paper-b\n"
     "    declaration: Thing.decay\n    status: proved\n---\n" + BODY)
sources(TWO_SOURCES)
_, problems = run()
expect("page source may be omitted when every row overrides", problems == [], problems)

# ...but a partial cover is still an error — that is the silent-gap case.
case("partially-overridden rows with no page source are rejected",
     BASE + "alignment:\n"
     "  - label: lem:a\n    source: paper-a\n"
     "    declaration: Thing.trace_bound\n    status: proved\n"
     "  - label: lem:b\n    declaration: Thing.decay\n    status: proved\n",
     "no 'source' front-matter key", extra_sources=TWO_SOURCES)

# ---- 3. backwards compatibility -----------------------------------------
reset()
page("thing", """---
module_path: Lib/Thing.lean
import_path: Lib.Thing
namespace: Thing
dependency_layer: HarmonicAnalysis
status: production
provenance:
  - packet: p1
    milestone: M1
tags:
  - trace
---
""" + BODY)
entries, problems = run()
expect("pages with no alignment block still validate", problems == [], problems)
expect("provenance still parses", entries[0]["provenance"] == [
    {"packet": "p1", "milestone": "M1"}], entries[0]["provenance"])
fidx.write_generated(entries)
corr = open(os.path.join(fidx.GENERATED_DIR, "CORRESPONDENCE.md"), encoding="utf-8").read()
expect("empty CORRESPONDENCE explains itself", "No `alignment:` records yet" in corr)
yml = open(os.path.join(fidx.GENERATED_DIR, "fidelity.yaml"), encoding="utf-8").read()
expect("empty fidelity.yaml has empty lists",
       "statements: []" in yml and "divergences: []" in yml)

# ---- 4. `alias` counts as a declaration ----------------------------------
# `Book/MainResults.lean` declares nothing but aliases. Before Stage-8 slice 4 the
# declaration regex did not know the keyword, so that module read as a
# zero-declaration shell and `coverage` had nothing to compare its page against --
# a public-surface module silently exempt from the check that keeps pages honest.
_decl_src = os.path.join(ROOT, "AliasProbe.lean")
os.makedirs(ROOT, exist_ok=True)
with open(_decl_src, "w", encoding="utf-8") as fh:
    fh.write(
        "/-- doc -/\n"
        "alias aliased_thm := Other.Namespace.aliased_thm\n"
        "theorem plain_thm : True := trivial\n"
        "protected noncomputable def a_def : Nat := 0\n"
        "-- alias not_a_decl := nope   (a comment, must not match)\n"
        "  alias indented_not_a_decl := nope\n"
    )
_prev_root = fidx.REPO_ROOT
fidx.REPO_ROOT = ROOT
try:
    _names = fidx.lean_declarations("AliasProbe.lean")
finally:
    fidx.REPO_ROOT = _prev_root
expect("alias is recognised as a declaration", "aliased_thm" in _names, _names)
expect("alias does not displace theorem/def",
       {"plain_thm", "a_def"} <= set(_names), _names)
expect("a commented-out alias is not a declaration",
       "not_a_decl" not in _names, _names)
expect("an indented alias is not a top-level declaration",
       "indented_not_a_decl" not in _names, _names)
expect("alias probe found exactly the three real declarations",
       len(_names) == 3, _names)

# ---- 5. the `MainResults` figures gate ------------------------------------
# `HYG-mainresults-figures`: five corpus totals sat in that docstring with nothing
# checking them, and when they drifted all five were wrong at once. The gate is only
# worth having if it fires, so drive it against a synthetic docstring whose numbers
# are deliberately wrong, and confirm each wrong numeral is named.
reset()
sources("thing-source\n")
page("lib_thing", BODY)
_entries, _ = fidx.load_entries()
_nrows = len(fidx.alignment_rows(_entries))
_npages = len(_entries)
os.makedirs(os.path.dirname(fidx.MAINRESULTS), exist_ok=True)


def _mainresults(rows, pages, partial_rows, notform, partial_pages, modules):
    with open(fidx.MAINRESULTS, "w", encoding="utf-8") as fh:
        fh.write(
            "/-!\n"
            f"summary — {rows} `alignment:` rows across {pages} module pages recorded\n"
            f"* **{partial_rows} of {rows} `alignment:` rows are `partial` and {notform} are\n"
            f"  `not-formalized`**, and {partial_pages} of\n  {pages} module pages are `partial`.\n"
            f"A reader should not have to know which of {modules} module pages a\n"
            "headline lives in.\n-/\n"
        )


def _figure_problems():
    probs = []
    fidx.check_mainresults_figures(_entries, probs)
    return probs

# Truthful docstring: silent.
_actual_partial_rows = sum(1 for r in fidx.alignment_rows(_entries) if r["status"] == "partial")
_actual_notform = sum(
    1 for r in fidx.alignment_rows(_entries) if r["status"] == "not-formalized"
)
_actual_partial_pages = sum(1 for e in _entries if e["status"] == "partial")
_mainresults(_nrows, _npages, _actual_partial_rows, _actual_notform,
             _actual_partial_pages, _npages)
expect("figures gate silent when every numeral is right", _figure_problems() == [],
       _figure_problems())

# Every numeral wrong at once — the actual failure mode this gate was built for.
_mainresults(_nrows + 1, _npages + 1, _actual_partial_rows + 1, _actual_notform + 1,
             _actual_partial_pages + 1, _npages + 2)
_probs = _figure_problems()
expect("figures gate catches a wrong row total",
       any("`alignment:` rows;" in p for p in _probs), _probs)
expect("figures gate catches a wrong page total",
       any("module pages;" in p for p in _probs), _probs)
expect("figures gate catches a wrong `partial` row count",
       any("`partial` alignment rows" in p for p in _probs), _probs)
expect("figures gate catches a wrong `not-formalized` count",
       any("`not-formalized` alignment rows" in p for p in _probs), _probs)
expect("figures gate catches a wrong `partial` page count",
       any("`partial` module pages" in p for p in _probs), _probs)
expect("figures gate catches the module-pages sentence",
       any("a headline lives in one of" in p for p in _probs), _probs)

# Reworded away: the gate must say so rather than pass silently, which is the
# failure mode that made these figures rot in the first place.
with open(fidx.MAINRESULTS, "w", encoding="utf-8") as fh:
    fh.write("/-!\nNo figures here at all.\n-/\n")
_probs = _figure_problems()
expect("figures gate reports a reworded/missing sentence rather than passing",
       len(_probs) == 3 and all("missing or reworded" in p for p in _probs), _probs)

# Absent file: silent, so the schema stays reusable by repos with no such module.
os.remove(fidx.MAINRESULTS)
expect("figures gate is silent when MainResults.lean is absent",
       _figure_problems() == [], _figure_problems())

shutil.rmtree(ROOT, ignore_errors=True)
print()
print(f"{'ALL PASSED' if not failures else str(len(failures)) + ' FAILURE(S): ' + ', '.join(failures)}")
sys.exit(1 if failures else 0)
