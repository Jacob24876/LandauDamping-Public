#!/usr/bin/env python3
"""Formalization map index: parse, search, and lookup over the hierarchical
formalization map under ``Docs/formalization_map/``.

Standard-library only (no PyYAML, no third-party deps). Never runs Lean/lake.

Canonical inputs (hand-written):
    Docs/formalization_map/modules/*.md   one page per Lean module

Optional inputs (hand-written):
    Docs/formalization_map/sources.txt                 source-slug registry
    Docs/formalization_map/duplicate_declarations.txt  duplicate-decl allowlist

Generated outputs (disposable, do NOT hand-edit):
    Docs/formalization_map/generated/index.json
    Docs/formalization_map/generated/by_module.md
    Docs/formalization_map/generated/by_namespace.md
    Docs/formalization_map/generated/by_declaration.md
    Docs/formalization_map/generated/by_tag.md
    Docs/formalization_map/generated/CORRESPONDENCE.md   paper <-> Lean tables
    Docs/formalization_map/generated/fidelity.yaml       formalization.yaml blocks

Commands:
    rebuild                          parse module pages, (re)write generated/*
    check                            parse + validate only; nonzero exit on problems
    coverage [-v]                    compare every page against its .lean source:
                                     declarations present in Lean but absent from the
                                     page, and page entries naming nothing real.
                                     Nonzero exit on any gap. This is the ONLY command
                                     that reads Lean source, and the only one that can
                                     catch a page silently under-reporting its module.
    search "<query>"                 ranked full-text search over module entries
    lookup-declaration <name>        modules declaring <name> (exact, else substring)
    lookup-module <module_path>      the entry for a .lean module path
    lookup-import <import_path>      the entry for a dotted import path
    lookup-label "<label>"           alignment rows for a source label (e.g. "Lemma 4.2")
    divergences [<source>]           every recorded paper<->Lean divergence
    tags                             list all tags with counts and member modules

Module-page front matter is a small, fixed line-oriented subset (NOT full YAML),
fenced by '---' lines at the very top of the file:

    ---
    module_path: PDE/HarmonicAnalysis/SobolevLineTrace.lean
    import_path: PDE.HarmonicAnalysis.SobolevLineTrace
    namespace: SobolevLineTrace            # comma-separated if several
    dependency_layer: HarmonicAnalysis
    status: production
    source: landau-damping                 # source slug; required iff `alignment` is used
    provenance:
      - packet: sobolev_line_trace
        milestone: packet_001/M012
    alignment:
      - label: Lemma 4.2                   # the label as it appears in the source
        declaration: SobolevLineTrace.trace_bound
        status: proved                     # proved | partial | not-formalized | comparator-checked
        chapter: 4                         # optional grouping for CORRESPONDENCE
        divergence: one sentence saying exactly how the Lean statement is
          narrower than the source (REQUIRED when status is `partial`,
          allowed on any status)
      - label: Prop 2.1                    # a row may name its OWN source,
        source: some-other-paper           #   overriding the page's `source:`
        declaration: SobolevLineTrace.aux
        status: proved
    tags:
      - sobolev
      - line-trace
    ---

`alignment` is the fidelity/divergence record: it maps source (paper) labels to
Lean declarations and states, per row, where the Lean statement is narrower than
the paper. It is write-as-you-go on purpose — the information is cheap to record
while formalizing and expensive to reconstruct afterwards. `rebuild` renders it
into `generated/CORRESPONDENCE.md` and the `alignment` / `fidelity.divergences`
blocks of `generated/fidelity.yaml` (mathlib-initiative `formalization.yaml`
schema), so neither artifact is ever hand-maintained.

A `not-formalized` row may omit `declaration` — that is how a source result is
tracked as known-but-not-yet-done. Every other status requires one.

A row-level `source:` overrides the page's for that row, and is how a module
whose declarations come from more than one paper keeps all of them in the
fidelity record. This happens whenever the Lean is split by proof milestone
rather than by source document. The page `source:` stays the module's primary
paper; if every row carries its own, the page key may be omitted.

Declarations are read from body sections whose heading (## ...) begins with
"Main" or mentions definition/theorem/lemma/declaration: each bullet's leading
run of `backtick` tokens is captured as declaration name(s); the remaining text
is the role.
"""

from __future__ import annotations

import json
import os
import re
import sys

# Ensure unicode math glyphs in module pages print on any console (e.g. Windows
# cp1252) without crashing.
for _stream in ("stdout", "stderr"):
    try:
        getattr(sys, _stream).reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

# ---------------------------------------------------------------------------
# Paths
# ---------------------------------------------------------------------------

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(SCRIPT_DIR)
FMAP_DIR = os.path.join(REPO_ROOT, "Docs", "formalization_map")
MODULES_DIR = os.path.join(FMAP_DIR, "modules")
GENERATED_DIR = os.path.join(FMAP_DIR, "generated")
MAINRESULTS = os.path.join(REPO_ROOT, "LandauDamping", "Book", "MainResults.lean")

# Dependency-layer taxonomy for AnalysisBase (roughly ordered low → high). The
# base itself hosts the lower/cross-cutting layers; the domain-flavored names
# (Fluid/Kinetic/Stochastic/…) are reserved so downstream module pages can reuse
# this same index schema without editing the enum.
ALLOWED_LAYERS = {
    "Meta", "Ambient", "Geometry", "Measure",
    "FunctionalAnalysis", "Continuation", "HarmonicAnalysis",
    "FunctionSpaces", "DifferentialOperators", "Transport", "Probability",
    "Elliptic", "Parabolic", "Hyperbolic", "Dispersive",
    "Fluid", "Kinetic", "Stochastic", "Stability", "Asymptotics",
}
ALLOWED_STATUS = {"production", "partial", "scaffold", "deferred", "unknown"}

REQUIRED_KEYS = ("module_path", "import_path", "namespace", "dependency_layer", "status")

# --- Fidelity / divergence tracking (the `alignment` front-matter block) -----
# Status of one source-label -> Lean-declaration correspondence. Mirrors the
# CORRESPONDENCE.md vocabulary in ANALYSIS_BASE_ADOPTION_PLAN.md §5.4.
ALIGNMENT_STATUS = {
    "proved",              # Lean statement proved, faithful to the source
    "partial",             # proved but narrower than the source -> divergence REQUIRED
    "not-formalized",      # tracked source result with no Lean declaration yet
    "comparator-checked",  # proved AND confirmed by the Mathlib-only comparator
}
# Statuses that must name a Lean declaration.
ALIGNMENT_STATUS_NEEDS_DECL = ALIGNMENT_STATUS - {"not-formalized"}
ALIGNMENT_KEYS = {"label", "declaration", "status", "divergence", "chapter", "source"}
# List-valued front-matter blocks (`key:` with an empty value, then indented items).
BLOCK_KEYS = ("provenance", "tags", "alignment")

# Body sections that contain declaration bullets.
DECL_SECTION_RE = re.compile(
    r"(?i)\b(main|definition|definitions|theorem|theorems|lemma|lemmas|declaration|declarations)\b"
)
# Leading run of `backtick` identifier tokens on a bullet line.
LEADING_BACKTICK_RE = re.compile(r"^`([^`]+)`[\s,/]*")
# Lean identifiers routinely carry unicode letter-like suffixes (`ₗᵢ`, `ᵐ`, `₊`, greek).
# Allow the ranges Lean actually uses: greek/coptic, phonetic-extension superscripts
# (`ᵐ` U+1D50, `ᵢ` U+1D62), sub/superscripts (`ₗ` U+2097), and letterlike symbols.
_IDENT_EXTRA = r"Ͱ-Ͽᴀ-ᵿᶀ-ᶿ⁰-₟℀-⅏"
IDENT_RE = re.compile(
    r"^[A-Za-z_" + _IDENT_EXTRA + r"][A-Za-z0-9_.'!" + _IDENT_EXTRA + r"]*$"
)

# Sections we surface as searchable prose, keyed by a normalized header substring.
ROLE_SECTIONS = {
    "mathematical role": "role",
    "downstream": "downstream",
    "compatibility": "compatibility",
    "deferred": "deferred",
    "imports": "imports",
}


# ---------------------------------------------------------------------------
# Parsing
# ---------------------------------------------------------------------------

class ParseError(Exception):
    pass


def _parse_front_matter(lines, path):
    """Return (front_matter_dict, body_line_index). Raises ParseError if the
    leading '---' fence is malformed."""
    if not lines or lines[0].strip() != "---":
        raise ParseError(f"{path}: missing opening '---' front-matter fence")
    fm_lines = []
    end = None
    for i in range(1, len(lines)):
        if lines[i].strip() == "---":
            end = i
            break
        fm_lines.append(lines[i])
    if end is None:
        raise ParseError(f"{path}: missing closing '---' front-matter fence")

    fm = {"namespace": [], "provenance": [], "tags": [], "alignment": []}
    current_block = None   # 'provenance' | 'tags' | 'alignment' | None
    last_key = None        # last scalar key set inside the current record (for folding)
    for raw in fm_lines:
        if not raw.strip():
            continue
        indent = len(raw) - len(raw.lstrip())
        stripped = raw.strip()

        if indent == 0:
            m = re.match(r"^([A-Za-z_][A-Za-z0-9_]*):\s*(.*)$", stripped)
            if not m:
                raise ParseError(f"{path}: cannot parse front-matter line: {raw!r}")
            key, val = m.group(1), m.group(2).strip()
            if key in BLOCK_KEYS and val == "":
                current_block = key
                last_key = None
                continue
            current_block = None
            last_key = None
            if key == "namespace":
                fm["namespace"] = [s.strip() for s in val.split(",") if s.strip()]
            else:
                fm[key] = val
        else:
            # Indented line: belongs to the current block.
            if current_block == "tags":
                m = re.match(r"^-\s*(.+)$", stripped)
                if m:
                    fm["tags"].append(m.group(1).strip())
            elif current_block == "provenance":
                m = re.match(r"^-\s*packet:\s*(.*)$", stripped)
                if m:
                    fm["provenance"].append({"packet": m.group(1).strip(), "milestone": ""})
                else:
                    m2 = re.match(r"^(packet|milestone):\s*(.*)$", stripped)
                    if m2 and fm["provenance"]:
                        fm["provenance"][-1][m2.group(1)] = m2.group(2).strip()
            elif current_block == "alignment":
                m = re.match(r"^-\s*([A-Za-z_][A-Za-z0-9_]*):\s*(.*)$", stripped)
                if m:
                    # `- key: value` opens a new alignment record.
                    fm["alignment"].append({m.group(1): m.group(2).strip()})
                    last_key = m.group(1)
                    continue
                m2 = re.match(r"^([A-Za-z_][A-Za-z0-9_]*):\s*(.*)$", stripped)
                if m2 and fm["alignment"]:
                    fm["alignment"][-1][m2.group(1)] = m2.group(2).strip()
                    last_key = m2.group(1)
                elif fm["alignment"] and last_key:
                    # Continuation line: fold into the last scalar (long
                    # `divergence:` sentences wrap across lines).
                    prev = fm["alignment"][-1].get(last_key, "")
                    fm["alignment"][-1][last_key] = (prev + " " + stripped).strip()
            # else: stray indented line outside a block -> ignored
    return fm, end + 1


def _parse_body(lines, start):
    """Parse body sections. Returns (title, sections) where sections maps a
    normalized section key -> list of text lines, plus declarations."""
    title = ""
    sections = {}            # header_text -> list[str]
    declarations = []        # list[(name, role)]
    cur_header = None
    cur_is_decl = False

    for raw in lines[start:]:
        line = raw.rstrip("\n")
        h1 = re.match(r"^#\s+(.*)$", line)
        h2 = re.match(r"^##\s+(.*)$", line)
        if h1 and not title:
            title = h1.group(1).strip()
            continue
        if h2:
            cur_header = h2.group(1).strip()
            sections.setdefault(cur_header, [])
            cur_is_decl = bool(DECL_SECTION_RE.search(cur_header))
            continue
        if cur_header is not None:
            sections[cur_header].append(line)
        if cur_is_decl:
            bullet = re.match(r"^\s*-\s+(.*)$", line)
            if bullet:
                rest = bullet.group(1).strip()
                names = []
                while True:
                    m = LEADING_BACKTICK_RE.match(rest)
                    if not m:
                        break
                    tok = m.group(1).strip()
                    if IDENT_RE.match(tok):
                        names.append(tok)
                    rest = rest[m.end():]
                role = rest.strip(" -—:")
                for nm in names:
                    declarations.append((nm, role if role else ""))
    return title, sections, declarations


def parse_module_page(path):
    with open(path, "r", encoding="utf-8") as f:
        lines = f.read().splitlines(keepends=False)
    fm, body_start = _parse_front_matter(lines, path)
    title, sections, declarations = _parse_body(lines, body_start)

    # De-dup declaration names (keep first role seen) preserving order.
    seen = {}
    decls = []
    for name, role in declarations:
        if name not in seen:
            seen[name] = True
            decls.append({"name": name, "role": role})

    def section_text(*keys):
        out = []
        for header, body in sections.items():
            hl = header.lower()
            if any(k in hl for k in keys):
                out.append("\n".join(body).strip())
        return "\n".join(t for t in out if t).strip()

    # Normalize alignment records to a fixed shape; unknown keys are kept so
    # validation can report them rather than silently dropping a typo'd field.
    alignment = []
    for rec in fm.get("alignment", []):
        row = {k: "" for k in
               ("label", "declaration", "status", "divergence", "chapter", "source")}
        row.update(rec)
        alignment.append(row)

    entry = {
        "page": os.path.relpath(path, REPO_ROOT).replace("\\", "/"),
        "title": title,
        "module_path": fm.get("module_path", ""),
        "import_path": fm.get("import_path", ""),
        "namespace": fm.get("namespace", []),
        "dependency_layer": fm.get("dependency_layer", ""),
        "status": fm.get("status", ""),
        "source": fm.get("source", ""),
        "provenance": fm.get("provenance", []),
        "alignment": alignment,
        "tags": fm.get("tags", []),
        "declarations": decls,
        "role": section_text("mathematical role"),
        "downstream": section_text("downstream"),
        "compatibility": section_text("compatibility"),
        "deferred": section_text("deferred"),
        "imports": section_text("import"),
        "_front_matter": fm,
    }
    return entry


def load_entries():
    """Parse every module page. Returns (entries, parse_errors)."""
    entries = []
    errors = []
    if not os.path.isdir(MODULES_DIR):
        return entries, [f"modules directory not found: {MODULES_DIR}"]
    for name in sorted(os.listdir(MODULES_DIR)):
        if not name.endswith(".md"):
            continue
        path = os.path.join(MODULES_DIR, name)
        try:
            entries.append(parse_module_page(path))
        except ParseError as e:
            errors.append(str(e))
        except Exception as e:  # pragma: no cover - defensive
            errors.append(f"{path}: unexpected parse error: {e}")
    return entries, errors


# ---------------------------------------------------------------------------
# Validation
# ---------------------------------------------------------------------------

def load_duplicate_allowlist():
    """Optional allowlist for declaration names permitted in multiple modules.
    File: Docs/formalization_map/duplicate_declarations.txt (one name per line,
    '#' comments allowed). Missing file => empty allowlist."""
    path = os.path.join(FMAP_DIR, "duplicate_declarations.txt")
    allow = set()
    if os.path.isfile(path):
        with open(path, "r", encoding="utf-8") as f:
            for line in f:
                line = line.split("#", 1)[0].strip()
                if line:
                    allow.add(line)
    return allow


def load_sources():
    """Optional source registry mapping a source slug to a human title.
    File: Docs/formalization_map/sources.txt, one `slug: Title (arXiv:…)` per
    line ('#' comments allowed). Missing/empty file => slugs are unconstrained
    and used verbatim as headings."""
    path = os.path.join(FMAP_DIR, "sources.txt")
    sources = {}
    if os.path.isfile(path):
        with open(path, "r", encoding="utf-8") as f:
            for line in f:
                line = line.split("#", 1)[0].strip()
                if not line:
                    continue
                slug, _, title = line.partition(":")
                sources[slug.strip()] = title.strip() or slug.strip()
    return sources


def validate_alignment(entries, problems):
    """Validate the `alignment` (fidelity/divergence) records across all pages.
    Appends to `problems` in place."""
    known_sources = load_sources()
    # Every declaration the index knows about, for typo-catching.
    all_decls = {d["name"] for e in entries for d in e["declarations"]}
    seen_rows = {}

    for e in entries:
        page = e["page"]
        rows = e["alignment"]
        if not rows:
            continue
        source = e.get("source", "")
        # A row may override the page's `source:` — a module whose declarations
        # come from more than one paper (common when the Lean is split by proof
        # milestone rather than by source document) would otherwise have to leave
        # the off-source declarations out of the fidelity record entirely.
        if not source and not all(row.get("source") for row in rows):
            problems.append(
                f"{page}: has {len(rows)} alignment row(s) but no 'source' front-matter key "
                f"(a source label is meaningless without the source it labels; "
                f"either set a page 'source:' or give every row its own)"
            )
        elif source and known_sources and source not in known_sources:
            problems.append(
                f"{page}: unknown source '{source}' "
                f"(add it to Docs/formalization_map/sources.txt; "
                f"known: {', '.join(sorted(known_sources))})"
            )

        for i, row in enumerate(rows, start=1):
            where = f"{page}: alignment row {i}"
            # The source this row is actually labelled against.
            row_source = row.get("source") or source
            if row.get("source") and known_sources and row["source"] not in known_sources:
                problems.append(
                    f"{where}: unknown source '{row['source']}' "
                    f"(add it to Docs/formalization_map/sources.txt; "
                    f"known: {', '.join(sorted(known_sources))})"
                )
            for key in row:
                if key not in ALIGNMENT_KEYS:
                    problems.append(
                        f"{where}: unknown key '{key}' "
                        f"(allowed: {', '.join(sorted(ALIGNMENT_KEYS))})"
                    )
            label, decl = row["label"], row["declaration"]
            status, divergence = row["status"], row["divergence"]

            if not label:
                problems.append(f"{where}: missing required 'label'")
            if not status:
                problems.append(
                    f"{where} ('{label}'): missing required 'status' "
                    f"(one of: {', '.join(sorted(ALIGNMENT_STATUS))})"
                )
            elif status not in ALIGNMENT_STATUS:
                problems.append(
                    f"{where} ('{label}'): unknown status '{status}' "
                    f"(allowed: {', '.join(sorted(ALIGNMENT_STATUS))})"
                )
            # The rule this whole block exists to enforce: a statement that is
            # narrower than the paper must say how, at the moment it is written.
            if status == "partial" and not divergence:
                problems.append(
                    f"{where} ('{label}'): status 'partial' requires a 'divergence' "
                    f"sentence stating how the Lean statement is narrower than the source"
                )
            if decl:
                if not IDENT_RE.match(decl):
                    problems.append(f"{where} ('{label}'): malformed declaration '{decl}'")
                elif decl not in all_decls:
                    problems.append(
                        f"{where} ('{label}'): declaration '{decl}' is not declared by any "
                        f"module page (typo, or missing from a '## Main …' section)"
                    )
            elif status in ALIGNMENT_STATUS_NEEDS_DECL:
                problems.append(
                    f"{where} ('{label}'): status '{status}' requires a 'declaration' "
                    f"(only 'not-formalized' rows may omit one)"
                )

            key = (row_source, label, decl)
            if label and key in seen_rows:
                problems.append(
                    f"{where}: duplicate alignment row '{row_source}' / '{label}' / '{decl}' "
                    f"(also in {seen_rows[key]})"
                )
            else:
                seen_rows[key] = page


def validate(entries, parse_errors):
    """Return a list of problem strings (empty == clean)."""
    problems = list(parse_errors)

    seen_module = {}
    seen_import = {}
    decl_owners = {}
    allow_dup = load_duplicate_allowlist()

    for e in entries:
        page = e["page"]

        for key in REQUIRED_KEYS:
            val = e.get(key)
            if not val:
                problems.append(f"{page}: missing required front-matter key '{key}'")
        if not e["namespace"]:
            problems.append(f"{page}: missing required front-matter key 'namespace'")

        layer = e["dependency_layer"]
        if layer and layer not in ALLOWED_LAYERS:
            problems.append(
                f"{page}: unknown dependency_layer '{layer}' "
                f"(allowed: {', '.join(sorted(ALLOWED_LAYERS))})"
            )
        status = e["status"]
        if status and status not in ALLOWED_STATUS:
            problems.append(
                f"{page}: unknown status '{status}' "
                f"(allowed: {', '.join(sorted(ALLOWED_STATUS))})"
            )

        mp = e["module_path"]
        if mp:
            if mp in seen_module:
                problems.append(f"{page}: duplicate module_path '{mp}' "
                                f"(also in {seen_module[mp]})")
            else:
                seen_module[mp] = page
            if not mp.endswith(".lean"):
                problems.append(f"{page}: module_path '{mp}' does not end in .lean")
            else:
                abs_lean = os.path.join(REPO_ROOT, mp.replace("/", os.sep))
                if not os.path.isfile(abs_lean):
                    problems.append(f"{page}: referenced .lean file does not exist: {mp}")

        ip = e["import_path"]
        if ip:
            if ip in seen_import:
                problems.append(f"{page}: duplicate import_path '{ip}' "
                                f"(also in {seen_import[ip]})")
            else:
                seen_import[ip] = page

        if not e["declarations"]:
            problems.append(f"{page}: no declarations parsed (malformed Main sections?)")

        for d in e["declarations"]:
            decl_owners.setdefault(d["name"], set()).add(mp or page)

    for name, owners in sorted(decl_owners.items()):
        if len(owners) > 1 and name not in allow_dup:
            problems.append(
                f"duplicate declaration '{name}' in multiple modules: "
                f"{', '.join(sorted(owners))} "
                f"(add to Docs/formalization_map/duplicate_declarations.txt to allow)"
            )

    validate_alignment(entries, problems)
    check_mainresults_figures(entries, problems)

    return problems


# `Book/MainResults.lean`'s docstring quotes five corpus totals. Each pattern below
# names the numerals this gate owns; the surrounding prose is deliberately not
# generated, because an honest summary of a *conditional* theorem is a judgement and
# generating it would trade a stale number for stale prose (register `HYG-mainresults-figures`,
# sign-off Q2, option (A) over (C)).
_MR_TOTALS_RE = re.compile(
    r"(\d+) `alignment:` rows across (\d+) module pages", re.MULTILINE
)
_MR_BREAKDOWN_RE = re.compile(
    r"\*\*(\d+) of (\d+) `alignment:` rows are `partial` and (\d+) are\s+"
    r"`not-formalized`\*\*, and (\d+) of\s+(\d+) module pages are `partial`",
    re.MULTILINE,
)
_MR_MODULES_RE = re.compile(r"should not have to know which of (\d+) module pages")


def check_mainresults_figures(entries, problems):
    """Gate the five corpus figures in `Book/MainResults.lean`'s docstring.

    Added after `HYG-mainresults-figures` fired at the P07 landing. That entry had
    deferred the choice to "the next drift", on the reasoning that one worked example
    of this pattern (`check_deferrals.check_header_counts`) justifies it and two make
    it a convention. The drift, when it came, was not marginal: **all five** figures
    were wrong at once -- 194 rows against an actual 244, 67 pages against 81, 60
    `partial` rows against 74, 12 `partial` pages against 13 -- and then the
    hand-corrected replacements went stale *inside the same commit*, because a fix
    landing alongside split one alignment row into three. Corrected twice by hand in
    one sitting is the whole argument for this function.

    Deliberately narrow. It checks numerals against the index and nothing else: the
    prose that interprets them stays hand-written, per that entry's own reasoning.
    A sixth figure ("which of N modules") was folded onto the page count when this
    landed, because it counted `.lean` files -- a quantity with no single source of
    truth in this script -- and an ungateable number in a gated paragraph is the
    thing that rots.
    """
    # Absent file: skip, do not fail. This script's schema is meant to be reused by
    # repos that have no `Book/MainResults.lean` (see the dependency-layer enum's
    # note), and the self-test drives `validate` against a synthetic corpus in a temp
    # dir. Deleting the real file cannot silently un-gate the figures, because
    # `MainResults.lean` has a module page and `validate` already fails on a page whose
    # `module_path` does not resolve.
    if not os.path.isfile(MAINRESULTS):
        return
    with open(MAINRESULTS, encoding="utf-8") as fh:
        text = fh.read()

    rows = alignment_rows(entries)
    actual = {
        "rows": len(rows),
        "pages": len(entries),
        "partial_rows": sum(1 for r in rows if r["status"] == "partial"),
        "notform_rows": sum(1 for r in rows if r["status"] == "not-formalized"),
        "partial_pages": sum(1 for e in entries if e["status"] == "partial"),
    }

    m = _MR_TOTALS_RE.search(text)
    if not m:
        problems.append(
            "MainResults figures: the '<N> `alignment:` rows across <M> module pages' "
            "sentence is missing or reworded - this gate reads it, so keep that shape"
        )
    else:
        if int(m.group(1)) != actual["rows"]:
            problems.append(
                f"MainResults docstring claims {m.group(1)} `alignment:` rows; "
                f"there are {actual['rows']}"
            )
        if int(m.group(2)) != actual["pages"]:
            problems.append(
                f"MainResults docstring claims {m.group(2)} module pages; "
                f"there are {actual['pages']}"
            )

    m = _MR_BREAKDOWN_RE.search(text)
    if not m:
        problems.append(
            "MainResults figures: the '<A> of <B> `alignment:` rows are `partial` and "
            "<C> are `not-formalized`, and <D> of <E> module pages are `partial`' "
            "sentence is missing or reworded - this gate reads it, so keep that shape"
        )
    else:
        for got, key, what in (
            (m.group(1), "partial_rows", "`partial` alignment rows"),
            (m.group(2), "rows", "alignment rows (in the breakdown sentence)"),
            (m.group(3), "notform_rows", "`not-formalized` alignment rows"),
            (m.group(4), "partial_pages", "`partial` module pages"),
            (m.group(5), "pages", "module pages (in the breakdown sentence)"),
        ):
            if int(got) != actual[key]:
                problems.append(
                    f"MainResults docstring claims {got} {what}; there are {actual[key]}"
                )

    m = _MR_MODULES_RE.search(text)
    if not m:
        problems.append(
            "MainResults figures: the 'should not have to know which of <N> module "
            "pages' sentence is missing or reworded - this gate reads it, so keep "
            "that shape (it was 'N modules', counting .lean files, until this gate "
            "landed; it now tracks the page count so it has a source of truth)"
        )
    elif int(m.group(1)) != actual["pages"]:
        problems.append(
            f"MainResults docstring claims a headline lives in one of {m.group(1)} "
            f"module pages; there are {actual['pages']}"
        )


def alignment_rows(entries):
    """Flatten every alignment record into source-ordered rows, each carrying the
    owning module's context and the declaration's role text (the 'Statement'
    column of CORRESPONDENCE)."""
    rows = []
    for e in entries:
        roles = {d["name"]: d["role"] for d in e["declarations"]}
        for r in e["alignment"]:
            rows.append({
                # Row-level `source:` wins over the page's, so a multi-source
                # module's rows group under the paper each one actually cites.
                "source": r.get("source") or e.get("source", ""),
                "chapter": r["chapter"],
                "label": r["label"],
                "declaration": r["declaration"],
                "status": r["status"],
                "divergence": r["divergence"],
                "statement": " ".join(roles.get(r["declaration"], "").split()),
                "module_path": e["module_path"],
                "page": e["page"],
            })

    def sort_key(r):
        # Group by source, then chapter (numeric-aware), then label.
        ch = r["chapter"]
        return (r["source"], (0, int(ch)) if ch.isdigit() else (1, 0), ch, r["label"].lower())

    rows.sort(key=sort_key)
    return rows


# ---------------------------------------------------------------------------
# Generation
# ---------------------------------------------------------------------------

GEN_HEADER = (
    "<!-- GENERATED by scripts/formalization_index.py — DO NOT EDIT BY HAND.\n"
    "     Edit the canonical module pages under Docs/formalization_map/modules/,\n"
    "     then run: python scripts/formalization_index.py rebuild -->\n\n"
)


def build_index(entries):
    index = {
        "schema_version": "1.1",
        "generator": "scripts/formalization_index.py",
        "module_count": len(entries),
        "modules": [],
    }
    for e in sorted(entries, key=lambda x: x["module_path"]):
        index["modules"].append({
            "page": e["page"],
            "title": e["title"],
            "module_path": e["module_path"],
            "import_path": e["import_path"],
            "namespace": e["namespace"],
            "dependency_layer": e["dependency_layer"],
            "status": e["status"],
            "source": e.get("source", ""),
            "provenance": e["provenance"],
            "alignment": e["alignment"],
            "tags": e["tags"],
            "declarations": [d["name"] for d in e["declarations"]],
        })
    rows = alignment_rows(entries)
    index["alignment_summary"] = {
        "row_count": len(rows),
        "divergence_count": sum(1 for r in rows if r["divergence"]),
        "by_status": {
            s: sum(1 for r in rows if r["status"] == s)
            for s in sorted(ALIGNMENT_STATUS) if any(r["status"] == s for r in rows)
        },
    }
    return index


def write_generated(entries):
    os.makedirs(GENERATED_DIR, exist_ok=True)
    index = build_index(entries)

    with open(os.path.join(GENERATED_DIR, "index.json"), "w", encoding="utf-8") as f:
        json.dump(index, f, indent=2, ensure_ascii=False)
        f.write("\n")

    # by_module.md
    lines = [GEN_HEADER, "# Index by module\n"]
    for e in sorted(entries, key=lambda x: x["module_path"]):
        page_link = os.path.relpath(
            os.path.join(REPO_ROOT, e["page"]), GENERATED_DIR).replace("\\", "/")
        lines.append(f"## `{e['module_path']}`\n")
        lines.append(f"- page: [{e['page']}]({page_link})")
        lines.append(f"- import: `{e['import_path']}`")
        lines.append(f"- namespace: {', '.join('`%s`' % n for n in e['namespace'])}")
        lines.append(f"- layer: {e['dependency_layer']} · status: {e['status']}")
        if e["tags"]:
            lines.append(f"- tags: {', '.join(e['tags'])}")
        decls = [d["name"] for d in e["declarations"]]
        if decls:
            lines.append(f"- declarations ({len(decls)}): "
                         + ", ".join("`%s`" % d for d in decls))
        lines.append("")
    _write("\n".join(lines), "by_module.md")

    # by_namespace.md
    ns_map = {}
    for e in entries:
        for ns in e["namespace"]:
            ns_map.setdefault(ns, []).append(e)
    lines = [GEN_HEADER, "# Index by namespace\n"]
    for ns in sorted(ns_map):
        lines.append(f"## `{ns}`\n")
        for e in sorted(ns_map[ns], key=lambda x: x["module_path"]):
            lines.append(f"- `{e['module_path']}` — {e['title']}")
        lines.append("")
    _write("\n".join(lines), "by_namespace.md")

    # by_declaration.md
    decl_map = {}
    for e in entries:
        for d in e["declarations"]:
            decl_map.setdefault(d["name"], []).append(e)
    lines = [GEN_HEADER, "# Index by declaration\n",
             f"_{len(decl_map)} declarations across {len(entries)} modules._\n"]
    for name in sorted(decl_map, key=str.lower):
        owners = ", ".join("`%s`" % e["module_path"] for e in decl_map[name])
        lines.append(f"- `{name}` — {owners}")
    _write("\n".join(lines) + "\n", "by_declaration.md")

    # by_tag.md
    tag_map = {}
    for e in entries:
        for t in e["tags"]:
            tag_map.setdefault(t, []).append(e)
    lines = [GEN_HEADER, "# Index by tag\n"]
    for t in sorted(tag_map, key=str.lower):
        members = ", ".join("`%s`" % e["module_path"] for e in tag_map[t])
        lines.append(f"## {t} ({len(tag_map[t])})\n")
        lines.append(f"- {members}\n")
    _write("\n".join(lines), "by_tag.md")

    write_correspondence(entries)
    write_fidelity_yaml(entries)

    return index


def _md_cell(text, limit=240):
    """One markdown table cell: single line, pipes escaped, bounded length."""
    t = " ".join((text or "").split())
    if len(t) > limit:
        t = t[: limit - 1].rstrip() + "…"
    return t.replace("|", "\\|")


def write_correspondence(entries):
    """paper <-> Lean tables, one per source (subdivided by chapter), each
    followed by that chapter's divergence list. ADOPTION_PLAN §5.4 format."""
    rows = alignment_rows(entries)
    titles = load_sources()

    out = [GEN_HEADER.replace("module pages under Docs/formalization_map/modules/",
                              "`alignment:` blocks in Docs/formalization_map/modules/"),
           "# Correspondence: source ↔ Lean\n"]
    if not rows:
        out.append("_No `alignment:` records yet. Add them to module pages as statements "
                   "are formalized — see `Docs/formalization_map/README.md`._\n")
        _write("\n".join(out), "CORRESPONDENCE.md")
        return

    out.append(f"_{len(rows)} statement(s); "
               f"{sum(1 for r in rows if r['divergence'])} recorded divergence(s)._\n")

    by_source = {}
    for r in rows:
        by_source.setdefault(r["source"], []).append(r)

    for source in sorted(by_source):
        out.append(f"## {titles.get(source, source)}\n")
        if titles.get(source, source) != source:
            out.append(f"`source: {source}`\n")
        by_chapter = {}
        for r in by_source[source]:
            by_chapter.setdefault(r["chapter"], []).append(r)
        for chapter in sorted(by_chapter, key=lambda c: ((0, int(c)) if c.isdigit()
                                                         else (1, 0), c)):
            chapter_rows = by_chapter[chapter]
            if chapter:
                out.append(f"### Chapter {chapter}\n")
            out.append("| Source label | Statement | Lean declaration | File | Status |")
            out.append("|---|---|---|---|---|")
            for r in chapter_rows:
                # No declaration => no Lean statement and no file to point at;
                # the row's only job is to record that the source result exists.
                decl = f"`{r['declaration']}`" if r["declaration"] else "—"
                mod = (f"`{r['module_path']}`"
                       if r["declaration"] and r["module_path"] else "—")
                statement = _md_cell(r["statement"]) or "—"
                out.append(f"| {_md_cell(r['label'], 80)} | {statement} "
                           f"| {decl} | {mod} | {r['status']} |")
            out.append("")
            divs = [r for r in chapter_rows if r["divergence"]]
            if divs:
                out.append("**Divergences**\n")
                for r in divs:
                    out.append(f"- *{_md_cell(r['label'], 80)}* "
                               f"({r['status']}) — {_md_cell(r['divergence'], 600)}")
                out.append("")
    _write("\n".join(out), "CORRESPONDENCE.md")


def _yaml_str(s):
    """Double-quoted YAML scalar (safe for labels/prose containing : # ' etc.)."""
    return '"' + " ".join((s or "").split()).replace("\\", "\\\\").replace('"', '\\"') + '"'


def write_fidelity_yaml(entries):
    """The `alignment.statements[]` and `fidelity.divergences[]` blocks of the
    mathlib-initiative `formalization.yaml`, generated from the same records
    that produce CORRESPONDENCE.md. Paste/include into the repo's
    formalization.yaml — never hand-maintain these two blocks."""
    rows = alignment_rows(entries)
    titles = load_sources()

    out = [
        "# GENERATED by scripts/formalization_index.py — DO NOT EDIT BY HAND.",
        "# Edit the `alignment:` blocks in Docs/formalization_map/modules/,",
        "# then run: python scripts/formalization_index.py rebuild",
        "#",
        "# These are the `alignment` and `fidelity` blocks of the",
        "# mathlib-initiative formalization.yaml schema.",
        "",
    ]

    used_sources = sorted({r["source"] for r in rows if r["source"]})
    if used_sources:
        out.append("sources:")
        for s in used_sources:
            out.append(f"  - id: {_yaml_str(s)}")
            out.append(f"    title: {_yaml_str(titles.get(s, s))}")
        out.append("")

    out.append("alignment:")
    if not rows:
        out.append("  statements: []")
    else:
        out.append("  statements:")
        for r in rows:
            out.append(f"    - source: {_yaml_str(r['source'])}")
            out.append(f"      label: {_yaml_str(r['label'])}")
            if r["chapter"]:
                out.append(f"      chapter: {_yaml_str(r['chapter'])}")
            if r["declaration"]:
                out.append(f"      declaration: {r['declaration']}")
                out.append(f"      file: {_yaml_str(r['module_path'])}")
            out.append(f"      status: {r['status']}")
    out.append("")

    divs = [r for r in rows if r["divergence"]]
    out.append("fidelity:")
    if not divs:
        out.append("  divergences: []")
    else:
        out.append("  divergences:")
        for r in divs:
            out.append(f"    - source: {_yaml_str(r['source'])}")
            out.append(f"      label: {_yaml_str(r['label'])}")
            if r["declaration"]:
                out.append(f"      declaration: {r['declaration']}")
            out.append(f"      status: {r['status']}")
            out.append(f"      note: {_yaml_str(r['divergence'])}")
    _write("\n".join(out), "fidelity.yaml")


def _write(text, name):
    with open(os.path.join(GENERATED_DIR, name), "w", encoding="utf-8") as f:
        f.write(text)
        if not text.endswith("\n"):
            f.write("\n")


# ---------------------------------------------------------------------------
# Search & lookup
# ---------------------------------------------------------------------------

def _entry_haystacks(e):
    """Yield (field_name, weight, text) tuples for ranked search."""
    yield ("module_path", 5, e["module_path"])
    yield ("import_path", 5, e["import_path"])
    yield ("namespace", 4, " ".join(e["namespace"]))
    yield ("title", 4, e["title"])
    yield ("declaration", 6, " ".join(d["name"] for d in e["declarations"]))
    yield ("tag", 4, " ".join(e["tags"]))
    yield ("provenance", 2,
           " ".join("%s %s" % (p.get("packet", ""), p.get("milestone", ""))
                    for p in e["provenance"]))
    yield ("source-label", 5, " ".join(r["label"] for r in e["alignment"]))
    yield ("divergence", 2, " ".join(r["divergence"] for r in e["alignment"]))
    yield ("role", 2, e["role"])
    yield ("downstream", 1, e["downstream"])
    yield ("compatibility", 1, e["compatibility"])
    yield ("deferred", 1, e["deferred"])
    yield ("imports", 1, e["imports"])


def search(entries, query, limit=20):
    q = query.lower().strip()
    terms = [t for t in re.split(r"\s+", q) if t]
    results = []
    for e in entries:
        score = 0
        matched_fields = {}
        for field, weight, text in _entry_haystacks(e):
            tl = (text or "").lower()
            if not tl:
                continue
            for term in terms:
                c = tl.count(term)
                if c:
                    score += weight * c
                    matched_fields.setdefault(field, 0)
                    matched_fields[field] += c
        # whole-phrase bonus
        for field, weight, text in _entry_haystacks(e):
            if q and q in (text or "").lower():
                score += weight
        if score > 0:
            results.append((score, matched_fields, e))
    results.sort(key=lambda r: (-r[0], r[2]["module_path"]))
    return results[:limit]


def print_search_results(results, query):
    if not results:
        print(f"No matches for {query!r}.")
        return
    print(f"{len(results)} match(es) for {query!r}:\n")
    for score, fields, e in results:
        fld = ", ".join("%s×%d" % (k, v) for k, v in sorted(fields.items()))
        print(f"• {e['module_path']}  [{', '.join(e['namespace'])}]  (score {score})")
        print(f"    page: {e['page']}")
        print(f"    matched: {fld}")
        # show a few matching declaration names
        ql = query.lower()
        hits = [d["name"] for d in e["declarations"] if any(
            t in d["name"].lower() for t in ql.split())]
        if hits:
            print(f"    decls: {', '.join(hits[:8])}"
                  + (" …" if len(hits) > 8 else ""))
        if e["role"]:
            snippet = " ".join(e["role"].split())[:160]
            print(f"    role: {snippet}")
        print()


def print_entry(e, full=True):
    print(f"# {e['title']}")
    print(f"module_path : {e['module_path']}")
    print(f"import_path : {e['import_path']}")
    print(f"namespace   : {', '.join(e['namespace'])}")
    print(f"layer/status: {e['dependency_layer']} / {e['status']}")
    print(f"page        : {e['page']}")
    if e["provenance"]:
        prov = "; ".join("%s @ %s" % (p.get("packet", "?"), p.get("milestone", "?"))
                         for p in e["provenance"])
        print(f"provenance  : {prov}")
    if e["tags"]:
        print(f"tags        : {', '.join(e['tags'])}")
    if e["alignment"]:
        print(f"alignment   : source '{e.get('source', '')}' — {len(e['alignment'])} row(s)")
        for r in e["alignment"]:
            print(f"  - {r['label']} → {r['declaration'] or '(none)'}  [{r['status']}]")
            if r["divergence"]:
                print(f"      divergence: {' '.join(r['divergence'].split())[:300]}")
    decls = [d["name"] for d in e["declarations"]]
    print(f"declarations ({len(decls)}):")
    for d in decls:
        print(f"  - {d}")
    if full and e["role"]:
        print("\nrole:")
        print("  " + " ".join(e["role"].split())[:600])
    if full and e["downstream"]:
        print("\ndownstream:")
        print("  " + " ".join(e["downstream"].split())[:400])


def lookup_declaration(entries, name):
    exact = []
    for e in entries:
        for d in e["declarations"]:
            if d["name"] == name:
                exact.append((e, d))
    if exact:
        print(f"Declaration `{name}` found in {len(exact)} module(s):\n")
        for e, d in exact:
            print(f"• {d['name']}  —  {e['module_path']}  [{', '.join(e['namespace'])}]")
            if d["role"]:
                print(f"    {' '.join(d['role'].split())[:200]}")
            print(f"    page: {e['page']}")
        return True
    # fall back to substring
    subs = []
    for e in entries:
        for d in e["declarations"]:
            if name.lower() in d["name"].lower():
                subs.append((e, d))
    if subs:
        print(f"No exact match for `{name}`. {len(subs)} partial match(es):\n")
        for e, d in subs[:40]:
            print(f"• {d['name']}  —  {e['module_path']}")
        return True
    print(f"No declaration matching `{name}`.")
    return False


def lookup_module(entries, module_path):
    mp = module_path.replace("\\", "/")
    for e in entries:
        if e["module_path"] == mp:
            print_entry(e)
            return True
    # tolerant: match by basename
    base = os.path.basename(mp)
    for e in entries:
        if os.path.basename(e["module_path"]) == base:
            print(f"(matched by file name; exact path differs)\n")
            print_entry(e)
            return True
    print(f"No module entry for module_path '{module_path}'.")
    return False


def lookup_import(entries, import_path):
    for e in entries:
        if e["import_path"] == import_path:
            print_entry(e)
            return True
    print(f"No module entry for import_path '{import_path}'.")
    return False


def lookup_label(entries, label):
    """Find the Lean declaration(s) formalizing a given source label."""
    rows = alignment_rows(entries)
    exact = [r for r in rows if r["label"].lower() == label.lower()]
    hits = exact or [r for r in rows if label.lower() in r["label"].lower()]
    if not hits:
        print(f"No alignment row matching label {label!r}."
              + ("" if rows else " (no alignment records in this repo yet)"))
        return False
    if not exact:
        print(f"No exact match for {label!r}. {len(hits)} partial match(es):\n")
    for r in hits:
        print(f"• {r['label']}  [{r['source']}]  →  "
              f"{r['declaration'] or '(not formalized)'}  [{r['status']}]")
        if r["module_path"]:
            print(f"    file: {r['module_path']}")
        if r["statement"]:
            print(f"    statement: {r['statement'][:200]}")
        if r["divergence"]:
            print(f"    DIVERGENCE: {r['divergence'][:400]}")
        print(f"    page: {r['page']}")
        print()
    return True


def cmd_divergences(entries, source=None):
    """Every recorded place a Lean statement is narrower than its source."""
    rows = [r for r in alignment_rows(entries) if r["divergence"]]
    if source:
        rows = [r for r in rows if r["source"] == source]
    if not rows:
        print("No divergences recorded"
              + (f" for source {source!r}." if source else "."))
        return 0
    print(f"{len(rows)} recorded divergence(s):\n")
    for r in rows:
        print(f"• [{r['source']}] {r['label']}  ({r['status']})")
        print(f"    {r['declaration'] or '(not formalized)'} — {r['module_path']}")
        print(f"    {' '.join(r['divergence'].split())}")
        print()
    return 0


# --- coverage: page declarations vs. the actual Lean source ------------------
#
# Why this exists. `check` validates the pages against the *schema*; it never opens a
# .lean file. So a page that lists six of a module's thirteen declarations passes
# cleanly, and the index -- the "search before you invent" backbone -- silently
# under-reports the library. That is not hypothetical: this repo was at 661 indexed
# against 920 real (29% missing) when this command was written.
#
# Two Unicode traps, both of which manufacture false results if you get them wrong:
#   * Lean identifiers contain subscripts and primes (`torusFourierSeriesₗᵢ`), so a
#     [A-Za-z_]\w* pattern truncates the name and reports a real entry as missing.
#   * Names can be dotted (`theorem IsSolutionOn.mono`), so stopping at '.' reports
#     the page's correct entry as a ghost.

_LEAN_IDENT = r"(?:[^\W\d]|_)[\w'!?.]*"
_LEAN_DECL_RE = re.compile(
    r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*'
    # `alias` added at Stage-8 slice 3/4 for `Book/MainResults.lean`, which declares
    # nothing but aliases. Without it that module reads as a zero-declaration shell and
    # `coverage` silently stops checking a page against its source -- the opposite of
    # what a public-surface module needs. `alias n := t` puts the new name first, so the
    # existing capture group is already right.
    r'(?:theorem|lemma|def|abbrev|structure|instance|class|inductive|alias)\s+'
    r'(' + _LEAN_IDENT + ')',
    re.UNICODE,
)


def _strip_lean_block_comments(text):
    """Drop /- ... -/ regions (nesting-aware), preserving line structure.

    Necessary because this corpus keeps fenced ``` code blocks showing planned
    signatures *inside* docstrings; counting those as declarations is how the
    phantom "duplicate scalar_echo_bound" was born.
    """
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif text.startswith("-/", i):
            depth = max(0, depth - 1)
            i += 2
            out.append("\n")
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def lean_declarations(module_path):
    """Top-level declaration names in a .lean file, in source order."""
    abs_path = os.path.join(REPO_ROOT, module_path)
    with open(abs_path, encoding="utf-8") as fh:
        src = _strip_lean_block_comments(fh.read())
    names = []
    for line in src.split("\n"):
        m = _LEAN_DECL_RE.match(line)
        if m:
            names.append(m.group(1))
    return names


def cmd_coverage(entries, verbose=False):
    total_real = total_doc = total_missing = total_ghost = 0
    bad = []
    for e in entries:
        mp = e.get("module_path")
        if not mp:
            continue
        try:
            real = lean_declarations(mp)
        except OSError:
            bad.append((e["page"], mp, ["<cannot read module_path>"], []))
            continue
        page_names = [d["name"] for d in e["declarations"]]
        doc = set(page_names)
        real_set = set(real)
        missing = [n for n in real if n not in doc]
        ghost = [n for n in page_names if n not in real_set]
        total_real += len(real)
        total_doc += len(doc)
        total_missing += len(missing)
        total_ghost += len(ghost)
        if missing or ghost:
            bad.append((e["page"], mp, missing, ghost))

    for page, mp, missing, ghost in bad:
        print(f"{page}  ({mp})", file=sys.stderr)
        if missing:
            print(f"    missing from page ({len(missing)}): "
                  f"{', '.join(missing if verbose else missing[:8])}"
                  f"{'' if verbose or len(missing) <= 8 else ', ...'}", file=sys.stderr)
        if ghost:
            print(f"    on page but not in source ({len(ghost)}): "
                  f"{', '.join(ghost)}", file=sys.stderr)

    if bad:
        print(f"\nCOVERAGE FAILED: {total_missing} declaration(s) missing from "
              f"{len(bad)} page(s), {total_ghost} entry naming nothing in source. "
              f"({total_doc} indexed / {total_real} real)", file=sys.stderr)
        print("Bullets must lead with a bare backticked identifier -- "
              "`- `foo` -- role` -- or the parser drops them.", file=sys.stderr)
        return 1

    print(f"COVERAGE OK: {len(entries)} module page(s), "
          f"{total_real} declaration(s), every page matches its .lean source.")
    return 0


def cmd_tags(entries):
    tag_map = {}
    for e in entries:
        for t in e["tags"]:
            tag_map.setdefault(t, []).append(e["module_path"])
    if not tag_map:
        print("No tags found.")
        return
    print(f"{len(tag_map)} tag(s):\n")
    for t in sorted(tag_map, key=lambda x: (-len(tag_map[x]), x)):
        members = tag_map[t]
        print(f"  {t:28s} {len(members):3d}  {', '.join(sorted(members))}")


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    cmd = argv[1]

    if cmd == "rebuild":
        entries, parse_errors = load_entries()
        problems = validate(entries, parse_errors)
        index = write_generated(entries)
        summary = index["alignment_summary"]
        print(f"Rebuilt index: {index['module_count']} module page(s), "
              f"{sum(len(e['declarations']) for e in entries)} declaration(s), "
              f"{summary['row_count']} alignment row(s), "
              f"{summary['divergence_count']} divergence(s).")
        print(f"Wrote: {os.path.relpath(GENERATED_DIR, REPO_ROOT)}/"
              "{index.json, by_module.md, by_namespace.md, by_declaration.md, by_tag.md, "
              "CORRESPONDENCE.md, fidelity.yaml}")
        if problems:
            print(f"\nWARNING: {len(problems)} validation problem(s) "
                  f"(run 'check' for details):", file=sys.stderr)
            for p in problems:
                print(f"  - {p}", file=sys.stderr)
            return 1
        return 0

    if cmd == "check":
        entries, parse_errors = load_entries()
        problems = validate(entries, parse_errors)
        if problems:
            print(f"CHECK FAILED: {len(problems)} problem(s):", file=sys.stderr)
            for p in problems:
                print(f"  - {p}", file=sys.stderr)
            return 1
        rows = alignment_rows(entries)
        print(f"CHECK OK: {len(entries)} module page(s), "
              f"{sum(len(e['declarations']) for e in entries)} declaration(s), "
              f"{len(rows)} alignment row(s) "
              f"({sum(1 for r in rows if r['divergence'])} divergence(s)), "
              "no problems.")
        return 0

    # Read-only query commands.
    entries, parse_errors = load_entries()
    for e in parse_errors:
        print(f"warning: {e}", file=sys.stderr)

    if cmd == "search":
        if len(argv) < 3:
            print("usage: formalization_index.py search \"<query>\"", file=sys.stderr)
            return 2
        query = " ".join(argv[2:])
        print_search_results(search(entries, query), query)
        return 0

    if cmd == "lookup-declaration":
        if len(argv) < 3:
            print("usage: ... lookup-declaration <name>", file=sys.stderr)
            return 2
        return 0 if lookup_declaration(entries, argv[2]) else 1

    if cmd == "lookup-module":
        if len(argv) < 3:
            print("usage: ... lookup-module <module_path>", file=sys.stderr)
            return 2
        return 0 if lookup_module(entries, argv[2]) else 1

    if cmd == "lookup-import":
        if len(argv) < 3:
            print("usage: ... lookup-import <import_path>", file=sys.stderr)
            return 2
        return 0 if lookup_import(entries, argv[2]) else 1

    if cmd == "lookup-label":
        if len(argv) < 3:
            print("usage: ... lookup-label \"<source label>\"", file=sys.stderr)
            return 2
        return 0 if lookup_label(entries, " ".join(argv[2:])) else 1

    if cmd == "coverage":
        return cmd_coverage(entries, verbose="-v" in argv[2:])

    if cmd == "divergences":
        return cmd_divergences(entries, argv[2] if len(argv) > 2 else None)

    if cmd == "tags":
        cmd_tags(entries)
        return 0

    print(f"unknown command: {cmd}\n", file=sys.stderr)
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
