# Formalization map

A queryable index of this repo's Lean development, so humans and agents can find what already
exists **without loading the whole map into context** — and, via the `alignment:` block, the
authoritative record of which paper statement each Lean declaration formalizes. Shares its
schema and script with `AnalysisBase` (`scripts/formalization_index.py`, stdlib-only, no Lean
required); keep the two copies in sync.

## Layout

```
Docs/FORMALIZATION_MAP.md          compact root router (stable entrypoint)
Docs/formalization_map/
  README.md                        this file
  areas/00_root_index.md           dependency-layer overview + links
  modules/<slug>.md                ONE focused page per Lean module (all detail)
  generated/                       GENERATED, disposable — never hand-edit
  sources.txt                      registry of source (paper) slugs → titles (optional)
  duplicate_declarations.txt       allowlist of intentionally-duplicated decl names (optional)
```

## Canonical vs generated

- **Canonical (edit these):** `Docs/FORMALIZATION_MAP.md`, this README, `areas/*.md`, `modules/*.md`.
- **Generated (never hand-edit):** everything under `generated/`. Rebuild with
  `python scripts/formalization_index.py rebuild`.

## Module-page schema

Each `modules/<slug>.md` starts with a line-oriented front-matter block (a fixed non-YAML subset
parsed by the index script):

```
---
module_path: LandauDamping/<Path>/<File>.lean
import_path: LandauDamping.<Path>.<File>
namespace: <root namespace>
dependency_layer: <one of the allowed layers>
status: production | partial | scaffold | deferred | unknown
source: <source slug>              # only if this module formalizes a paper; see below
alignment:                          # only if `source` is set; see below
  - label: <source label>
    declaration: <Lean decl>
    status: proved | partial | not-formalized | comparator-checked
    chapter: <optional grouping>
    source: <slug>                  # OPTIONAL: overrides the page `source` for this row
    divergence: <one sentence; REQUIRED when status is `partial`>
tags:
  - <tag>
---
```

followed by `## Main definitions`, `## Main theorems` (bullets leading with a backticked decl
name — `` - `foo` — role ``), and free-text `## Mathematical role`, `## Downstream users`,
`## Compatibility notes`, `## Deferred tasks`.

**Every identifier of a grouped bullet must sit on the bullet's first physical line.** The parser
reads identifiers from the line the `-` is on, so

```
- `a`, `b`,
  `c` — role
```

silently drops `c`, and `coverage` then reports it "missing from page".

**A module that declares nothing must not have a page.** `check` fails such a page with *"no
declarations parsed (malformed Main sections?)"* — it is written on the assumption that a page
describes declarations. That is the case for a re-export shell (see
[`CONTRIBUTING.md`](../../CONTRIBUTING.md#re-export-shells)); the layer-level record goes in the
shell's Lean docstring instead. `coverage` accepts a pageless module, so **`check` is the binding
gate here and the two disagree** — run both.

**Allowed dependency layers** (see `ALLOWED_LAYERS` in `scripts/formalization_index.py`):
`Meta, Ambient, Geometry, Measure, FunctionalAnalysis, Continuation, HarmonicAnalysis,
FunctionSpaces, DifferentialOperators, Transport, Probability, Elliptic, Parabolic, Hyperbolic,
Dispersive, Fluid, Kinetic, Stochastic, Stability, Asymptotics`.

## Fidelity tracking: the `alignment:` block

`alignment:` is how this repo records **which paper statement each Lean declaration formalizes,
and where the Lean statement is narrower than the paper**. It exists because that information is
nearly free to write while you are formalizing a statement and expensive-to-impossible to
reconstruct months later — which is exactly how formalization projects end up unable to say
honestly what they did and did not prove.

Rules the index enforces (`check` fails otherwise, and `check` runs in CI):

- a page with `alignment:` rows must set `source:`;
- if `sources.txt` is non-empty, `source:` must be a slug registered there;
- every row needs a `label` and a `status`;
- **`status: partial` requires a `divergence:` sentence** — a proved-but-narrower statement must
  say how it is narrower, at the moment it is written;
- `declaration:` is required for every status except `not-formalized` (that status is how you
  track a source result that has no Lean declaration *yet*);
- `declaration:` must be a name some module page actually declares (catches typos and drift).

`divergence:` may wrap across indented continuation lines; they are folded into one sentence.
A row may carry a `divergence:` at any status — a statement can be fully proved and still be
narrower than the paper's.

### Multi-source modules: the per-row `source:` override

A row may carry its own `source:`, which overrides the page's **for that row only**. This exists
because a module split by *proof milestone* routinely holds declarations from more than one paper,
while the page has a single `source:` — without the override, the off-source declarations fall out
of the fidelity record entirely, which is exactly the blindness `alignment:` is meant to prevent.

- the page `source:` stays the module's **primary** paper and applies to every row without an override;
- if **every** row carries its own `source:`, the page key may be omitted; a *partial* cover is an
  error, since that is the silent-gap case;
- duplicate detection is per `(effective source, label, declaration)`, so the same label under two
  different papers is not a duplicate — but a repeat within one source still fails;
- `CORRESPONDENCE.md` groups each row under the paper it actually cites.

Every override slug must be registered in `sources.txt`, same as a page slug.

### What it generates

`rebuild` renders every row into two artifacts that are **never hand-maintained**:

- `generated/CORRESPONDENCE.md` — one table per source (subdivided by `chapter`):
  `Source label | Statement | Lean declaration | File | Status`, each chapter followed by its
  **Divergences** list. The `Statement` column is pulled from the declaration's own `## Main …`
  bullet, so the table cannot drift from the module page.
- `generated/fidelity.yaml` — the `sources`, `alignment.statements[]` and `fidelity.divergences[]`
  blocks of the mathlib-initiative `formalization.yaml` schema, ready to include in the repo's
  `formalization.yaml`.

### Querying it

```bash
python scripts/formalization_index.py lookup-label "Lemma 4.2"   # which Lean decl formalizes it
python scripts/formalization_index.py divergences [<source>]     # every recorded divergence
python scripts/formalization_index.py search "Lemma 4.2"         # labels are searchable too
```

### `sources.txt`

One `slug: Human Title (arXiv:…)` per line, `#` comments allowed. Missing or comment-only file =>
slugs are unconstrained and used verbatim as CORRESPONDENCE headings. Registering a source both
gives it a real title in the generated artifacts and turns a mistyped slug into a `check` failure.

## Validate after editing

```bash
python scripts/formalization_index.py rebuild
python scripts/formalization_index.py check   # nonzero exit on malformed/duplicate/missing entries
```
