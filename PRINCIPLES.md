# Principles for Lean Analysis Formalization

*Distilled from Scott Armstrong's two Lean 4 analysis repositories:*
- **DeGiorgi** — De Giorgi–Nash–Moser elliptic regularity (~56k lines, 92 files; Armstrong & Kempe; arXiv:2604.05984)
- **CoarseGraining** — quantitative stochastic homogenization (~449k lines, 1206 files; Armstrong & Kuusi)

Both are sorry-free and reduce to Mathlib's three standard axioms only. Both were
written by LLM agents (GPT-5.5, Claude Opus 4.6–4.8) under close author supervision.

## Verdict: which to learn from

**Learn *execution and architecture* from `CoarseGraining`; learn *narrative methodology* from the `DeGiorgi` paper.**

CoarseGraining is the later, larger, and far more deliberately engineered artifact. It
was clearly built with the lessons of DeGiorgi already internalized. The single most
important difference is file granularity:

| | DeGiorgi | CoarseGraining |
|---|---|---|
| Files | 92 | 1206 |
| Median file | 462 lines | 322 lines |
| Largest file | 2067 lines (some concept files >50k *chars*) | ~1323 lines (hard-capped) |
| Public surface | flat `DeGiorgiTheory.lean` re-export | `Book/` chapter-by-chapter surface mirroring the manuscript |
| Statement audit | none | `Audit/` comparator + `Meta/AxiomsAudit.lean` |
| Disclosure | README prose | `formalization.yaml` + `CORRESPONDENCE.md` |

DeGiorgi's monolithic files (Poincare, WeakHarnack, Harnack each near or over 2000
lines, some earlier concept files enormous) are the one thing *not* to copy.

---

## A. Statement discipline (this is what makes it *reliable*)

1. **Normalize away scaling before you formalize.** Every headline theorem is stated on
   a fixed reference domain — the unit ball `ball 0 1`, the origin triadic cube `□ₘ` —
   and public exponents are pinned to concrete rationals (`s = 3/4`, `t = 1/8`). Scaling
   invariance is handled *once* in dedicated `Scaling`/`BallScaling` modules, not
   re-threaded through every estimate. Fewer free parameters = fewer places to be wrong.

2. **Choose constants *before* the object they should be uniform in, and make the
   quantifier order explicit in the type.** The homogenization theorem reads
   `∃ C α Cscale, 0<C ∧ … ∧ ∀ S : Setup d, …`. The constants are existentially bound
   *outside* the `∀ law` — the type itself certifies "constants depend only on
   dimension." This is the formal analogue of "C depends only on d," and it is checked
   by the kernel rather than asserted in prose.

3. **Audit the statement against a library-only re-statement.** CoarseGraining's
   `Audit/Challenge.lean` restates the main theorem importing *only Mathlib* — it
   rebuilds `H1Function`, weak solutions, Besov norms, the comparison defect from
   scratch — with a single intentional `sorry`. `Audit/Solution.lean` discharges that
   exact statement from the full library, and `leanprover/comparator` verifies the two
   elaborated types are *identical* and axiom-clean. This defends against the #1
   failure mode of formalization: proving a subtly-wrong, weaker, or vacuous statement.

4. **`#print axioms` your headline results in a checked-in file.** `Meta/AxiomsAudit.lean`
   prints the axiom dependencies of every public theorem, run in CI, so a stray `sorry`
   or custom axiom can never leak into a "finished" result unnoticed.

5. **Publish the gap between paper and proof, honestly and machine-readably.**
   `formalization.yaml` (the mathlib-initiative standard) records scope, `sorry_count: 0`,
   the exact axiom list, cost (~$1000), reviewers, and — critically — a `fidelity.divergences`
   field listing *every* place the Lean statement is weaker than the manuscript
   (`W^{2,q}` only for `q=2`; Besov pairing only for `p=2`; bounded-convex instead of
   Lipschitz domains; isotropic law). `CORRESPONDENCE.md` maps all ~100 numbered results
   to their Lean names with `proved`/`partial`/`not-formalized` status, each `partial`
   tied to a manuscript footnote. The paper and the formalization are co-designed.

## B. Architecture & modularity (this is what makes it *efficient*)

6. **One idea per file; cap files at ~300–500 lines, hard-cap well under 1500.**
   CoarseGraining's median file is 322 lines. Deep semantic directory trees
   (`Besov/Duality/ProjectedPairing/{Averages,Integrability,MainBounds,Projections}.lean`)
   split a single hard lemma across several files. Payoff: incremental builds only
   recompile the touched leaf; CI parallelizes across 4120 jobs (~26 min total); and
   — decisively for AI-assisted work — **each file fits in a model's context window**,
   so an agent can load, reason about, and edit a unit in one shot.

7. **Separate the public statement layer from the proof infrastructure.** The `Book/`
   directory mirrors the manuscript chapter by chapter and exposes clean statements as
   thin `abbrev` wrappers over internal definitions, each with a docstring naming exactly
   where the real definition lives (path relative to repo root, clickable in an editor).
   `Book/MainResults.lean` is a small, human-auditable file; the 449k lines of machinery
   sit behind it. A reader/reviewer only has to trust the surface.

8. **Bundle a cluster of related hypotheses/conclusions into a structure ("`…Theory`"
   records).** The correspondence map shows manuscript lemmas packaged as single Lean
   records (`responseFirstVariationTheory`, `blockCoarseMatrixTheory`) whose fields are
   the displayed claims. Passing one `S : Setup d` beats threading 8 hypotheses through
   every lemma, and the structure's field docstrings document the math.

## C. Proof-writing idioms (the *house style*)

9. **Forward, named, linear proofs.** Every intermediate fact is `have hName : <prop> := by …`
   with a *descriptive* name, then combined at the end. Almost no long backward
   `apply` chains. The proof reads like a structured pencil argument; each `have` is a
   checkpoint that localizes any break.

10. **`let`-abbreviate every recurring quantity at the top of a proof**, then reason about
    the short names (`let K := max 1 (3^s)`, `let A j := …`, `let B j := …`). Keeps
    `calc` blocks legible and makes `simp`/`ring` normal forms stable.

11. **`calc` for every inequality chain.** Multi-step estimates are written as explicit
    `calc a ≤ b := … _ ≤ c := …` ladders — the mathematical content of an analysis proof
    *is* the chain of estimates, so make it the literal structure of the code.

12. **`by_cases` to split regimes** exactly as the paper does (large vs. small distance,
    `p₀ < q` vs. not, `2 ≤ d` vs. degenerate). Each branch is then a clean sub-argument.

13. **`simpa [lemmas] using (namedLemma (arg := …) …)` is the workhorse bridge.** The
    real content lives in a separately-stated, descriptively-named lemma; `simpa … using`
    massages it into the exact goal shape. This keeps content and bookkeeping separate.

14. **Pass arguments by explicit name — `(d := d)`, `(u := u)`, `(Q := Q)`.** Pervasive.
    Makes proofs robust to elaboration/unification order and self-documenting, and lets
    agents regenerate call sites reliably.

15. **Delegate all "obvious" leaf steps to automation** — `positivity`, `norm_num`,
    `linarith`/`nlinarith`, `gcongr`, `ring`. Humans/agents never hand-prove arithmetic
    or sign conditions; they set up the right `have`s and let the tactic close it.

16. **Name theorems by their statement.** e.g.
    `abs_cubeBesovPairing_projection_le_max_mul_cubeBesovPartialNorm_cubeBesovCircPartialNorm`
    — the name is a transcription of the inequality. Verbose, but searchable and
    unambiguous; you never wonder what `lemma_3b` says.

## D. Constants & estimates (analysis-specific)

17. **Every constant is a first-class named definition with its own lemmas.**
    `C_harnack d`, `moserChi d`, `weak_harnack_decay_exp d` are `def`s, each accompanied by
    positivity/monotonicity facts (`moserChi_pos`, `weak_harnack_decay_exp_nonneg`,
    `C_chainMain_le_C_chain`). Never bury a magic literal inline — you will need its
    positivity three lemmas later, and a named constant gives you one place to prove it.

18. **Prove positivity/nonnegativity/`≥1` as standalone reusable lemmas**, not inline. The
    infrastructure files are full of `have hX_nonneg`/`hX_ge_one` built from library-level
    `_nonneg`/`_pos` lemmas about each definition. Side conditions are a first-class
    concern, not an afterthought.

19. **Track measure non-triviality explicitly.** Restricted-measure facts
    (`volume.restrict (ball …) ≠ 0`, `IsFiniteMeasure`, `ae_restrict_mem`) are established
    as named `have`s up front — the recurring friction points of measure-theoretic
    analysis are handled deliberately, not hoped away.

## E. AI-assisted workflow (how it was actually *built*)

20. **Human-written blueprint, machine-written code.** The authors supplied detailed
    proof blueprints and supervised/unblocked the agents; the agents produced Lean. The
    architecture principles above (small files, named haves, calc chains, statement audits)
    are precisely what make an LLM agent reliable and verifiable at 100k+ line scale.

21. **Use read-only audit subagents.** CoarseGraining used separate agents to check
    theorem dependency order, definition faithfulness, and challenge/solution alignment —
    generation and verification are different jobs, given to different agents.

22. **A machine-generated natural-language companion aids review.** DeGiorgi ships
    `DeGiorgi_Lean_to_Tex.tex`, a prose rendering of the Lean development, so a
    mathematician can read the argument without reading Lean.

## F. Build & tooling hygiene

23. `lake exe cache get` for prebuilt Mathlib oleans; **never `lake clean`** (wipes the
    cache, forces a multi-hour rebuild). Force a project-only rebuild by deleting the
    project's oleans under `.lake/build`.

24. Lake invalidates by **content hash, not mtime** — `touch` does nothing; delete the
    `.olean`/`.ilean`/`.c`/`.o` to force one file.

25. Profile slow files with `lake env lean --profile <file> 2>&1 | tail -25`.

26. **Pin everything**: `lean-toolchain` + committed `lake-manifest.json` fix exact Lean
    and Mathlib revisions, so the build is reproducible and CI rebuilds the whole tree on
    every push with a pass/fail badge.

---

### The one-paragraph version

Fix the domain and exponents so there are few free parameters; state the theorem so its
type encodes the uniformity of constants; and *prove you proved the right thing* with a
Mathlib-only comparator challenge and a checked-in `#print axioms`. Keep files tiny and
one-idea-each so builds are incremental and each unit fits an agent's context. Write
proofs forward as named `have`s and `calc` ladders, make every constant and every
positivity fact a named reusable lemma, and let `positivity`/`linarith`/`gcongr` close
the leaves. Separate a small human-auditable public surface (`Book/`) from the bulk
machinery, and disclose the paper↔Lean gap honestly and machine-readably.
