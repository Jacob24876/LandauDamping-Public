---
module_path: LandauDamping/Book/MainResults.lean
import_path: LandauDamping.Book.MainResults
namespace: LandauDamping.Book
dependency_layer: HarmonicAnalysis
status: production
tags:
  - public-surface
  - disclosure
  - main-results
  - alias-layer
  - landau-damping
---

# Main results — the public surface

The twenty-five audited headline results in one place, as `alias` declarations, each
carrying its **conditionality in its own docstring**. No new mathematics: every proof
lives where the statement was proved, and this module re-proves nothing.

## Why this module carries **no `alignment:` block**

Deliberate, and it is the one design decision here worth defending. Every alias below
points at a declaration that already carries an `alignment:` row on its own module page.
A second row for the same source label against the alias would **double-count** in
`generated/CORRESPONDENCE.md` and `generated/fidelity.yaml` — inflating the fidelity
record by 25 rows while adding no fidelity information, which is precisely the artefact
this stage exists to make trustworthy.

So: provenance stays where the proof is. The rule generalizes — *an alias layer never
carries rows* — and it is the same rule the re-export shells follow.

## What it is for

Two things the per-row record could not do.

1. **A reader should not be able to cite a headline without meeting its conditionality.**
   Ten of the twelve Stage-7 results take an `ImportedRegularizedEstimates` bundle that
   this project never instantiates. That is faithfully recorded on the `RegularizedVP`
   pages, and it was not recorded anywhere a reader would look first. Now the caveat sits
   in the same docstring as the name.
2. **The aggregate claim.** The module docstring states plainly that there is no damping
   theorem here: `P07`–`P15` have no Lean (`DEC-9`), every Stage-7 headline is
   bundle-conditional, and 60 of 194 rows are `partial` with 9 `not-formalized`. The
   `alignment:` rows recorded all of that per-row and **nothing aggregated it upward**,
   so the one public sentence a reader saw — the README's — was the one that was wrong.

## Main theorems

All twenty-five are aliases, grouped by stage exactly as `Meta/AxiomsAudit.lean` groups
them. **The conditionality tag on each is the point of the module** — U = unconditional,
E = conditional on the never-instantiated `ImportedRegularizedEstimates` bundle,
G = gate-conditional.

Stage 2, the echo Schur bounds:

- `main_echo_schur_bounds` — **U**. Row and column sums of the echo kernel bounded by one
  constant, uniformly in time and frequency.
- `main_echo_schur_bounds_resonant` — **U**. The same with the resonant column window.

Stage 3, the Volterra density-decay transfer:

- `main_volterraSolution_unique` — **U**, but note it *assumes* profile-finiteness of both
  solutions rather than deriving it, which is why it could not discharge the `hρ` rows the
  Debt register credited it with.
- `main_K_VP_arbitrary_Xnorm_bound` — **U**. The `X`-norm transfer for an *arbitrary*
  profile-finite solution at the model VP kernel; Paper B's `eq:main-density`.

Stage 5, the nine P00A field-trace deliverables:

- `main_parseval_mixed` — **U**. Mixed Parseval, constant `1`.
- `main_sobolev_sup_embedding` — **U**. `W^{q,2} ↪ C⁰_b` for `q > d/2`, pointwise.
- `main_densityTrace_wellDefined` — **U**. Fibre continuity; closed debt D-2.
(`main_regularized_fiber_Wq2_bound` — the fibre `W^{q,2}` bound — was **withdrawn in P11
slice 3** with the landed theorem it aliased. `main_densityTrace_bound`, the statement any
reader of this file consumes, is unchanged verbatim and is now proved by Cauchy-Schwarz.)
- `main_densityTrace_bound` — **U**. The density-trace bound, uniform on `[0,T]`.
- `main_field_WNinf_bound` — **U**. The physical-space field bound, Stage 5's deliverable.
- `main_pullbackField_WNinf_bound` — **U**. Its phase-space counterpart.
- `main_shiftedDiv_pullbackField_eq_zero` — **U**. The pullback field is divergence-free.
- `main_pullbackField_lipschitz_diff` — **U**. Lipschitz in the data, same constant.

Stage 7, the regularized-VP continuation layer:

- `main_norm_sq_eq_sum_norm_Aalpha_sq` — **U**. The carrier norm splits over the graph
  operators. One of only two Stage-7 results that assume nothing.
- `main_inner_eq_sum_inner_Aalpha` — **U**. Its polarized form.
- `main_regularizedNL_locallyLipschitz` — **E**. Local Lipschitz continuity (`L5`).
- `main_regularizedVP_localSolution` — **E**. Local existence and uniqueness (`L6`).
- `main_regularizedVP_uniformLocalExistence` — **E**. Existence time depends only on the
  norm of the datum, which is what makes continuation run.
- `main_l2_skew_cancellation` — **G**. Exact vanishing of the quadratic pairing (`L8`),
  over four structural gates (`ShiftedDivIBP`, `VDecayFlux`, `ZPeriodicLift`,
  `LiftL2Transport`) rather than obligations, being packet-grade D.
- `main_regularizedVP_L2_gronwall_of_solution` — **E**. The `L²` Grönwall estimate (`L9`).
- `main_regularizedVP_Xast_diffineq_linear_of_solution` — **E**. The linear differential
  inequality for the `X_*` norm (`L10`).
- `main_regularizedVP_continuationCriterion` — **E**. The continuation criterion (`L11`).
- `main_regularizedVP_globalOfAprioriBound` — **E**, *and* conditional on the a-priori
  ceiling `hL2ceil` (`DEC-8`).
- `main_mr2_maximalSolution` — **E**. The maximal solution (`MR2`).
- `main_global_bound` — `thm:P14-main`, the global bootstrap closure per horizon.
- `main_global_bound_uniform` — the same with the reaction constant hoisted outside the bundle.
- `main_global_bound_family` — `eq:P15-uniform`, the closure along a family of `ε`.
- `main_global_bound_horizonSup` — the infinite-horizon form.
- `main_global_bound_verbatim` — `cor:P14-verbatim`, the single-constant form.
- `main_global_bound_of_classes` — **P23 Layer J item J4**: `thm:P14-main` with the `GlobalData`
  hypothesis **discharged**, at a velocity-moment family and a density the theorem exhibits and
  pins to the given datum and to `eq:reg-profile`. Unconditional **on the bundle**, not
  unconditional: it carries three of the four analytic licences of `DEC-P23-headline-licences` as
  explicit hypotheses (the fourth, the order-`0` reflection symmetry, is proved at the constructed
  solution since 2026-09-05), and
  it is a statement about the *regularized* equation.
- `main_xlowNorm_le_enerFun` — `rem:P15-Xlow-domination`, `‖h(t)‖_{X_low} ≤ 𝓔_t(h)`.
- `main_xmidNorm_interp` — `lem:P15-interp-lowhigh`, at the source's constant `1`.
- `main_phaseSupSobolevNorm_barePullbackField_le` — `lem:P15-field` Step 4, the ε-uniform
  `W^{N,∞}` bound.
- `main_bareFieldCoeff_mode_sum_le` — `lem:P15-field` Steps 1–3, the ε-uniform mode sum.
- `main_barePullbackField_WNinf_le` — `eq:P15-field-concl`, the two composed.
- `main_scattering` — `prop:P15-scattering`. **Conditional on the `Limit.ScatteringData` bundle.**
- `main_damping` — `thm:P15-damping`. **Conditional on the same bundle and on `hlip`.**
- `main_regularizedVP_gwp_headline` — **E**, *and* `hL2ceil` (`DEC-8`). The stage capstone,
  and the strongest statement this project makes about Vlasov–Poisson — an implication.

## Compatibility notes

- Imports the four re-export shells `LandauDamping.{Echo, Volterra.Uniqueness,
  Base.FieldTrace, RegularizedVP}` — the same four `Meta/AxiomsAudit.lean` imports, and
  for the same secondary reason: resolving the names through the shells also checks that
  the shells really do re-export them.
- **Every alias is prefixed `main_`, and that is not cosmetic.** `formalization_index.py`
  requires a declaration name to identify one module, and its duplicate allowlist is keyed
  by *name alone* — so reusing the twenty-five target names would have meant creating the
  allowlist file (it did not exist; there were zero sanctioned duplicates) and putting
  twenty-five names in it, after which a future *accidental* duplicate of any of them would
  be permanently invisible. Renaming costs nothing and leaves the uniqueness check with no
  exceptions at all.
- **`alias` needed a one-keyword extension to `formalization_index.py`'s declaration
  regex.** Before it, a module declaring nothing but aliases parsed as a zero-declaration
  shell, and `coverage` had nothing to compare this page against — a public-surface module
  silently exempt from the check that keeps every other page honest. Extended in the
  *existing* parser rather than by adding a second one, per `AGENTS.md`, and covered by
  four assertions in `test_formalization_index.py` (including that a commented-out or
  indented `alias` is not a declaration).
- All twenty-five names are added to `Meta/AxiomsAudit.lean` **in the same commit**, so
  `check_axioms.py` re-checks the axiom claim for the alias names and not merely for their
  targets. The audit therefore doubled to fifty lines; each is cheap, since the file only
  elaborates cached imports.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **The docstrings' aggregate figures are hand-maintained and will drift.** They are
  correct as of Stage-8 slice 4 (67 pages, 194 rows, 125 `proved` / 60 `partial` /
  9 `not-formalized`, 33 register entries) and nothing checks them — the same failure
  mode the register's own header counts had, which slice 3 found and gated. The structural
  fix is Q2's fallback **(C)**: generate the disclosure from the index. It was not taken
  now because an honest summary of a conditional theorem is a judgement, not a field.
  Registered as `HYG-mainresults-figures`, with the trigger being the first time a figure
  here is found stale.
