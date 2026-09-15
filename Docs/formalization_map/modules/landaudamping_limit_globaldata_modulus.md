---
module_path: LandauDamping/Limit/GlobalData/Modulus.lean
import_path: LandauDamping.Limit.GlobalData.Modulus
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p14-global-bootstrap-closure
tags:
  - landau-damping
  - p22
  - global-data
  - continuity
  - gevrey
  - energy
  - dominated-convergence
---

# `LandauDamping/Limit/GlobalData/Modulus.lean`

P22 **Layer C**, item C1 and the envelope workhorse it rests on. Item C2
(`enerModulus_of_solution`, `GlobalDataEner.hmod` at the constructed solution) lives one module
downstream, in `LandauDamping/Limit/GlobalData/ModulusSolution.lean`.

⚠ **The workhorse here is true but is no longer the datum path's.** It spends the exponent gap
`LDParameters.hs : P.s < P.sstar` and is FALSE at equal exponents; since
`MATH-MAIN-same-exponent` closed, its surviving consumers are the exempt equilibrium path
(`Limit/GlobalData/Background.lean`) and the `S_eps`-regularized slots of
`Limit/GlobalData/QuadForcing.lean`. Everything on the public datum path runs on
`Limit/GlobalData/ModulusSameExponent{,Class}.lean` instead.

## Main theorems

- `tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top` — the stretched-exponential majorant
  `C·e^{−gap·⟨k,η⟩^s}` has finite lattice-sum-times-fibre-integral mass, at a free constant and a
  free rate.
- `exists_sobolevGevreyWeight_gevBound_exp_le` — the pointwise workhorse: the Sobolev–Gevrey weight
  at an **arbitrary** radius `μ ≥ 0` is beaten by a Gevrey envelope at **any** radius `λ' > 0`,
  with a stretched-exponential margin and a constant uniform in the field, the mode and the fibre
  point.
- `exists_sq_sobolevGevreyWeight_gevBound_exp_le` — the squared form, which is the shape both
  consumers read.
- `weightedCoeffSq_ne_top_of_gevBound` — item C1: the weighted coefficient square at Sobolev order
  `P.sigma + 1` and weight radius `μ` is finite.
- item C2's `enerModulus_of_solution` **moved** to
  `LandauDamping/Limit/GlobalData/ModulusSolution.lean` (page
  `landaudamping_limit_globaldata_modulussolution.md`), together with its `lem:P14-pointwise-cont`
  alignment row: since `MATH-MAIN-same-exponent` it runs on the *same-exponent* estimate
  `Limit.exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class`, which sits downstream
  of this module.

## Mathematical role

`GlobalDataEner`'s continuity field is `LandauDamping.EnerModulus`, the weakest hypothesis
`lem:P14-pointwise-cont`'s corollaries can run from. `Gevrey/GlobalClosure/EnerModulus.lean` landed
two *sufficient conditions* for it and no proof of it, and `DEC-P19-ener-modulus` records what was
owed: a proof **from a solution**, not from a function space. This module is that proof, at the
first solution the repository constructs (`Limit/GlobalData/Solution.lean`).

**Item C1 is the enabler, and its content is that the weight radius is free.** The landed
`Limit.weightedCoeffSq_gevrey_of_gevBound_ne_top` is the same kind of statement but is pinned to the
pair `(gevUpgradeRadius P tau, lam P tau)` — an envelope radius strictly *above* the weight's. That
is on the wrong side of what `enerModulus_of_gevrey_continuity` needs: its `hfin1` is asked at the
**fixed** `P.lam1`, and `lam P tau < P.lam1` on the whole forward half-line, so no amount of
radius bookkeeping reaches it.

What replaces radius surplus is the **exponent gap**. `LDParameters.hs` is `P.s < P.sstar`, the
weight's Gevrey exponent is `P.s` and the envelope's is `P.sstar`, so
`e^{μ⟨k,η⟩^{P.s} − λ'⟨k,η⟩^{P.sstar}}` decays like a stretched exponential for *every* `μ`, however
large, and every `λ' > 0`. Quantitatively, at `ρ = P.s/P.sstar < 1` the base library's
`GevreyGaussianScalar.rpow_le_mul_add_const` gives
`⟨k,η⟩^{P.s} = (⟨k,η⟩^{P.sstar})^ρ ≤ δ⟨k,η⟩^{P.sstar} + C_ρ` at an arbitrarily small `δ`, and
`δ := λ'/(4(μ+1))` makes `μ·δ ≤ λ'/4` whatever `μ` is. Of the envelope's `λ'`: a quarter buys the
weight's Gevrey factor, a quarter absorbs the Sobolev factor `⟨k,η⟩^{σ+1}` through
`Analysis.rpow_mul_exp_neg_rpow_le`, and the remaining half is the conclusion's margin.

**Item C2 runs the source's own `II(t)` argument on its `I(t)`.** The source proves `I(t) → 0` from
`f_ε ∈ C¹([0,∞); X_*)`; the constructed solution has no `X_*` curve, so the route is dominated
convergence in `(k, η)` against `CylinderFourier.coeffMeasure d d`, with the pointwise limit from
`RegProfileSolution.heqn` — a `HasDerivAt` at `t₀ ≥ 0`, hence `ContinuousAt`, hence a two-sided
statement needing no one-sided care — and the majorant from C1's workhorse at the window-uniform
envelope.

## How the `tau`-graded Gevrey constant resolved

`DEC-P22-layerA-gevrey-constant-graded` asked which of two branches Layer C would take. **The
window-uniform branch was taken, and the graded constant caused no friction in the proof.**

Layer A's eighth conjunct is at the explicit
`Limit.gevFamilyConst d hε P (gevUpgradeRadius P tau) (glueIndex tau) C_W (barrierHi … 0) Gf0 Gin
tau (barrierHi …)` — a function of `tau` through five slots. C2's `hgev` is therefore

```
∀ T, ∃ λ' G, 0 < λ' ∧ ∀ t ∈ Set.Icc 0 T, ∀ α ∈ multiIndexLeDeg d ⌊P.m⌋,
  GevBound λ' P.sstar G (S.a t α)
```

— one radius and one constant per compact forward window, `∃` before `∀`, which is the project's
constants-uniform-by-type shape. It is strictly weaker than the blueprint's single uniform `G` (take
`λ'`, `G` independent of `T`), so C2 is strictly **stronger** than the printed version, and nothing
in the proof inspects the constant's shape — only that one exists per window. The two consumers each
need a window and nothing more:

- `hfin1` is asked at an arbitrary pair `t, u ≥ 0`; the window `[0, max t u]` covers both, and
  `Limit.GevBound.sub` turns the two envelopes into one at `G + G` for the increment;
- `hcont` is a dominated-convergence argument at a base point `t₀ ≥ 0`; the window `[0, t₀ + 1]` is
  a neighbourhood of `t₀` **within** `Set.Ici 0`, so one majorant serves there.

What the grading does is move an obligation rather than create difficulty: a caller instantiating C2
at Layer A's solution must exhibit, per horizon `T`, a positive lower bound for
`Limit.gevUpgradeRadius P tau` and a finite upper bound for `Limit.gevFamilyConst … tau …` on
`[0, T]`. Neither is proved here — see Deferred tasks.

**Discharged 2026-08-30 by P23 Layer G, and by neither of those two bounds.**
`Limit.gevWindow_of_solution` (`Limit/GlobalData/GevWindow.lean`) produces this `hgev` character for
character, off the *radius-free* graded envelope P23 item G1 put on
`Limit.exists_regProfileSolution_globalData13_unconditional` as its tenth conclusion. The radius
never has to be bounded below, because it stops moving: one radius
`Limit.gevUpgradeRadius P (max T 0)` serves the whole window, since the admissibility constraint
`0 ≤ λ' < P.lam1` does not mention the time. And the constant never has to be estimated in the
horizon, because the horizon slot is the *covering index* `Limit.glueIndex t = ⌈|t|⌉₊`, which on
`[0, T]` ranges over the finite `Finset.range (⌈T⌉₊ + 1)`; a `Finset.sup'` dominates it, with no
monotonicity of `Limit.barrierHi` in `σ` — which is landed nowhere. The only real estimate is in the
time slot, `Limit.gevFamilyConst_mono_time`. `DEC-P22-layerA-gevrey-constant-graded` is closed by
that landing.

## Page status: `partial`, and exactly why

The module has no `sorry` and both items are fully proved, so the `partial` is about
**conditionality, not completeness** — `scripts/check_page_status.py`'s criterion (`production` iff
the module assumes nothing) applied honestly.

- **C1 is unconditional in the criterion's sense.** Its `GevBound` hypothesis is REUSABILITY under
  the sharpened test: the repository proves it for concrete instances — trivially by
  `Limit.GevBound.zero`, and non-trivially by the eighth conjunct of
  `Limit.exists_regProfileSolution_globalData13_unconditional` at every `tau ≥ 0`.
- **C2's `hgev` was not discharged at the nondegenerate instance when this page was written, and
  that is what demoted it; it is discharged now.** `hgev` is satisfiable and satisfied
  non-vacuously — the all-zero solution of `Limit/AdmissibleWitness.lean` takes `λ' = 1`, `G = 0`
  through `Limit.GevBound.zero` — and since 2026-08-30 it is also supplied at the instance that
  matters, Layer A's constructed solution, by `Limit.gevWindow_of_solution`
  (`Limit/GlobalData/GevWindow.lean`, P23 item G2). The page's `status:` is left at `partial`
  because C2 still *takes* `hgev` as a binder and the module itself assumes it; what has changed is
  that the assumption is no longer unmet anywhere in the tree.

## Compatibility notes

- **Item C1 does not take three of the blueprint's printed hypotheses.** `0 ≤ G` is
  `Limit.GevBound.nonneg`; `P.s < P.sstar` is the field `LDParameters.hs`; and the a.e.
  measurability of `CylinderFourier.mixedCoeffUncurry c` is unused, because the proof is a pointwise
  comparison under `∑'`/`∫⁻` (through `weightedCoeffSq_eq_tsum_lintegral_ofReal`) rather than an
  integral comparison. Dropping them makes C1 strictly stronger and costs no caller anything.
- **Mathlib's filter-indexed dominated convergence wants a `Measurable` integrand.**
  `MeasureTheory.tendsto_lintegral_filter_of_dominated_convergence` asks for `Measurable (F n)`,
  while `RegProfileSolution.hmeas` supplies only `AEStronglyMeasurable`; the a.e.-measurable variant
  `tendsto_lintegral_of_dominated_convergence'` is `ℕ`-indexed. The reduction is
  `Filter.tendsto_iff_seq_tendsto` (the neighbourhood filter is countably generated) followed by
  clamping the test sequence into the window, `y n = if x n ∈ [0, t₀+1] then x n else t₀`, which is
  eventually equal to `x` and so changes no limit; that puts the domination hypothesis back in the
  `∀ n` shape the a.e. version needs.
- **The file imports `AnalysisBase.FunctionSpaces.GevreyGaussianScalar` directly.** Nothing in
  `LandauDamping` referenced `GevreyGaussianScalar` before, so the import is new rather than
  inherited; `rpow_le_mul_add_const` is the one declaration read from it, and it is general-purpose
  scalar calculus that correctly lives in the base library.
- **No new constant `def`.** The two workhorse constants are produced existentially, because
  `rpow_le_mul_add_const`'s own constant is existential; `Limit.polyGevAbsorbConst` (landed) is the
  only named constant this module spends.

## Downstream users

None yet. The consumer is P22 Layer F's `GlobalDataEner` assembly, which will pair this with
`GlobalDataEner`'s two other fields; the blueprint's items D and E are unaffected by it.

**UPDATED at the P23 Layer J landing (2026-08-30).** This section's "none yet" is no longer
true: `Limit.globalData13_of_solution` (`Limit/GlobalData/Data13.lean`),
`Limit.exists_globalData_of_classes` (`.../Assembly.lean`) and
`Limit.global_bound_of_classes` (`.../Headline.lean`) are live consumers of this module,
directly or through one hop. `thm:P14-main` now holds at a constructed solution with no
`GlobalData` hypothesis; what it still carries is the four analytic licences of
`DEC-P23-headline-licences` and the fixed regularization parameter.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`DEC-P22-layerA-gevrey-constant-graded` was restated by this landing and is CLOSED as of
  2026-08-30 (P23 Layer G, items G1 and G2).** The choice it demanded is made and recorded above
  (window-uniform `hgev`, not a uniform `G`). Its second half — the local boundedness of
  `Limit.gevFamilyConst … tau …` on a compact forward window and the positive lower bound for
  `Limit.gevUpgradeRadius P tau` — is **not** what closed it, and neither of those two declarations
  exists: the first was replaced by a `Finset.sup'` over the finitely many covering indices
  (`Limit.gevWindowConst`), and the second became unnecessary when P23 item G1 freed the Gevrey
  radius out of the read-off so that one radius serves a whole window. Do not go looking for either.
  What the entry waited for — `hgev` discharged at Layer A's solution — is
  `Limit.gevWindow_of_solution`.
- **`DEC-P19-ener-modulus` is discharged at a solution but not retired.** `LandauDamping.
  EnerModulus` remains a *field* of `GlobalDataEner` and remains an assumption for every abstract
  coefficient family; what changes is that it is no longer true that nothing in the repository
  proves it.
- **`DEC-P20-moment-construction` / `GATE P20-B` branch (B-γ) binds**, inherited: the multi-index
  range is `multiIndexLeDeg d ⌊P.m⌋`, which is `RegProfileSolution.heqn`'s own truncation.
- **`HYG-axioms-audit-hard-cap`** — the declarations above are not added to
  `Meta/AxiomsAudit.lean`, for the same reason Layer A's two theorems are not: that file is already
  over `check_file_sizes.py`'s hard cap and the entry's priced route is the split.
