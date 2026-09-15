---
module_path: LandauDamping/Base/CountableMinkowskiL2.lean
import_path: LandauDamping.Base.CountableMinkowskiL2
namespace: MeasureTheory, ENNReal
dependency_layer: FunctionSpaces
status: production
tags:
  - countable-minkowski
  - eLpNorm
  - lintegral
  - tsum
  - monotone-convergence
  - ennreal
  - mathlib-gap
  - promotion-candidate
---

# Countable `L²` Minkowski: the `eLpNorm` of a pointwise `tsum`

The countable triangle inequality for `eLpNorm` at exponent `2`,

    eLpNorm (fun x => ∑' n, f n x) 2 μ ≤ ∑' n, eLpNorm (f n) 2 μ

for an arbitrary measure space and an arbitrary `NormedAddCommGroup`-valued family, plus
the three partial-sum abbreviations and the two `lintegral` lemmas it is assembled from.

The argument is truncate-and-pass-to-the-limit: bound each *finite* partial sum by finite
Minkowski (`eLpNorm_sum_le`) and then by the `tsum` (`ENNReal.sum_le_tsum`); observe that
squaring commutes with the monotone `⨆` over truncations in `ℝ≥0∞`; and let monotone
convergence (`lintegral_iSup'`) do the limit. The three partial sums are deliberately opaque
`def`s rather than inlined `Finset.sum`s — that is what keeps the `lintegral_iSup'`
unification first-order and avoids `whnf` blowup on the sum.

## Why this lives under `Base/`

Nothing here mentions a Landau-damping object — no parameters, no echo kernel, no
Vlasov–Poisson field, no Volterra kernel. Every statement is quantified over an arbitrary
`MeasurableSpace α`, an arbitrary `MeasureTheory.Measure α` and an arbitrary
`NormedAddCommGroup E`. It is a **promotion candidate for `AnalysisBase`** under Phase 4
decision D1 (quarantine locally, promote in batches), as a `FunctionSpaces`- or
`Measure`-layer file. **Do not add anything Landau-damping-specific to it**; that forfeits
the promotion.

The namespaces are chosen so promotion is a **file move with zero renaming**: the six
measure-theoretic declarations sit in `namespace MeasureTheory` next to the `eLpNorm` API
they extend, and the one purely order-theoretic `ℝ≥0∞` fact sits in `namespace ENNReal`,
where it belongs — it says nothing about measures. As a side effect the Volterra chain's
call sites needed no edit at all: `NeumannSeries` already `open MeasureTheory`.

## It fills a real gap in Mathlib's `eLpNorm` API

Verified against the pinned Mathlib (`v4.29.1`) rather than assumed:

- Mathlib has the **binary** triangle inequality `MeasureTheory.eLpNorm_add_le` and its
  finite `Finset` form `MeasureTheory.eLpNorm_sum_le` (which this file consumes);
- the only countable variant present is
  `eLpNorm'_sum_norm_sub_le_tsum_of_cauchy_eLpNorm'`, which is **`private`** and is
  specialised to a Cauchy-sequence hypothesis on consecutive differences — machinery
  internal to the `Lp`-completeness proof, not a usable countable Minkowski inequality;
- there is no public
  `eLpNorm (fun x => ∑' n, f n x) p μ ≤ ∑' n, eLpNorm (f n) p μ`.

So `eLpNorm_two_tsum_le` is new content, not a re-derivation of something reachable by
`exact?`. It is stated only at `p = 2` because the proof squares; general `p` would need a
different argument and no consumer here needs it.

## Main definitions

- `enormPartial` (`MeasureTheory`) — the opaque `ℝ≥0∞`-valued partial sum
  `∑_{n<N} ‖f n x‖ₑ`.
- `sqEnormPartial` (`MeasureTheory`) — its square, kept a separate `def` so `lintegral_iSup'`
  sees a first-order head.
- `normPartial` (`MeasureTheory`) — the opaque real-valued partial sum `∑_{n<N} ‖f n x‖`.

## Main theorems

- `sq_iSup_of_monotone` (`ENNReal`) — squaring commutes with a monotone `⨆` over `ℕ` in
  `ℝ≥0∞`: `(⨆ n, a n)² = ⨆ n, (a n)²`. Purely order-theoretic (`ENNReal.iSup_mul` /
  `ENNReal.mul_iSup` plus a `max`-diagonal argument); monotonicity is what makes the
  double supremum collapse.
- `lintegral_sqEnormPartial_le` (`MeasureTheory`) — each squared partial-sum integral is
  bounded by `(∑' n, ‖f n‖₂)²`, for an arbitrary measure and every truncation `N`. Only
  `AEStronglyMeasurable` of each `f n` is used; no finiteness anywhere.
- `lintegral_sq_tsum_enorm_le` (`MeasureTheory`) — the monotone-convergence bound
  `∫⁻ (∑' n, ‖f n x‖ₑ)² ∂μ ≤ (∑' n, ‖f n‖₂)²`. The `⨆` over truncations is pointwise, so
  no uniform integrability is needed.
- `eLpNorm_two_tsum_le` (`MeasureTheory`) — **the countable `L²` triangle inequality**
  (Minkowski for a `tsum`): `‖∑' n, f n‖₂ ≤ ∑' n, ‖f n‖₂`, at the **fixed** exponent `2`
  for an arbitrary measure space and `NormedAddCommGroup` target. Trivially true when the
  right side is `∞`, so it carries no finiteness hypothesis.

## Mathematical role

The one ingredient needed to sum a Neumann series *in norm* rather than pointwise: it
converts a geometric per-term bound `‖f n‖₂ ≤ ε₀ⁿ·C` into a bound on the norm of the sum.
Without it the Volterra chain could only produce a.e. pointwise statements about
`∑' n, (T_K)^[n] H` and could not get the `(1−ε₀)⁻¹` transfer constant.

## Downstream users

`LandauDamping/Volterra/DensityDecayTransfer/NeumannSeries.lean`:
`eLpNorm_two_tsum_le` in `eLpNorm_A_rhoNeumann_le` (the a-priori `L²` finiteness of the
Neumann profile) and `lintegral_sq_tsum_enorm_le` in `ae_summable_iterate` (a.e. absolute
summability of the iterate series). The other five declarations are internal to those two.

## Compatibility notes

- Imports `Mathlib` only — no `AnalysisBase` and no `LandauDamping` module. That is the
  honest minimal import and it is what makes the D1 promotion a pure file move.
- **Two namespaces on one page.** Six declarations are in `MeasureTheory`, one
  (`sq_iSup_of_monotone`) in `ENNReal`; the front matter lists both, comma-separated.
  Consumers reaching the `ENNReal` one from outside that namespace must qualify it, which
  is why the single internal use inside `lintegral_sq_tsum_enorm_le` reads
  `ENNReal.sq_iSup_of_monotone`.
- **No `source:` and no `alignment:` rows.** This module formalizes no paper statement: it
  is infrastructure the Volterra chain needed, and inventing a label for it would put a
  fiction in the correspondence table. `eLpNorm_two_tsum_le` was recorded on the old
  TestProject page as a "reusable `L²` utility", never against a label.
- **Verbatim split** out of
  `LandauDamping/Volterra/DensityDecayTransfer/NeumannSeries.lean` (itself the migration of
  `PDE/HarmonicAnalysis/Volterra/DensityDecayTransfer/NeumannSeries.lean` at TestProject
  tag `phase4-volterra-split`, `adf5841`). Statements, proofs and the three
  `set_option maxHeartbeats 1000000 in` guards are unchanged; only the enclosing namespace
  and the header docstring differ. In the source these seven declarations were inside
  `namespace Volterra`, where no other consumer could find them.
- Each `maxHeartbeats` guard carries the explanatory comment this repo's
  `linter.style.maxHeartbeats` requires. That linter runs under `lake build` (via
  `weak.linter.mathlibStandardSet` in `lakefile.toml`) but **not** under the bare `lean`
  invocation `scripts/check_scratch.py` uses, so a `check_scratch` clean file can still
  warn under `lake build`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`. `eLpNorm_two_tsum_le` depends on exactly
  `[propext, Classical.choice, Quot.sound]`.
- **Queued for D1 promotion to `AnalysisBase`.** Nothing blocks it: no local dependencies,
  no domain content, namespaces already final.
- The general-`p` countable Minkowski inequality is **not** proved. The squaring step is
  essential to this argument, so `p ≠ 2` needs a different proof; add it only if a
  consumer appears.
