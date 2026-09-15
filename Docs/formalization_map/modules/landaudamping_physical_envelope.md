---
module_path: LandauDamping/Physical/Envelope.lean
import_path: LandauDamping.Physical.Envelope
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - harmonic-analysis
  - fourier
  - multiplier
  - envelope
  - physical-side
  - uniqueness
---

# The weighted pointwise envelope on the mixed analysis map

## Main definitions

- `velocityStepDeriv` — one velocity derivative in the direction `e_j`, as an operator on functions
  of `v` alone. The atom the velocity iterate is built from.
- `iteratedVelocityDeriv` — the `n`-fold **pure** velocity derivative `∂_{v_j}^n`, applied fibrewise
  in the position variable.
- `iteratedPositionDeriv` — the `n`-fold **pure** position derivative `∂_{x_j}^n`, applied fibrewise
  in the velocity variable, through `CoordSobolev.coordDerivX`.
- `VelocityMultiplierHyp` — what `Limit.physCoeff_fderiv_velocity` asks of its input, verbatim and
  in one object: integrable fibres, differentiable fibres, integrable fibrewise derivative. No
  direction and no dominating function occur.
- `PositionMultiplierHyp` — what `Limit.physCoeff_coordDerivX` asks of its input, verbatim and in
  one object, at a fixed pair of dominating functions `G` (for the coordinate derivatives) and `G₀`
  (for the function). Nine clauses; the direction `j` enters only through
  `continuous_coordDerivX`.
- `HasPositionMultiplierHyp` — `PositionMultiplierHyp` with `G`, `G₀` existentially bound. The
  dominating functions genuinely change with the differentiation order, so the iterated multiplier
  quantifies over this predicate rather than over one fixed pair.

## Main theorems

- `one_add_two_sums_pow_le` — the two-family power inequality
  `(1 + ∑ a_j + ∑ b_j)^N ≤ (1+2d)^N · (1 + ∑ a_j^N + ∑ b_j^N)` for nonnegative families. The
  two-family analogue of `Limit.one_add_sum_pow_le_one_add_sum_pow`; proved by bounding every
  summand by `r := max 1 (max_j max (a_j) (b_j))` and recognising `r^N` as one of the `2d + 1`
  summands on the right.
- `mixedBracket_pow_le_sum_coord_pow` — **the arithmetic core**:
  `⟨k,ξ⟩^{2N} ≤ (1+2d)^N · (1 + ∑_i k_i^{2N} + ∑_i ξ_i^{2N})`. Only pure one-directional powers of
  order `2N` appear, which is what makes this whole route affordable. Natural-number exponent
  throughout (`Monoid.npow`), never `Real.rpow`.
- `iteratedVelocityDeriv_zero`, `iteratedVelocityDeriv_succ`, `iteratedPositionDeriv_zero`, `iteratedPositionDeriv_succ` — the two recursions the inductions run on. The *outermost*
  derivative is the new one, so each step applies the single-step lemma to the previous iterate.
- `physCoeff_iteratedVelocityDeriv` — the iterated velocity multiplier
  `physCoeff (∂_{v_j}^n u) k ξ = (i ξ_j)^n · physCoeff u k ξ`, i.e.
  `Limit.physCoeff_fderiv_velocity` applied `n` times, with its hypothesis package asked of every
  iterate strictly below the order `n`.
- `physCoeff_iteratedPositionDeriv` — the iterated position multiplier
  `physCoeff (∂_{x_j}^n u) k ξ = (i k_j)^n · physCoeff u k ξ`, i.e. `Limit.physCoeff_coordDerivX`
  applied `n` times, with its dominating functions re-chosen at each order.
- `pow_mul_norm_physCoeff_le_position`, `pow_mul_norm_physCoeff_le_velocity` — the two
  one-directional pieces, at the **even** order `2N` where the phase `(i k_j)^{2N}` has modulus
  `k_j^{2N}` and no sign survives `‖·‖`: `k_j^{2N}·‖physCoeff u k ξ‖ ≤ boxCoeffConst d · ∫‖∂_{x_j}^{2N} u‖`
  and its velocity twin.
- `mixedBracket_pow_mul_norm_physCoeff_le` — **the deliverable**:
  `⟨k,ξ⟩^{2N}·‖physCoeff u k ξ‖ ≤ (1+2d)^N · boxCoeffConst d · (∫‖u‖ + ∑_i ∫‖∂_{x_i}^{2N} u‖ + ∑_i ∫‖∂_{v_i}^{2N} u‖)`,
  uniformly in `(k, ξ)`.

## Mathematical role

This is the single estimate every *size* field of `Limit.UnregClassOn` is meant to be read off
from — `hL2`, `hfin`, `hbound` and the polynomial envelope `Limit.HasPolynomialEnvelopeOn` all
follow from it by Cauchy–Schwarz against a negative power of the velocity bracket. It is Layer C
of `_formalization/r10_physical_uniqueness.blueprint.md`; items 19.21–19.23 rest on it.

The content is three steps. The arithmetic step turns the weight `⟨k,ξ⟩^{2N}` into the `2d + 1`
pure coordinate powers `1`, `k_i^{2N}`, `ξ_i^{2N}`. The multiplier step turns each such power,
against `physCoeff u`, into the coefficient field of one **pure one-directional** derivative of
order `2N` — by iterating the two landed single-step multipliers of
`Physical/CoeffMultiplier.lean`, never by a multi-index Leibniz rule. The estimate step closes each
of the `2d + 1` groups with the `L¹` sup bound `Limit.norm_physCoeff_le`.

**Why this route and not `L²`/Plancherel.** The obvious alternative bounds the weighted coefficient
field in `L²` by Plancherel against the physical `H^{2N}` norm. It was considered and rejected on
two counts.

- *Order floor.* The Plancherel route needs `⟨k,ξ⟩^{2N}` dominated by a **full** multi-index family
  `∂^α` with `|α| ≤ 2N`, hence by the whole `H^{2N}_{x,v}` norm, and its constant is a
  `card (multiIndexLeDeg d (2N))`-term sum. This route needs only the `2d` pure derivatives
  `∂_{x_i}^{2N}`, `∂_{v_i}^{2N}` plus `u` itself, with a `2d + 1`-term constant. The same
  trade-off, one layer down, is recorded in the docstring of
  `Limit.one_add_sum_pow_le_one_add_sum_pow`.
- *Missing bridge.* Plancherel in the **mixed** (lattice × Euclidean) variable does not exist in
  this repository: the position direction is a box Fourier series and the velocity direction a
  Euclidean transform, and nothing pairs the two isometries. `Limit.norm_physCoeff_le` needs no such
  bridge — both characters are unimodular, so the only surviving constant is
  `Limit.boxCoeffConst d = (2π)^{-d/2}`.

**What the route costs.** It is an `L¹`-in, sup-out estimate: the right-hand side is a sum of `L¹`
norms, not `L²` norms, so a consumer holding an `H^K` bound pays one Cauchy–Schwarz against a
negative power of the velocity bracket to enter — the `d < 2(L - |β|)` slack already priced in
`Physical/MomentIntegrability.lean`. The order floor it fixes is `2N` **pure** derivatives in each
of the `2d` coordinate directions: a consumer asking for the weight `⟨k,ξ⟩^{σ}` must take
`2N ≥ σ`, and pays nothing extra for mixed derivatives. That is strictly cheaper than the
`H^{2N}_{x,v}` floor the Plancherel route would have imposed.

## Interval and regime

Every dimension `d`, every order `N`, every `(k, ξ)`. The degenerate dimensions are probed by two
`example`s at the end of the file (blueprint risk R6): at `d = 0` both coordinate sums are empty,
`mixedBracket k ξ = 1` and `mixedBracket_pow_le_sum_coord_pow` collapses to `⟨k,ξ⟩^{2N} ≤ 1`;
at `d = 1` the constant is `3^N` and each sum is the single term `i = 0`. The constant
`(1 + 2d)^N · boxCoeffConst d` depends on `d` and `N` alone and is bound **outside** every
quantifier, including outside `(k, ξ)` — that uniformity is the whole point of the statement.

## Downstream users

Blueprint items 19.21 (`hL2`), 19.22 (`hfin`) and 19.23 (`hbound`) of
`_formalization/r10_physical_uniqueness.blueprint.md`, and through 19.23 the class field
`Limit.UnregClassOn.hbound` and item 20.1's `Limit.UnregClassOn.hasPolynomialEnvelopeOn`. None of
them is landed yet; this module is the enabler they were waiting on.

## Compatibility notes

- The two iterates are `Function.iterate` of a single-coordinate operator, **not**
  `CoordSobolev.iteratedCoordDerivX` at a multi-index. That machinery exists and is used by
  `Limit.IsVelocityMomentFamilyOn`, but it folds over all `d` coordinates and its `_succ` equation
  (`FieldTrace.iteratedCoordDerivX_add_single`) carries a `ContDiff ℝ ∞` or a finite-order
  smoothness hypothesis. Here only one direction is ever differentiated and the recursion must be
  hypothesis-free, so `(CoordSobolev.coordDerivX j)^[n]` — which is literally what
  `iteratedCoordDerivX (Pi.single j n)` folds to — is used directly and both `_succ` equations are
  definitional.
- `PositionMultiplierHyp`'s `norm_coordDerivX_le` dominates **every** coordinate derivative, not
  only the `j`-th. That is not slack: `Limit.physCoeff_coordDerivX` differentiates a parametric
  integral over the sup-normed carrier `Geometry.X d`, where the vehicle is
  `MeasureTheory.hasFDerivAt_integral_of_dominated_of_fderiv_le` and the dominating hypothesis has
  to control the **full** Fréchet derivative. See the module docstring of
  `Physical/CoeffMultiplier.lean`.
- The hypothesis packages quantify as `∀ m, m < n → …`, i.e. over the iterates the induction
  actually differentiates, and the position one as `∀ m < n, ∃ G G₀, …`. The `∃` under a `∀` is a
  *hypothesis* shape, not a constant-uniformity violation: a derivative of order `m` is genuinely
  dominated by a different `L¹` function than one of order `m + 1`, and the constant of the
  conclusion carries no `m` at all.
- **"Only pure one-directional derivatives" describes the conclusion, not the hypotheses — read
  this before computing an order floor.** Because both single-step lemmas control a *full* Fréchet
  derivative (previous note), `PositionMultiplierHyp j G G₀ (∂_{x_j}^m u)` asks for
  `∂_{x_i} ∂_{x_j}^m u` for **every** `i`, and `VelocityMultiplierHyp (∂_{v_j}^m u)` for the full
  `fderiv` of `∂_{v_j}^m u`. Running `m` from `0` to `2N - 1`, the derivatives the hypotheses touch
  are those of multi-index shape `e_i + m·e_j` with `m + 1 ≤ 2N`, separately in position and in
  velocity. That is still strictly cheaper than the Plancherel route's full family
  `{∂^α : |α| ≤ 2N}` — no mixed `x`–`v` derivative anywhere, and no multi-index with three or more
  distinct active directions — but a consumer's floor must be computed against
  `{e_i + m·e_j : m < 2N}`, **not** against `{2N·e_j}`. A jointly `C^{2N}` competitor with all such
  derivatives `L¹`-dominated meets every clause.
- The exponent is a natural number and `mixedBracket` is nonnegative, so everything here is
  `Monoid.npow`. A consumer meeting `sobolevGevreyWeight σ 0 0 k ξ = ⟨k,ξ⟩ ^ σ` with `σ : ℝ` must
  convert with `Real.rpow_natCast` **once**, at the top of its own file
  (`_formalization/run_acceleration.md` §3.6).

## Deferred tasks

- **A register entry is owed for the arithmetic promotion, and this page is not it.**
  `one_add_two_sums_pow_le` is Landau-damping-free real arithmetic and belongs beside
  `Limit.one_add_sum_pow_le_one_add_sum_pow` wherever that one eventually lands — i.e. in
  `AnalysisBase`, on the same decision as `PROM-R10-phys-hkell` and not before it. It is held here
  because `Physical/MomentIntegrability.lean` holds the one-family version and splitting the pair
  across repositories before the physical side settles would be premature. The packet owner must
  file this in `_formalization/deferrals.yaml` (suggested id `PROM-R10-envelope-arith`, trigger:
  the commit that promotes `one_add_sum_pow_le_one_add_sum_pow`); the agent that wrote this module
  was scoped out of editing the register.
- **A register entry is owed for the route substitution, and this page is not it.** The blueprint's
  own sketches for items 19.21/19.22 name a *fibrewise Plancherel* route; this module deliberately
  supplies the pointwise `L¹`-in envelope instead, for the two reasons under **Mathematical role**.
  Whoever lands 19.21–19.23 must record the substitution on those blueprint items — the Plancherel
  bridge this repository does not have should not be re-derived by a later agent reading the
  blueprint literally.
