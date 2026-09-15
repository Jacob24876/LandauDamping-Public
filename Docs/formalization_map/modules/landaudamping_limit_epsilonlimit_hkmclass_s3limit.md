---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/S3Limit.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.S3Limit
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - sobolev-embedding
  - hypothesis-class
  - epsilon-limit
  - gevrey
---

# The fibre `S3` bundle at the `ε` limit

## Main definitions

- `projSmulRightC` — private continuous linear map assembling one coordinate of the derivative.

## Main theorems

- `s3RegX_of_gevreyDecay` — the fibre `S3` bundle at **every** Sobolev weight `ρ ≥ 0`, from the
  naming equations, `C^{m+2}` of the bare zeroth fibre, and a joint Gevrey bound at each retained
  moment with one common amplitude.
- `EpsilonLimitSetup.contDiff_limitMomentRep` — **the limiting fibre is `C^n` at every order the
  retained moment budget reaches**, `|β| + n + q ≤ ⌊P.m⌋`. One
  `contDiff_succ_iff_hasFDerivAt` step per order on `HkmClass/Naming.lean`'s one-derivative fact.
- `EpsilonLimitSetup.contDiff_limitMomentRep_zero` — the case that *is* `S3RegX m`'s regularity
  clause, `C^{m+2}` of the zeroth fibre, at `m + 2 + q ≤ ⌊P.m⌋`.
- `EpsilonLimitSetup.s3RegX_limitMomentRep` — the bundle at the `ε`-limit family,
  **unconditionally**.
- `EpsilonLimitSetup.s3RegX_limitCoeffRep` — the same at the landed representative
  `Limit.EpsilonLimitSetup.limitCoeffRep`.

## Mathematical role

`Limit.UnregClass` carries two `S3RegX` bundles of the weighted zeroth fibre, at the Sobolev
weights `q₀` and `p_mid` (`hS3`, `hS3mid`). At a regularized profile both are consequences of `L²`
fibre data one Cauchy–Schwarz order up, plus the velocity-moment naming equations, plus smoothness
of the bare zeroth fibre (`Limit/RegLicence/S3Fibre.lean`).

At the `ε` limit the first two inputs are now available — the naming equations from
`HkmClass/Naming.lean`, and the `L²` data from `HkmClass/MomentL2.lean` at *every* Sobolev order at
once, which is strictly more than the regularized route gets and is why `Limit.s3Admissible` does
not reappear here.

**The third is available too, since 2026-09-06, and getting it needed the obstruction removed at
its root rather than worked around.** `S3RegX q g` used to be `ContDiff ℝ ∞ g ∧ …`, while the
limiting fibre's `η`-derivatives *are* the limiting moments
(`EpsilonLimitSetup.coordDerivX_limitMomentRep`) and those exist only inside the retained moment
budget, finite by `GATE P20-B` branch (B-γ) — so no `C^∞` witness exists anywhere in the system and
`hareg` had to be a hypothesis. Item (a) of `MATH-R9-limit-class-membership` finitized the bundle's
regularity clause to the `C^{q+2}` its `L^p` clauses are actually proved from, and
`EpsilonLimitSetup.contDiff_limitMomentRep` then supplies it here by iteration.

**One** thing still separates these theorems from `UnregClass.hS3`/`hS3mid`, and it is item (b) of
that entry:

* the **order** — the class asks for `S3RegX ⌊P.m⌋`, and the sup trace that produces the limit
  costs `q > d/2` moments plus the two orders of Clairaut budget the regularity clause carries, so
  only `S3RegX m` with `m + 2 + q ≤ ⌊P.m⌋` is reachable.

**Where the `+2` comes from, since it is the packet's only cost.** The `M007.b` Fourier induction
runs on the fold add-one identity, whose only available proof commutes a derivative to the front of
a fold by Clairaut; Mathlib's Clairaut is sharp at `C^2` for two derivatives, so a swap at the top
of a degree-`D` fold costs `C^{D+2}` and the add-one identity at degree `D` lands at `C^{D+3}`
although its two sides carry `D + 1` derivatives. The sharp statement is true and would need an
`n`-fold symmetry of `iteratedFDeriv`, which Mathlib does not have.

## Interval and regime

Every horizon time `t ∈ [0, T]`, every lattice mode, every Sobolev weight order `ρ ≥ 0`; the moment
order is the budgeted `m` with `m + 2 + q ≤ ⌊P.m⌋` and `d < 2q`.

## Downstream users

`HkmClass/LimitData.lean`.

## Compatibility notes

- `Limit.s3RegX_flat_of_fibre_L2`'s measurability hypothesis was weakened (2026-09-05) from every
  multi-index to the retained range, because `Limit.EpsilonLimitSetup.limitMomentRep` is a
  `Filter.limUnder` and takes a junk value outside the moment budget. The change is a strict
  generalization; see that lemma's own module page.
- `s3RegX_of_gevreyDecay` mentions no Landau-damping object beyond `Limit.HasMixedGevreyDecay` and
  travels with the promotion candidate registered as `PROM-R9-gevrey-domination`.
- **The `hareg` hypothesis of `s3RegX_limitMomentRep`/`s3RegX_limitCoeffRep` was removed
  (2026-09-06)** and their budget rose from `m + 1 + q ≤ ⌊P.m⌋` to `m + 2 + q ≤ ⌊P.m⌋`. The one
  consumer, `HkmClass/LimitData.lean`, was re-pointed in the same change.
- `contDiff_limitMomentRep` carries `set_option maxHeartbeats 400000`: the induction runs one
  `contDiff_succ_iff_hasFDerivAt` step per order against a rank-one sum on the sup-normed carrier,
  and the accumulated unification cost exceeds the default although each step is cheap. Measured,
  with the reason recorded at the declaration.
