import Mathlib
import LandauDamping.Base.GevreySymbol.WeightCoordDeriv

/-!
# `cor:P14-mu-deriv` — every coordinate derivative of `μ⁻¹` is bounded by `μ⁻¹`

P14's convolution estimate divides by the pure Gevrey multiplier

    μ(k,η) = Ψ_{0,r_*,s_*}(k,η) = exp (r_* ⟨k,η⟩^{s_*}),

i.e. the Gevrey–Sobolev weight at Sobolev exponent `0`. `cor:P14-mu-deriv` asserts that `μ⁻¹` is,
like `μ` itself, a **symbol of order zero**: every multi-index derivative of `μ⁻¹` is bounded by a
constant times `μ⁻¹`, with the constant depending only on the order.

## Why this is a reduction and not a new estimate

`μ⁻¹` is not a new object. `sobolevGevreyWeight 0 lam s k η = exp (lam ⟨k,η⟩^s)`, so inverting it
just flips the sign of the Gevrey rate:

    (Ψ_{0,r_*,s_*})⁻¹ = Ψ_{0,−r_*,s_*}   (`muInv_eq_sobolevGevreyWeight`).

P11's symbol calculus (`Base/GevreySymbol/WeightDeriv.lean`, `…/WeightCoordDeriv.lean`) therefore
already contains the whole statement — **once it admits a negative Gevrey rate**. It did not: every
lemma in that chain carried `hmu : 0 ≤ mu`. P14 item 18 (`rem:P14-sign`) removed that hypothesis in
place, by putting `|μ|` into `psiSup`; the values of `psiSup` and `symbolDerivConst` are unchanged
on `μ ≥ 0`, so no landed bound moved. This file is what that edit was for, and it is two rewrites
long.

## Regime

Every real `r_*` (either sign), `s_* ≤ 1`, every mode `k` (including `k = 0`), every multi-index
`β`, every point. In particular `0 < r_*` — the case P14 actually instantiates — is not assumed
here; the reduction is an identity, not an inequality.

## Fidelity

The constant is this repo's landed `symbolDerivConst`, **not** the tex's closed form `Ξ_M` of
`eq:P09-Xi`; see the `alignment:` rows on
`Docs/formalization_map/modules/landaudamping_base_gevreysymbol_muinverse.md`.
-/

open CylinderFourier
open CoordSobolev
open FieldTrace
open Geometry
open PeriodicBox

namespace LandauDamping

variable {d : ℕ}

/-- **The reduction underlying `cor:P14-mu-deriv`.** The inverse of the pure Gevrey multiplier is
the same multiplier at the **negated** Gevrey rate:

`(Ψ_{0,r_*,s_*}(k,η))⁻¹ = Ψ_{0,−r_*,s_*}(k,η)`.

At Sobolev exponent `σ = 0` the bracket factor `⟨k,η⟩^σ` is `1` (`Real.rpow_zero`), so the weight is
the bare exponential `exp (r_* ⟨k,η⟩^{s_*})` and the inverse is `exp (−(r_* ⟨k,η⟩^{s_*}))`. No
positivity of `r_*` or of the bracket beyond `Real.exp_neg` is used, and no hypothesis at all. -/
theorem muInv_eq_sobolevGevreyWeight (rstar sstar : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    (sobolevGevreyWeight 0 rstar sstar k η)⁻¹ = sobolevGevreyWeight 0 (-rstar) sstar k η := by
  rw [sobolevGevreyWeight, sobolevGevreyWeight, Real.rpow_zero, one_mul, one_mul,
    ← Real.exp_neg, neg_mul]

/-- **`cor:P14-mu-deriv`.** Every coordinate multi-index derivative of `μ⁻¹` is bounded, pointwise,
by an order-dependent constant times `μ⁻¹` itself:

`‖∂^β_coord (μ⁻¹ ∘ xToEuclidean)(ζ)‖`
` ≤ symbolDerivConst (∑ β) (−r_*) s_* 0 · μ⁻¹(k, xToEuclidean ζ)`,

with `μ = Ψ_{0,r_*,s_*}` and the `ℂ`-valued spelling that the convolution estimate consumes.

Two rewrites: `muInv_eq_sobolevGevreyWeight` turns both sides into the weight at Gevrey rate
`−r_*`, and `norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le` — P11 item 10's coordinate
corollary, at `mu := −r_*`, `p := s_*`, `r := 0` — closes it. The negative first argument is
exactly what P14 item 18 (`rem:P14-sign`) unlocked.

**Fidelity.** The constant is this repo's landed `symbolDerivConst`
(`2^N · bracketDerivConst N r · expDerivBound N (psiSup N |μ| p)`), not the tex's `Ξ_M` closed form
of `eq:P09-Xi`, which is not the constant P09's lemma was formalized with. -/
theorem norm_iteratedCoordDerivX_muInv_le {rstar sstar : ℝ} (hss1 : sstar ≤ 1)
    (k : LatticeVec d) (β : Fin d → ℕ) (ζ : X d) :
    ‖iteratedCoordDerivX β
        (fun z : X d =>
          (((sobolevGevreyWeight 0 rstar sstar k (xToEuclidean z))⁻¹ : ℝ) : ℂ)) ζ‖
      ≤ symbolDerivConst (∑ j, β j) (-rstar) sstar 0
          * (sobolevGevreyWeight 0 rstar sstar k (xToEuclidean ζ))⁻¹ := by
  have hfun : (fun z : X d =>
        (((sobolevGevreyWeight 0 rstar sstar k (xToEuclidean z))⁻¹ : ℝ) : ℂ))
      = fun z : X d =>
        ((sobolevGevreyWeight 0 (-rstar) sstar k (xToEuclidean z) : ℝ) : ℂ) := by
    funext z
    rw [muInv_eq_sobolevGevreyWeight]
  rw [hfun, muInv_eq_sobolevGevreyWeight]
  exact norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le hss1 k β ζ

end LandauDamping
