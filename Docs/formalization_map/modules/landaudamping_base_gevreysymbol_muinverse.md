---
module_path: LandauDamping/Base/GevreySymbol/MuInverse.lean
import_path: LandauDamping.Base.GevreySymbol.MuInverse
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p14-global-bootstrap-closure
alignment:
  - label: cor:P14-mu-deriv
    declaration: muInv_eq_sobolevGevreyWeight
    status: proved
  - label: cor:P14-mu-deriv
    declaration: norm_iteratedCoordDerivX_muInv_le
    status: partial
    divergence: the constant is this repo's landed `symbolDerivConst`
      (`2^N . bracketDerivConst N r . expDerivBound N (psiSup N |mu| p)`), not the tex's `Xi_M`
      closed form of `eq:P09-Xi`, which is not the constant P09's lemma was formalized with.
tags:
  - landau-damping
  - p14
  - gevrey
  - symbol-calculus
  - coordinate-derivative
  - promotion-candidate
---

# `μ⁻¹` is a symbol of order zero (P14, `cor:P14-mu-deriv`)

## Main theorems
- `muInv_eq_sobolevGevreyWeight` — **the reduction**: `(Ψ_{0,r_*,s_*}(k,η))⁻¹ = Ψ_{0,−r_*,s_*}(k,η)`.
  At Sobolev exponent `0` the bracket factor is `1` (`Real.rpow_zero`), so the weight is the bare
  exponential and inverting it negates the Gevrey rate. Hypothesis-free.
- `norm_iteratedCoordDerivX_muInv_le` — **`cor:P14-mu-deriv`**:
  `‖∂^β_coord (μ⁻¹ ∘ xToEuclidean)(ζ)‖ ≤ symbolDerivConst (∑ β) (−r_*) s_* 0 · μ⁻¹(k, ·)`, in the
  `ℂ`-valued spelling the convolution estimate consumes.

## Mathematical role
P14's convolution estimate divides by the pure Gevrey multiplier `μ = Ψ_{0,r_*,s_*}`, and needs
`μ⁻¹` to behave like a symbol of order zero: differentiating it costs a constant, not growth. That
is not a new estimate — it is P11's symbol calculus evaluated at a **negative** Gevrey rate, which
is why this file is two rewrites long.

## Compatibility notes
**This file is the reason P14 item 18 edited a landed definition.** P11's chain
(`Base/GevreySymbol/WeightDeriv.lean`, `…/WeightCoordDeriv.lean`) carried `hmu : 0 ≤ mu` throughout
and `psiSup N mu p := max 1 (mu * bracketDerivConst N p)`. Gate `G-B` of
`_formalization/p14_global_bootstrap_closure.blueprint.md` ruled to generalize **in place**, to
`|mu|`, rather than to grow a primed sibling tree at `|μ|` — which would have added a fourth
spelling on top of the three `HYG-coordderiv-three-spellings` already records. `psiSup` and
`symbolDerivConst` are unchanged in value on `μ ≥ 0`, so no landed consumer's bound moved; only
argument lists did.

**The order argument is the multi-index's total order.** `norm_iteratedCoordDerivX_muInv_le` invokes
the coordinate corollary at `∑ j, β j`, inheriting that lemma's own divergence: it is weaker than a
per-multi-index bound with a `β`-dependent constant, which no consumer reads.

**The Sobolev exponent is pinned at `0`, and that is the statement, not a restriction.** `μ` is by
definition the *pure Gevrey* factor of the weight; the mixed case `σ ≠ 0` is
`norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le` itself and needs no separate name.

## Downstream users
P14's convolution estimate (the `μ`-division step of `cor:P14-mu-deriv`'s consumer chain). Nothing
imports this file yet.

## Deferred tasks
`PROM-P11-symbol`: promotion material with the rest of `Base/GevreySymbol/` — it imports only
Mathlib and `WeightCoordDeriv`, so it moves with the same `DEC-6` cut.
`MATH-P07-F3`: this file narrows what remains of that entry; see its `why:` for the 2026-08-15
paragraph.
