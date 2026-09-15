---
module_path: LandauDamping/Gevrey/Density/MajorantBound.lean
import_path: LandauDamping.Gevrey.Density.MajorantBound
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: partial
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-majorant
    declaration: majorant_le
    status: partial
    divergence: one hypothesis beyond the source's own quantifier ranges -- `hV`, measurability in
      `tau` of `tau |-> Vsum P a rho tau k`, which the `dtau dw` interchange needs and which is not
      automatic (`Vsum` is a `tsum` over `kstar` whose summand contains an uncountable supremum
      `Phisharp = iSup over eta`, plus `varrho`'s field norm). It is carried in the narrowest
      available form, in `tau` alone rather than jointly in `(tau, w)`. `hsplit` is a naming
      hypothesis as the source intends, not an added assumption. The blueprint's `0 < T` and
      `t in Ioc 0 T` are absent, which is a strengthening.
tags:
  - landau-damping
  - p11
  - gevrey
  - density-source
  - measure-theory
---

# `lem:P11-majorant` — the density source's majorant (P11 item 22, headline)

## Main theorems
- `lintegral_sub_left_comp` — the substitution `ξ = a − ξ` inside a `lintegral` on
  `EuclideanSpace ℝ (Fin d)`.
- `enorm_summand_le` — **the per-`ℓ` integrand bound**, where Steps 2–4, the pairing, `σ_ε ≤ 1` and
  `le_Phisharp` all meet; its output is one summand of `Vsum`.
- `wblock` — `eq:P11-majorant`'s `w`-block `Θ_ε(w)·e^{λ̄⟨w⟩^s}·⟨w⟩^σ`, in `ℝ≥0∞`.
- `continuous_thetaepsHeat` — the heat kernel is continuous, at every `ε`.
- `measurable_wblock` — the `w`-block is measurable.
- `enorm_Tnl_le` — **Step 1**, the modulus of the double Bochner integral into a double `lintegral`,
  both regularizer factors discarded by `σ_ε ≤ 1`.
- `measurable_ofReal_muw` — `w ↦ μ_w(t,τ)` is measurable, via the separation.
- `majorant_le` — **`lem:P11-majorant` (`eq:P11-majorant`), the deliverable.**

## Mathematical role
`Gevrey/Density/Majorant.lean` is item 22's chain library — the pointwise core (Steps 2–4 composed)
and the `dτ dw` interchange. This file is the integral assembly on top of it, and the headline. The
split was made before the assembly was written rather than after, because `Majorant.lean` was already
at 532 lines against the repository's ~800-line hard cap.

## Compatibility notes

**The assembly in order.** Step 1 (`enorm_Tnl_le`) turns the modulus of the `dξ dτ` double Bochner
integral into a double `lintegral`, unconditionally — `enorm_integral_le_lintegral_enorm` needs no
integrability hypothesis, because a non-integrable Bochner integral is `0` and the right side is
nonnegative. The constant `⟨t⟩^b·𝒜` is then pushed inside both integrals by `lintegral_const_mul'`,
whose only side condition is `≠ ⊤`; that is what avoids any measurability obligation on the `ℓ`-sum.
The per-`ℓ` bound (`enorm_summand_le`) applies pointwise, `ENNReal.tsum_mul_left` reassembles the
`ℓ`-sum into `Vsum`, `lintegral_sub_left_comp` performs the substitution `ξ = kt − w`, and
`lintegral_lintegral_muw_comm` crosses the two integration orders.

**Where the one added hypothesis is spent.** `hV` is used exactly once, in the final interchange.
Every other step is either pointwise or uses a primed `lintegral` lemma whose only side condition is
finiteness of a constant — which is precisely why the hypothesis could be held down to measurability
in `τ` alone rather than joint measurability in `(τ,w)`. The separation of `μ_w`
(`Majorant.lean`'s `muw_eq_separated`) is what makes that possible.

**The substitution costs nothing.** Lebesgue measure on `EuclideanSpace ℝ (Fin d)` is invariant under
`ξ ↦ a − ξ` — a translation composed with a reflection — so `Measure.measurePreserving_sub_left`
applies directly, with no Jacobian and no orientation bookkeeping. That this instance is available for
`EuclideanSpace`, whose volume is `PiLp`-based, was checked before the assembly was attempted.

**`hsplit` is a naming hypothesis, not a definition**, exactly as `hHin` is in item 14: `T_{LH}+T_{HH}`
is named by its formula so that the `ℓ`-sum's absolute convergence (P10's `ass:P10-D`, the first half
of `MATH-P10-eps-uniformity`) stays visible instead of being hidden inside a definition. The formula
used is the one pinned by reading the tex directly at `eq:P11-Hnl`, `def:P11-split`,
`lem:P11-partition` and `def:P11-THL` — **not** the blueprint's original ellipsis, and **not**
`probe22`, which carried the degenerate stub `Tnl = 0`.

**The partition rewrite is discharged by the region indicator, not by a separate step.** `(1 − 1_HL)`
is spelled as `Set.indicator {p | ¬ HLregion …} 1`, which is classical and needs no `Decidable`
instance; inside `HL` the summand is `0` and the per-`ℓ` bound is trivial, outside it
`pointwise_majorant_core` applies. That is why `lem:P11-partition`'s
`indicator_LH_add_indicator_HH` is consumed at the point where `hsplit` is stated rather than inside
this proof.

**Why this page is `status: partial`.** `hV` and `hsplit` are undischarged here: slice 3 instantiates
`hsplit` at the concrete regularizer, and `hV` is supplied by the bootstrap's regularity on `a` and
`ρ`. Same call as `Gevrey/Density/Initial.lean` and `Gevrey/Density/InitialNb.lean`.

**The outer regularizing factor is a slot, generalized in the P11 slice-3 commit.** `enorm_Tnl_le`
and `majorant_le` were landed with `hsplit`'s outer factor hard-coded as `σ_ε(k,ξ)²`; the repaired
equation `eq:P11-Hnl-flat` carries `Π_ε(k)·σ_ε(k,ξ)` there instead, so both were generalized to an
**arbitrary bounded symbol** `m` with `|m| ≤ 1`, mirroring what item 12 already did for `H^in`.
Strictly stronger: the landed statements are the case `m = fun k ξ => σ_ε(k,ξ)²`. Only Step 1
changes, and only in which inequality discards the factor; the **inner** `σ_ε(k−ℓ, ξ−ℓτ)` is
untouched, because it comes from the equation's inner `S_ε`, which `def:P11-Pi` does not move.

## Downstream users
`thm:P11-easy` (item 23).
