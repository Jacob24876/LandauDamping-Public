---
module_path: LandauDamping/Gevrey/Dissipation.lean
import_path: LandauDamping.Gevrey.Dissipation
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p14-global-bootstrap-closure
alignment:
  - label: def:P14-quantities
    declaration: dissD
    status: proved
    divergence: a naming lemma with no content — `dissD` is exactly the sum already
      inside the landed `dissIntegrand`, given a name so that it can be handed to
      `EnergyBootstrap.EnergyScalars` as that structure's abstract `D`. It inherits
      `BootstrapQuantities`' Option-A coefficient-side reading of the summand.
  - label: def:P14-quantities
    declaration: diss_eps_sq_eq_setIntegral
    status: proved
    divergence: the source writes `Diss_ε(T)² = ∫₀ᵀ (-λ̇)·𝖣` as a definition; the Lean
      must derive it, because `Diss_ε` is built as an `ℝ≥0∞` lintegral. The derived
      equality carries one hypothesis the source does not write, the integrability
      `hint` of the scalar integrand on `(0,T]`, which is `EnergyScalars`' own field
      `intD` at the pinned `dotlam`/`D` and so is not a new obligation.
tags:
  - bootstrap-quantities
  - dissipation
  - coefficient-side
  - gevrey
  - landau-damping
---

# The dissipation factor `𝖣` and the scalar form of `Diss_ε²`

`def:P01-quantities` writes the dissipation functional as
`Diss_ε(T)² = ∫₀ᵀ (-λ̇(t))·𝖣(t) dt` with
`𝖣(t) = Σ_{|α| ≤ ⌊m⌋₊} ‖⟨∇⟩^{s/2} B(t,∇)(vᵅ f_ε(t))‖²_{L²}`. The landed `dissIntegrand` is
literally that product with the `𝖣` factor inlined. This module names the factor and records the
two facts a caller needs to hand it to `EnergyBootstrap.EnergyScalars` as that structure's
abstract `D`.

## Why the identification is a theorem, not a hypothesis

`Diss_ε` is `Real.sqrt` of the `toReal` of an `ℝ≥0∞` `lintegral`; `EnergyScalars.dissipation_le`
bounds a **real** `∫ dotlam·D`. Revision 1 of the P14 blueprint carried an `hDiss` hypothesis for
the identification, and register entry `MATH-P14-diss-carrier` was filed on the assumption that
supplying it would cross `D-5`'s coefficient/physical seam. Both halves were wrong, and the entry
was closed at the same gate on re-checking:

- the identification is **derivable** — three landed lemmas, `Real.sq_sqrt`,
  `MeasureTheory.integral_eq_lintegral_of_nonneg_ae` and `dissIntegrand_nonneg`; and
- it never leaves the coefficient side, so `D-5` (whether a coefficient-side quantity equals a
  physical operator norm) is simply a different question, which this module never asks.

This module is that entry's evidence.

## Why `dotlam`/`D` must be *pinned*, not free

The derivation is available only when `EnergyScalars`' abstract scalars are instantiated at
`dotlam := fun t => -deriv (lam P) t` and `D := dissD P fcoeff` — the substitution
`EnergyScalars`' own docstring says P09 must eventually support. Pinning also discharges
`EnergyScalars`' `dlnn` from the landed `deriv_lam_nonpos` and its `Dnn` from
`ENNReal.toReal_nonneg`.

## Main definitions

- `dissD` — the dissipation factor `𝖣(t)`, the velocity-moment sum of squared
  `⟨∇⟩^{s/2} B(t,∇)`-surrogate norms over `|α| ≤ ⌊m⌋₊`, at Sobolev exponent `σ + s/2 + 1`.

## Main theorems

- `dissD_nonneg` — `𝖣(t) ≥ 0` at every real `t`; unlike `dissIntegrand_nonneg` this needs no
  `0 ≤ t`, since only the sign of `-λ̇` does.
- `dissIntegrand_eq_mul_dissD` — the split `dissIntegrand = (-λ̇)·𝖣`, by `rfl`.
- `diss_eps_sq_eq_setIntegral` — `Diss_ε(T)²` equals the Bochner integral
  `∫_{(0,T]} (-λ̇ τ)·𝖣(τ) dτ` that `EnergyScalars.dissipation_le` bounds.

## Regime

`dissD` and the split hold at every real `t`. `diss_eps_sq_eq_setIntegral` is stated on the
half-open `Set.Ioc 0 T`, matching `Diss_ε`'s own domain; nonnegativity of the integrand there comes
from `dissIntegrand_nonneg` through `Ioc 0 T ⊆ Ici 0`. The hypothesis `hT : 0 ≤ T` is carried to
match the quantifier ledger of the downstream dissipation clause and is not used — at `T < 0` the
domain is empty and both sides are `0`.

## Downstream users

The dissipation clause of `thm:P14-main` (blueprint item 48), which is blocked on the `DEC-10`
Slice B prerequisite packet together with the rest of the `GlobalData` chain.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- Nothing here is owed. The one hypothesis, `hint`, is discharged by whatever supplies
  `EnergyScalars`' `intD`.
