import LandauDamping.Gevrey.Nonlinear.Witness.Packet
import LandauDamping.Gevrey.Nonlinear.Witness.PacketOps
import LandauDamping.Gevrey.Nonlinear.Witness.PacketRegularity
import LandauDamping.Gevrey.Nonlinear.Witness.Lift
import LandauDamping.Gevrey.Nonlinear.Witness.Field
import LandauDamping.Gevrey.Nonlinear.Witness.Descent
import LandauDamping.Gevrey.Nonlinear.Witness.Drift.Modes
import LandauDamping.Gevrey.Nonlinear.Witness.Drift
import LandauDamping.Gevrey.Nonlinear.Witness.PacketAlgebra
import LandauDamping.Gevrey.Nonlinear.Witness.Transport
import LandauDamping.Gevrey.Nonlinear.Witness.Data
import LandauDamping.Gevrey.Nonlinear.Witness.Nonvanishing
import LandauDamping.Gevrey.Nonlinear.Witness.Nondegeneracy
import LandauDamping.Gevrey.Nonlinear.Witness.HermiteNonvanishing
import LandauDamping.Gevrey.Nonlinear.Witness.Assemble
import LandauDamping.Gevrey.Nonlinear.Witness.Pairing
import LandauDamping.Gevrey.Nonlinear.Main
import LandauDamping.Gevrey.Nonlinear.Interface.Discharge

/-!
# P08 Stage C — the nonvacuity witness for `Nonlinear.MainData`

`Nonlinear.MainData` (`Gevrey/Nonlinear/Main/Data.lean`) is the datum bundle `thm:P08-main` is
conditional on: about a hundred fields tying forty-five elements of `CylinderL2 d d` by naming
equations, coefficient relations, regularity classes and the four gated structures of
`RegularizedVP.l2_skew_cancellation`.  Until this module, **nothing in either repository
constructed a term of it**, and the standing register entry `MATH-P08-decomp-nonvacuity` recorded
that its hypothesis bundle was satisfied by no datum.

`witnessMainData` is such a term.

## The parameter range, stated once

`0 ≤ s < 2` and `0 < d`.  **Everything else is free**: the Gevrey radius `lam`, the Sobolev
exponent `σ`, the regularization `ε`, the order `m`, the time `t`, the Gaussian width `τ > 0` and
the field mode `ℓ₀` are arbitrary and of either sign.

* `0 ≤ s < 2` is `AnalysisBase`'s Schwartz-membership range for the Sobolev–Gevrey weight times a
  Gaussian; it strictly contains `thm:P08-main`'s own `0 < s < 1`.  Freedom in `lam` is what makes
  the construction cover the whole Gevrey range rather than one point of it.

  ⚠️ **Correction, 2026-08-10.**  Until this date these two lines read:

  > "Freedom in `lam` is the entire point of the construction: at `lam = 0` the weight `B` is the
  > identity, so `B L w = L B w` and the commutator term of `eq:P08-decomp` is forced to `0`."

  That sentence is **false for the `B` this file actually builds**, on two independent grounds.
  (i) `witBW` applies `sobolevGevreyWeight (σ + 1) lam s`, which at `lam = 0` is `⟨k,η⟩^{σ+1}` —
  the identity only if `σ + 1 = 0`, which the `0 < σ + 1` every weight clause carries excludes; and
  `mixedBracket k η ≥ 1` with equality only at `(0, 0)`, so the weight genuinely differs from `1`
  off the origin (`one_lt_sobolevGevreyWeight`).  (ii) `witBLw_elt_ne_witLBW_elt` below assumes only
  `0 < σ + 1` and `0 ≤ lam`, hence holds **at** `lam = 0`, and concludes `B L w_α ≠ L B w_α` there —
  the exact negation of the deleted sentence.  It was a leftover from the superseded design
  (`_formalization/p08_decomp_witness.blueprint.md`) in which `B` was a pure Gevrey multiplier
  `sobolevGevreyWeight σ lam s` and `σ = lam = 0` really did switch it off.  The correction matters
  because `Witness/CalCKernel.lean` and `Witness/CalC.lean` evaluate the commutator pairing **at**
  `lam = 0` and get a nonzero answer for every `t ≠ 0`
  (`Witness.calC_witnessMainData_ne_zero`).
* `0 < d` is **not** in the approved blueprint and is necessary: `RegularizedVP.fundamentalDomain`
  is a `Pi`-order `Set.Ico`, which is *empty* at `d = 0`, so the transport and
  integration-by-parts gates are false there.  Register: `MATH-P08-witness-dim-positive`.

## What is proved about the datum, and what is not

⚠️ **Inhabitation alone closes nothing.** The all-zero datum satisfies `MainData` — measured, and
recorded in `MATH-P08-decomp-nonvacuity`'s own amendment — so a witness means something only
together with an explicit nondegeneracy conclusion about its *named* objects.

`witness_nondegenerate` is that conclusion, and its load-bearing clause is `D.BLw α ≠ D.LBW α`:
**the commutator `[B, L] w_α` of `eq:P08-decomp` is not structurally forced to zero at this
datum.** That clause is the exact negation of the ground on which a `lam = 0` witness would have
been declined, and it needs `0 < σ + 1` and `0 ≤ lam` — hypotheses of the *theorem*, never of
`witnessMainData`, which stays free in `σ` and `lam`.

The `𝒮ⁱⁿ` clause `∀ β ∈ (Iic α).erase 0, TinB β (α−β) ≠ 0` is the eleventh and last conjunct, and
it landed with `Witness/HermiteNonvanishing.lean`.  It is the one clause whose coefficient is a
product of *two* derivatives of Gaussians in the frequency — `∂^β_η σ_ε` against `∂^{α−β}_η` of the
base — so the velocity-side reading that handles every other `v^γ` here does not survive.  What
closes it is not a density statement but the closed form `eq:P08-sigma-chain` already proved in
`Base/FieldTrace/FiberSobolev/SymbolDeriv/SigmaDeriv.lean`, together with the fact that `h_n` has
leading coefficient
`2^n` and so is a nonzero polynomial.  It needs `ε ≠ 0`, and needs it genuinely: at `ε = 0` the
symbol `σ_ε` is `1` and `∂^β_η σ_ε ≡ 0` for every `β ≠ 0`.

One thing is **not** proved and must not be inferred.

* **`calC ≠ 0`.** The commutator is nonzero; the *pairing* `calC = ⟪B w_α, [B,L] w_α⟫` is a
  `d`-dimensional Gaussian integral against an `rpow` weight with no closed form and no sign.
  Register: `MATH-P08-witness-calC-nonzero`, refused and filed.

With the `𝒮ⁱⁿ` clause in hand, `MATH-P08-decomp-nonvacuity` and
`MATH-P08-witness-Sin-nondegenerate` are **closed** — the first by construction, exactly as its own
amendment demanded.

## One correction to the approved blueprint, measured here

`thm:P08-main` requires the potential to decay: `‖Ŵ(l)‖ ≤ C_W·|l|^{-(1+γ_W)}` uniformly in `l`.
Slice S8's `witW ≡ 1` fails that for every `C_W`.  The datum therefore carries
`Witness.witWdecay ℓ₀ = witRho ℓ₀`, which generates the **same field** (`fieldSymbol_witWdecay`)
and has finite support.  Nothing else changes.
-/

open MeasureTheory CylinderFourier FieldTrace RegularizedVP MultiIndex Geometry CoordSobolev
open LandauDamping.Background
open scoped ComplexConjugate ContDiff CylinderFourier ENNReal SchwartzMap

namespace LandauDamping.Nonlinear.Witness

noncomputable section

variable {d : ℕ}

/-! ## V59 — the datum -/

/-- **The nonvacuity witness: a term of `Nonlinear.MainData`.**

Every field is one lemma of slices S4–S11 read at the right index; the seven that are not are
`Witness/Assemble.lean`.  The profile is the finite-mode Gaussian packet of `Witness/Data.lean`,
the field is `E(x)_j = 2 ℓ₀_j sin⟪ℓ₀,x⟫`, the lift is the packet's pullback to the `2π` cover
rescaled by the forced `(2π)^{-d/2}`, and the descent is the constructed `Witness.descend`.

Regime: `0 < d`, `0 ≤ s < 2`, `0 < τ`; `m`, `ε`, `σ`, `lam`, `t` and `ℓ₀` arbitrary. -/
def witnessMainData (d m : ℕ) {ε σ lam s t τ : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (hs0 : 0 ≤ s) (hs2 : s < 2) (ℓ₀ : Fin d → ℤ) : MainData d m ε σ lam s t where
  f := (witBase τ ℓ₀).elt hτ
  g := (witG τ ε ℓ₀).elt hτ
  Lg := (witLg hτ ε t ℓ₀).elt (half_pos hτ)
  SepsLg := (witSepsLg hτ ε t ℓ₀).elt (half_pos hτ)
  W := witWdecay ℓ₀
  rho := witRho ℓ₀
  Efield := witEfield ℓ₀
  Fdrift := witFdrift t ℓ₀
  descend := descend
  G := (witG τ ε ℓ₀).lift hτ
  GB := fun γ => (witBW hτ hs0 hs2 ε σ lam ℓ₀ γ).lift (half_pos hτ)
  Dt := fun j => (witG τ ε ℓ₀).dtLiftFam hτ t j
  DtwLift := fun γ j => (witWw τ ε ℓ₀ γ).dtLiftFam hτ t j
  DtBLift := fun γ j => (witBW hτ hs0 hs2 ε σ lam ℓ₀ γ).dtLiftFam (half_pos hτ) t j
  Dzw := fun γ j => (witWw τ ε ℓ₀ γ).dzFam hτ j
  DzB := fun γ j => (witBW hτ hs0 hs2 ε σ lam ℓ₀ γ).dzFam (half_pos hτ) j
  bw := fun γ k => ((witWw τ ε ℓ₀ γ).Φ k).toVel hτ
  bB := fun γ k => ((witBW hτ hs0 hs2 ε σ lam ℓ₀ γ).Φ k).toVel (half_pos hτ)
  Dtg := fun j => (witDtg τ ε t ℓ₀ j).elt hτ
  uu := fun γ => (witUu τ ℓ₀ γ).elt hτ
  Buu := fun γ => (witBuu hτ hs0 hs2 σ lam ℓ₀ γ).elt (half_pos hτ)
  Sepsu := fun γ => (witSepsu τ ε ℓ₀ γ).elt hτ
  BSepsu := fun γ => (witBSepsu hτ hs0 hs2 ε σ lam ℓ₀ γ).elt (half_pos hτ)
  ww := fun γ => (witWw τ ε ℓ₀ γ).elt hτ
  BW := fun γ => (witBW hτ hs0 hs2 ε σ lam ℓ₀ γ).elt (half_pos hτ)
  Lw := fun γ => (witLw hτ ε t ℓ₀ γ).elt (half_pos hτ)
  BLw := fun γ => (witBLw hτ hs0 hs2 ε σ lam t ℓ₀ γ).elt (half_pos (half_pos hτ))
  LBW := fun γ => (witLBW hτ hs0 hs2 ε σ lam t ℓ₀ γ).elt (half_pos (half_pos hτ))
  DtwEl := fun γ j => (witDtwEl τ ε t ℓ₀ γ j).elt hτ
  DtBW := fun γ j => (witDtBW hτ hs0 hs2 ε σ lam t ℓ₀ γ j).elt (half_pos hτ)
  Fw := fun γ j => (witFw hτ ε t ℓ₀ γ j).elt (half_pos hτ)
  BFw := fun γ j => (witBFw hτ hs0 hs2 ε σ lam t ℓ₀ γ j).elt (half_pos (half_pos hτ))
  vaLg := fun γ => (witVaLg hτ ε t ℓ₀ γ).elt (half_pos hτ)
  BvaLg := fun γ => (witBvaLg hτ hs0 hs2 ε σ lam t ℓ₀ γ).elt (half_pos (half_pos hτ))
  SepsBvaLg := fun γ => (witSepsBvaLg hτ hs0 hs2 ε σ lam t ℓ₀ γ).elt (half_pos (half_pos hτ))
  vaSepsLg := fun γ => (witVaSepsLg hτ ε t ℓ₀ γ).elt (half_pos hτ)
  BvaSepsLg := fun γ => (witBvaSepsLg hτ hs0 hs2 ε σ lam t ℓ₀ γ).elt (half_pos (half_pos hτ))
  Tout := fun β γ => (witTout hτ ε t ℓ₀ β γ).elt (half_pos hτ)
  ToutB := fun β γ => (witToutB hτ hs0 hs2 ε σ lam t ℓ₀ β γ).elt (half_pos (half_pos hτ))
  Tin := fun β γ => (witTin τ ε ℓ₀ β γ).elt hτ
  TinB := fun β γ => (witTinB hτ hs0 hs2 ε σ lam ℓ₀ β γ).elt (half_pos hτ)
  TBLw := fun β γ => (witTBLw hτ hs0 hs2 ε σ lam t ℓ₀ β γ).elt (half_pos (half_pos hτ))
  TBFw := fun β γ j => (witTBFw hτ hs0 hs2 ε σ lam t ℓ₀ β γ j).elt (half_pos (half_pos hτ))
  ulift := fun γ => (witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ).boxLift (half_pos hτ)
  -- ▸ H2, `ass:P08-R`(Rb)
  hmomf := fun k p _ => Packet.integrable_pow_mul_norm_fiberCoeff_elt hτ (witBase τ ℓ₀) k p
  hmeasf := fun k => Packet.aestronglyMeasurable_fiberCoeff_elt hτ (witBase τ ℓ₀) k
  hmomg := fun k p _ => Packet.integrable_pow_mul_norm_fiberCoeff_elt hτ (witG τ ε ℓ₀) k p
  hmeasg := fun k => Packet.aestronglyMeasurable_fiberCoeff_elt hτ (witG τ ε ℓ₀) k
  hmomLg := fun k p _ =>
    Packet.integrable_pow_mul_norm_fiberCoeff_elt (half_pos hτ) (witLg hτ ε t ℓ₀) k p
  hmeasLg := fun k =>
    Packet.aestronglyMeasurable_fiberCoeff_elt (half_pos hτ) (witLg hτ ε t ℓ₀) k
  hmomSepsLg := fun k p _ =>
    Packet.integrable_pow_mul_norm_fiberCoeff_elt (half_pos hτ) (witSepsLg hτ ε t ℓ₀) k p
  hmeasSepsLg := fun k =>
    Packet.aestronglyMeasurable_fiberCoeff_elt (half_pos hτ) (witSepsLg hτ ε t ℓ₀) k
  hE := summable_norm_fieldSymbol_witWdecay ℓ₀
  hrho := summable_rho_wit ℓ₀ σ lam s t
  hmemE := fun β _ k => Packet.memLp_energyFamily_elt hτ (witBase τ ℓ₀) σ lam s hs0 hs2 β k
  hsumE := fun β _ =>
    Packet.summable_fiberL2_energyFamily_elt hτ (witBase τ ℓ₀) σ lam s hs0 hs2 β
  hmemD := fun β _ k => Packet.memLp_dissipFamily_elt hτ (witBase τ ℓ₀) σ lam s hs0 hs2 β k
  hsumD := fun β _ =>
    Packet.summable_fiberL2_dissipFamily_elt hτ (witBase τ ℓ₀) σ lam s hs0 hs2 β
  -- ▸ H3, the naming equations
  hu := fun γ _ => Packet.coeFn_velMul hτ (witBase τ ℓ₀) γ
  hw := fun γ _ => Packet.coeFn_velMul hτ (witG τ ε ℓ₀) γ
  hvaLg := fun γ _ => Packet.coeFn_velMul (half_pos hτ) (witLg hτ ε t ℓ₀) γ
  hvaSepsLg := fun γ _ => Packet.coeFn_velMul (half_pos hτ) (witSepsLg hτ ε t ℓ₀) γ
  hg := Packet.coeFn_elt_eq_lift hτ (witG τ ε ℓ₀)
  hgB := fun γ _ => Packet.coeFn_elt_eq_lift (half_pos hτ) (witBW hτ hs0 hs2 ε σ lam ℓ₀ γ)
  hLg := by
    rw [fieldSymbol_witWdecay]
    exact Packet.coeFn_transport hτ (witG τ ε ℓ₀) t ℓ₀
  hLw := fun γ _ => by
    rw [fieldSymbol_witWdecay]
    exact Packet.coeFn_transport hτ (witWw τ ε ℓ₀ γ) t ℓ₀
  hLBWfield := fun γ _ => by
    rw [fieldSymbol_witWdecay]
    exact coeFn_witLBW hτ hs0 hs2 ℓ₀ γ
  hFw := fun γ _ j => by
    rw [fieldSymbol_witWdecay]
    exact Packet.coeFn_fieldMul hτ (witWw τ ε ℓ₀ (γ - Pi.single j 1)) t ℓ₀ j
  -- ▸ H1/H4, the multiplier relations
  hSepsfg := Packet.isMultCoeff_mulSymbol hτ (witBase τ ℓ₀) (witSepsSym ε)
    (hasTemperateGrowth_witSepsSym ε)
  hSepsLg := Packet.isMultCoeff_mulSymbol (half_pos hτ) (witLg hτ ε t ℓ₀) (witSepsSym ε)
    (hasTemperateGrowth_witSepsSym ε)
  hSepsu := fun γ _ => Packet.isMultCoeff_mulSymbol hτ (witUu τ ℓ₀ γ) (witSepsSym ε)
    (hasTemperateGrowth_witSepsSym ε)
  hSepsBvaLg := fun γ _ =>
    Packet.isMultCoeff_mulSymbol (half_pos (half_pos hτ))
      (witBvaLg hτ hs0 hs2 ε σ lam t ℓ₀ γ) (witSepsSym ε) (hasTemperateGrowth_witSepsSym ε)
  hSepsLeft := fun γ _ => isMultCoeff_witBSepsu hτ hs0 hs2 ℓ₀ γ
  hTout := fun β _ γ _ =>
    Packet.isMultCoeff_mulSymbol (half_pos hτ) (witVaLg hτ ε t ℓ₀ γ) (witSepsDerivSym ε β)
      (hasTemperateGrowth_witSepsDerivSym ε β)
  hTin := fun β _ γ _ =>
    Packet.isMultCoeff_mulSymbol hτ (witUu τ ℓ₀ γ) (witSepsDerivSym ε β)
      (hasTemperateGrowth_witSepsDerivSym ε β)
  hTBLw := fun β _ γ _ =>
    Packet.isMultCoeff_mulSymbol (half_pos (half_pos hτ))
      (witBLw hτ hs0 hs2 ε σ lam t ℓ₀ γ) (witSepsDerivSym ε β)
      (hasTemperateGrowth_witSepsDerivSym ε β)
  hTBFw := fun β _ γ _ j =>
    Packet.isMultCoeff_mulSymbol (half_pos (half_pos hτ))
      (witBFw hτ hs0 hs2 ε σ lam t ℓ₀ γ j) (witSepsDerivSym ε β)
      (hasTemperateGrowth_witSepsDerivSym ε β)
  -- ▸ the Sobolev–Gevrey weight, at `σ + 1`
  hBuu := fun γ _ =>
    Packet.isWeightCoeff_weight hτ (witUu τ ℓ₀ γ) (σ + 1) lam s hs0 hs2
  hBSepsu := fun γ _ =>
    Packet.isWeightCoeff_weight hτ (witSepsu τ ε ℓ₀ γ) (σ + 1) lam s hs0 hs2
  hBW := fun γ _ =>
    Packet.isWeightCoeff_weight hτ (witWw τ ε ℓ₀ γ) (σ + 1) lam s hs0 hs2
  hBLw := fun γ _ =>
    Packet.isWeightCoeff_weight (half_pos hτ) (witLw hτ ε t ℓ₀ γ) (σ + 1) lam s hs0 hs2
  hBFw := fun γ _ j =>
    Packet.isWeightCoeff_weight (half_pos hτ) (witFw hτ ε t ℓ₀ γ j) (σ + 1) lam s hs0 hs2
  hBvaLg := fun γ _ =>
    Packet.isWeightCoeff_weight (half_pos hτ) (witVaLg hτ ε t ℓ₀ γ) (σ + 1) lam s hs0 hs2
  hBvaSepsLg := fun γ _ =>
    Packet.isWeightCoeff_weight (half_pos hτ) (witVaSepsLg hτ ε t ℓ₀ γ) (σ + 1) lam s hs0 hs2
  hToutB := fun β _ γ _ =>
    Packet.isWeightCoeff_weight (half_pos hτ) (witTout hτ ε t ℓ₀ β γ) (σ + 1) lam s hs0 hs2
  hTinB := fun β _ γ _ =>
    Packet.isWeightCoeff_weight hτ (witTin τ ε ℓ₀ β γ) (σ + 1) lam s hs0 hs2
  -- ▸ H5, `ass:P08-S`
  hregBuu := fun γ _ =>
    Packet.profileSliceRegular_elt (half_pos hτ) (witBuu hτ hs0 hs2 σ lam ℓ₀ γ)
  hregSepsu := fun γ _ => Packet.profileSliceRegular_elt hτ (witSepsu τ ε ℓ₀ γ)
  hregBSepsu := fun γ _ =>
    Packet.profileSliceRegular_elt (half_pos hτ) (witBSepsu hτ hs0 hs2 ε σ lam ℓ₀ γ)
  hregww := fun γ _ => Packet.profileSliceRegular_elt hτ (witWw τ ε ℓ₀ γ)
  hregBW := fun γ _ =>
    Packet.profileSliceRegular_elt (half_pos hτ) (witBW hτ hs0 hs2 ε σ lam ℓ₀ γ)
  hregLw := fun γ _ => Packet.profileSliceRegular_elt (half_pos hτ) (witLw hτ ε t ℓ₀ γ)
  hregBLw := fun γ _ =>
    Packet.profileSliceRegular_elt (half_pos (half_pos hτ))
      (witBLw hτ hs0 hs2 ε σ lam t ℓ₀ γ)
  hregLBW := fun γ _ =>
    Packet.profileSliceRegular_elt (half_pos (half_pos hτ))
      (witLBW hτ hs0 hs2 ε σ lam t ℓ₀ γ)
  hregDtwEl := fun γ _ j => Packet.profileSliceRegular_elt hτ (witDtwEl τ ε t ℓ₀ γ j)
  hregDtBW := fun γ _ j =>
    Packet.profileSliceRegular_elt (half_pos hτ) (witDtBW hτ hs0 hs2 ε σ lam t ℓ₀ γ j)
  hregFw := fun γ _ j => Packet.profileSliceRegular_elt (half_pos hτ) (witFw hτ ε t ℓ₀ γ j)
  hregBFw := fun γ _ j =>
    Packet.profileSliceRegular_elt (half_pos (half_pos hτ))
      (witBFw hτ hs0 hs2 ε σ lam t ℓ₀ γ j)
  hregvaLg := fun γ _ => Packet.profileSliceRegular_elt (half_pos hτ) (witVaLg hτ ε t ℓ₀ γ)
  hregBvaLg := fun γ _ =>
    Packet.profileSliceRegular_elt (half_pos (half_pos hτ))
      (witBvaLg hτ hs0 hs2 ε σ lam t ℓ₀ γ)
  hregSepsBvaLg := fun γ _ =>
    Packet.profileSliceRegular_elt (half_pos (half_pos hτ))
      (witSepsBvaLg hτ hs0 hs2 ε σ lam t ℓ₀ γ)
  hregvaSepsLg := fun γ _ =>
    Packet.profileSliceRegular_elt (half_pos hτ) (witVaSepsLg hτ ε t ℓ₀ γ)
  hregBvaSepsLg := fun γ _ =>
    Packet.profileSliceRegular_elt (half_pos (half_pos hτ))
      (witBvaSepsLg hτ hs0 hs2 ε σ lam t ℓ₀ γ)
  hregTout := fun β _ γ _ =>
    Packet.profileSliceRegular_elt (half_pos hτ) (witTout hτ ε t ℓ₀ β γ)
  hregToutB := fun β _ γ _ =>
    Packet.profileSliceRegular_elt (half_pos (half_pos hτ))
      (witToutB hτ hs0 hs2 ε σ lam t ℓ₀ β γ)
  hregTin := fun β _ γ _ => Packet.profileSliceRegular_elt hτ (witTin τ ε ℓ₀ β γ)
  hregTinB := fun β _ γ _ =>
    Packet.profileSliceRegular_elt (half_pos hτ) (witTinB hτ hs0 hs2 ε σ lam ℓ₀ β γ)
  hregTBLw := fun β _ γ _ =>
    Packet.profileSliceRegular_elt (half_pos (half_pos hτ))
      (witTBLw hτ hs0 hs2 ε σ lam t ℓ₀ β γ)
  hregTBFw := fun β _ γ _ j =>
    Packet.profileSliceRegular_elt (half_pos (half_pos hτ))
      (witTBFw hτ hs0 hs2 ε σ lam t ℓ₀ β γ j)
  -- ▸ measurability of the mixed coefficients
  hmeasu := fun γ _ k => Packet.measurable_srcCoeffIntegral_elt hτ (witUu τ ℓ₀ γ) k
  hmeasw := fun γ _ k => Packet.measurable_srcCoeffIntegral_elt hτ (witWw τ ε ℓ₀ γ) k
  -- ▸ H6, the `𝒟ₜ` bundle
  hGsmooth := Packet.contDiff_one_dtLift_lift hτ (witG τ ε ℓ₀)
  hDt := fun j y v => Packet.dtLiftFam_eq_shiftedVelocityDeriv hτ (witG τ ε ℓ₀) t j y v
  hDtwLift := fun γ _ j y v => dtLiftFam_witWw hτ ℓ₀ γ j y v
  hDtBLift := fun γ _ j y v =>
    Packet.dtLiftFam_eq_shiftedVelocityDeriv (half_pos hτ)
      (witBW hτ hs0 hs2 ε σ lam ℓ₀ γ) t j y v
  hDtg := fun j => by
    have h := Packet.coeFn_elt_eq_lift hτ ((witG τ ε ℓ₀).dt t j)
    rwa [Packet.lift_dt] at h
  hDtwEl := fun γ _ j => by
    have h := Packet.coeFn_elt_eq_lift hτ ((witWw τ ε ℓ₀ γ).dt t j)
    rwa [Packet.lift_dt] at h
  hDtBW := fun γ _ j => by
    have h := Packet.coeFn_elt_eq_lift (half_pos hτ)
      ((witBW hτ hs0 hs2 ε σ lam ℓ₀ γ).dt t j)
    rwa [Packet.lift_dt] at h
  hbridgew := fun γ _ => Packet.dtBridgeRegular_velMul_lift hτ (witG τ ε ℓ₀) γ
  hbridgeB := fun γ _ =>
    Packet.dtBridgeRegular_lift (half_pos hτ) (witBW hτ hs0 hs2 ε σ lam ℓ₀ γ)
  -- ▸ `def:P08-field` and the `E = F` identification
  hFpull := fun z v j => rfl
  hEfield := fun x j => by
    rw [fieldSymbol_witWdecay]
    exact ofReal_witEfield ℓ₀ x j
  hEdiff := fun j => differentiable_witEfield ℓ₀ j
  -- ▸ H7, H8, H10
  hBw := fun γ _ => descend_boxLift_witUliftPacket hτ hs0 hs2 ℓ₀ γ
  hLBw := fun γ _ => descend_skewIntegrand_witUlift hτ hs0 hs2 ℓ₀ γ
  hulift := fun γ _ =>
    Packet.contDiff_boxLift (half_pos hτ) (witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ)
  hFsmooth := contDiff_witFdrift t ℓ₀
  hper := fun γ _ =>
    Packet.zPeriodicLift_boxLift (half_pos hτ) (witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ)
  hdecay := fun γ _ =>
    vDecayFlux_packet (half_pos hτ) (witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ) t ℓ₀
  hIBP := fun γ _ =>
    shiftedDivIBP_packet hd (half_pos hτ) (witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ) t ℓ₀
  htransport := fun γ _ =>
    liftL2Transport_of_isBoxLift hd
      (Packet.isBoxLift_boxLift (half_pos hτ) (witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ))
      (isBoxLift_skewIntegrand_witUlift hτ hs0 hs2 ℓ₀ γ)
  hureal := fun γ _ =>
    Packet.ae_im_boxLift_eq_zero (half_pos hτ)
      (witUliftPacket_Real hτ hs0 hs2 ε σ lam ℓ₀ γ)
  hdescendI := fun γ _ => descend_const_mul Complex.I _
  htransportI := fun γ _ =>
    liftL2Transport_const_mul_of_isBoxLift hd Complex.I
      (Packet.isBoxLift_boxLift (half_pos hτ) (witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ))
      (isBoxLift_skewIntegrand_witUlift hτ hs0 hs2 ℓ₀ γ)

/-! ## V60 — `prop:P08-decomp` at the datum -/

/-- **`prop:P08-decomp` at an exhibited datum.**  The four-term decomposition of `𝒯_α` is no
longer a statement about a hypothetical profile. -/
theorem witness_decomposition (d m : ℕ) {ε σ lam s t τ : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (hs0 : 0 ≤ s) (hs2 : s < 2) (ℓ₀ : Fin d → ℤ) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d m) :
    letI D : MainData d m ε σ lam s t := witnessMainData d m hd hτ hs0 hs2 ℓ₀
    calT (D.Buu α) (D.BvaSepsLg α)
      = calC (D.BW α) (D.BLw α) (D.LBW α) - calV α (D.BW α) (D.BFw α)
        - calSin α (fun β => D.TinB β (α - β)) (D.BvaLg α)
        + calSout α (D.Buu α) (fun β => D.ToutB β (α - β)) :=
  MainData.decomposition_eq _ hα

/-! ## V61 — `thm:P08-main` at the datum -/

/-- **`thm:P08-main` at an exhibited datum.**  This is the declaration that makes "P08's headline
is proved" say something: `nonlinear_commutator_estimate` is no longer conditional on a bundle
nothing satisfies.

The two parameter ranges meet cleanly: the witness lives on `0 ≤ s < 2` and the estimate wants
`0 < s < 1`, which is strictly inside it, so the composition is **not** vacuous.

`hCW` is an honest largeness condition on the potential's constant relative to the single field
mode `ℓ₀`, and it is satisfiable: `ℓ₀` is fixed and `C_W` is free. -/
theorem witness_main_estimate (d m : ℕ) {ε σ lam s C_W γW t τ : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (hε : 0 < ε) (hs0 : 0 < s) (hs1 : s < 1) (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ)
    (hlam : 0 ≤ lam) (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (ht : 0 ≤ t) (ℓ₀ : Fin d → ℤ)
    (hCW : 1 ≤ C_W * latticeNorm ℓ₀ ^ (-(1 + γW))) :
    letI D : MainData d m ε σ lam s t :=
      witnessMainData d m hd hτ hs0.le (by linarith) ℓ₀
    ennStreamNormA σ lam s t D.rho ≠ ⊤
      ∧ (∀ α ∈ multiIndexLeDeg d m,
          ennMixedL2 (ennGevreyMajorant (σ + 1) lam s
            (srcCoeffIntegral d d (D.ww α))) ≠ ⊤)
      ∧ (∀ α ∈ multiIndexLeDeg d m,
          ennMixedL2 (ennGevreyMajorant (σ + 1 + s / 2) lam s
            (srcCoeffIntegral d d (D.ww α))) ≠ ⊤)
      ∧ (2 * Real.pi) ^ d
            * ‖∑ α ∈ multiIndexLeDeg d m, calT (D.Buu α) (D.BvaSepsLg α)‖
        ≤ Csharp d m s σ C_W * jbr t ^ 2 * streamNormA σ lam s t D.rho
              * Fsq m σ lam s D.f
            + Cflat d m s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ)))
              * streamNormA σ lam s t D.rho * Dfun m σ lam s D.f :=
  nonlinear_commutator_estimate hε hs0 hs1 hσq hlam hC_W hγW ht packetCFourier_of_shear _
    (fun l hl => norm_witWdecay_le ℓ₀ C_W γW hC_W hCW l hl)
    (fun l => witWdecay_im ℓ₀ l) (fun l => witWdecay_neg ℓ₀ l)

/-! ## V62 — the nondegeneracy, which is what makes V59 mean anything -/

/-- **The datum is nondegenerate.**

`witnessMainData` inhabits `Nonlinear.MainData`; so does the all-zero datum, so the inhabitation
on its own closes nothing.  This theorem is what turns it into a result: every named object the
decomposition pairs is nonzero, both operators of `eq:P08-decomp` act nontrivially, and — the
clause that answers the reason a `lam = 0` witness would have been declined —

`D.BLw α ≠ D.LBW α`, i.e. **`[B, L] w_α ≠ 0`: the commutator is not structurally forced to zero.**

Every clause is read at the mode `2ℓ₀`, where the transport's two field modes split and exactly
one survives (`Witness/Nondegeneracy.lean`), except `B w_α ≠ w_α` which is read at `ℓ₀` — the
smallest mode at which the Sobolev–Gevrey weight exceeds `1` for every `lam ≥ 0`.

**Regime, and where each hypothesis is spent.**  `0 < d`, `0 < τ`, `0 ≤ s < 2` are the datum's own
(`witnessMainData`).  `ℓ₀ ≠ 0` isolates the field mode and makes `𝒱`'s component nonzero;
`ε ≠ 0` is exactly what makes `S_ε` move `L g` (at `ε = 0` the symbol is `1`) **and** what makes
`∂^β_η σ_ε` not vanish identically in the `𝒮ⁱⁿ` clause; `0 < σ + 1` and `0 ≤ lam` are what make the
weight strictly increasing in the mixed bracket, hence separate the two readings in the commutator
clause.  `m`, `t` and `α` are **arbitrary** — `t` in particular, of either sign and any size, so
nothing here drops to the trivial time.

The last conjunct is the `𝒮ⁱⁿ` clause, over `calSin`'s own index set: **the `𝒮ⁱⁿ` term of
`eq:P08-decomp` has content**.  `witTinB_elt_ne_zero` proves it at *every* `β` and `γ`, `β = 0`
included, so the restriction to `(Iic α).erase 0` is the blueprint's and not the proof's.

⚠️ One clause of the approved blueprint's V62 is **not** here and is not to be inferred:
`calC ≠ 0` (register `MATH-P08-witness-calC-nonzero`, refused and filed).  The module docstring
says why.

The blueprint's V62 also carries `hα : α ∈ multiIndexLeDeg d m`; it is dropped here because every
clause holds at **every** multi-index, which is strictly stronger. -/
theorem witness_nondegenerate (d m : ℕ) {ε σ lam s t τ : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (hs0 : 0 ≤ s) (hs2 : s < 2) {ℓ₀ : Fin d → ℤ} (hℓ₀ : ℓ₀ ≠ 0) (hε : ε ≠ 0)
    (hσ : 0 < σ + 1) (hlam : 0 ≤ lam) (α : Fin d → ℕ) :
    letI D : MainData d m ε σ lam s t := witnessMainData d m hd hτ hs0 hs2 ℓ₀
    D.f ≠ 0 ∧ D.g ≠ 0 ∧ D.Lg ≠ 0 ∧ D.BW α ≠ 0 ∧ D.BvaSepsLg α ≠ 0 ∧ D.LBW α ≠ 0
      ∧ D.BW α ≠ D.ww α
      ∧ D.SepsLg ≠ D.Lg
      ∧ D.BLw α ≠ D.LBW α
      ∧ (∃ j, D.BFw α j ≠ 0)
      ∧ (∀ β ∈ (Finset.Iic α).erase (fun _ => 0), D.TinB β (α - β) ≠ 0) :=
  ⟨witBase_elt_ne_zero hτ ℓ₀, witG_elt_ne_zero hτ ε ℓ₀,
    witLg_elt_ne_zero hτ ε t hℓ₀,
    witBW_elt_ne_zero hτ hs0 hs2 ε σ lam ℓ₀ α,
    witBvaSepsLg_elt_ne_zero hτ hs0 hs2 ε σ lam t hℓ₀ α,
    witLBW_elt_ne_zero hτ hs0 hs2 ε hσ hlam t hℓ₀ α,
    witBW_elt_ne_witWw_elt hτ hs0 hs2 ε hσ hlam hℓ₀ α,
    witSepsLg_elt_ne_witLg_elt hτ hε t hℓ₀,
    witBLw_elt_ne_witLBW_elt hτ hs0 hs2 ε hσ hlam t hℓ₀ α,
    exists_witBFw_elt_ne_zero hτ hs0 hs2 ε σ lam t hℓ₀ α,
    fun β _ => witTinB_elt_ne_zero hτ hs0 hs2 hε σ lam ℓ₀ β (α - β)⟩

/-! ## V63 — the register-facing corollary -/

/-- **A nondegenerate datum exists.**

The `∃`-form exists only so that `MATH-P08-decomp-nonvacuity` has one name to point at; the
`def`-form `witnessMainData` together with `witness_nondegenerate` is the deliverable, because an
existential over a hundred fields cannot be inspected.

The mode is `ℓ₀ = e₀` and the Gaussian width is `τ = 1`; both are arbitrary in
`witness_nondegenerate` and are fixed here only to close the existential.  `0 < d` is what makes
`e₀` exist — and it is independently necessary for the datum
(`RegularizedVP.fundamentalDomain` is empty at `d = 0`).

The blueprint's V63 also carries `hm : 0 < m` and `hε : ε ≠ 0`; neither is used, because the two
clauses stated here are the two that do not mention `S_ε` and hold at every multi-index. -/
theorem exists_mainData_nondegenerate (d m : ℕ) (ε σ lam s t : ℝ) (hd : 0 < d) (hs0 : 0 ≤ s)
    (hs2 : s < 2) (hσ : 0 < σ + 1) (hlam : 0 ≤ lam) :
    ∃ D : MainData d m ε σ lam s t, ∀ α ∈ multiIndexLeDeg d m,
      D.BW α ≠ 0 ∧ D.BLw α ≠ D.LBW α := by
  have hone : (0 : ℝ) < 1 := one_pos
  set ℓ₀ : Fin d → ℤ := Pi.single (⟨0, hd⟩ : Fin d) 1 with hℓ₀def
  have hℓ₀ : ℓ₀ ≠ 0 := by
    intro hcon
    have h := congrFun hcon (⟨0, hd⟩ : Fin d)
    rw [hℓ₀def, Pi.single_eq_same] at h
    exact one_ne_zero h
  refine ⟨witnessMainData d m hd hone hs0 hs2 ℓ₀, fun α _ => ⟨?_, ?_⟩⟩
  · exact witBW_elt_ne_zero hone hs0 hs2 ε σ lam _ α
  · exact witBLw_elt_ne_witLBW_elt hone hs0 hs2 ε hσ hlam t hℓ₀ α

end

end LandauDamping.Nonlinear.Witness
