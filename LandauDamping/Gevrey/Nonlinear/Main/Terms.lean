import Mathlib
import LandauDamping.Gevrey.Nonlinear.Main.Data
import LandauDamping.Gevrey.Nonlinear.Main.Moment
import LandauDamping.Gevrey.Nonlinear.Main.Mismatch.Sums

/-!
# P08 slice 11e (second half) — the four terms of `prop:P08-decomp` at one datum

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, §8.5.

`MainData` (`Main/Data.lean`) bundles the hypotheses.  This module spends them: for each
multi-index `α` of degree `≤ m` it produces `prop:P08-decomp`'s identity and the four bounds
`cor:P08-maincomm`, `lem:P08-V` and `lem:P08-S` give for its four terms, all at the *same* data.
`Main.lean` then does nothing but arithmetic.

## What each theorem here is

* `MainData.decomposition_eq` — `prop:P08-decomp` (`eq:P08-decomp`) at the bundle.  This is where
  `decomposition_composed` fires, so the composition of the five steps stays **compiler-checked**;
  taking the identity as a hypothesis instead (gate G74-B branch B) would leave `𝒞`, `𝒱`, `𝒮ⁱⁿ`,
  `𝒮ᵒᵘᵗ` unconstrained complex numbers and make `thm:P08-main` satisfiable by junk.
* `MainData.vaLg_step` — `eq:P08-vaLg` (item 71) at every `γ`, which `lem:P08-S` consumes at
  `γ = α` (for `𝒮ⁱⁿ`) and at `γ = α − β` (for `𝒮ᵒᵘᵗ`).
* `MainData.abs_C_le` — `cor:P08-maincomm` (`eq:P08-maincomm`) at `w_α`, with H6 discharged.
* `MainData.abs_V_le'`, `MainData.abs_Sin_le'`, `MainData.abs_Sout_le'` — `lem:P08-V` and the two
  halves of `lem:P08-S`, at the bundle.

## Two instantiations that are easy to get wrong

**`σ := σ + 1`.**  `abs_inner_commutator_le` weights at `σ + 1`, `decomposition_composed` at a free
`σ`.  `MainData`'s `IsWeightCoeff` fields are all at `σ + 1`, so item 69 is instantiated one step
up; at `σ` the two `B w_α` would be different objects and the mismatch would surface only at the
last step.

**`E := fieldSymbol W ρ`.**  Item 69's coefficient field and item 66's are then literally the same
term, so `hLw`/`hLBWfield` serve both.  The remaining half of the identification — that item 69's
*drift* field `F` is the same field — is `MainData`'s `hFpull`/`hEfield`; see `Main/Data.lean`.

## Regime

`ass:P08-params` (`0 < s < 1`, `q ≤ σ`, `0 ≤ λ`), `ass:P08-W` (`0 < C_W`, `1 ≤ γ_W`, the mode
bound), `0 < ε`, `0 ≤ t`, and the bundle.  Every bound carries `(2π)^d` on the left, inherited from
`plancherel_inner_sourceNormalized`: the repository's pairing is mass-one-torus while the source's
is source-normalized.  **No `LDParameters`.**

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `prop:P08-decomp`, `cor:P08-maincomm`,
`lem:P08-V`, `lem:P08-S`, `eq:P08-vaLg`.
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier FieldTrace MultiIndex Geometry CoordSobolev RegularizedVP
open GaussianSymbol
open LandauDamping.Background SchwartzMap
open scoped ComplexConjugate ContDiff ENNReal SchwartzMap

noncomputable section

variable {d m : ℕ} {ε σ lam s t : ℝ}

namespace MainData

/-! ## `prop:P08-decomp` at the bundle -/

set_option maxHeartbeats 1000000 in
-- `decomposition_composed` has sixty-six explicit hypotheses, every one supplied here by a named
-- argument whose elaboration re-checks the same `CylinderL2 d d` and `multiIndexLeDeg d m` types;
-- the single application exceeds the default budget on this machine.  Splitting the call would
-- not help — the cost is in one unification problem, not in the surrounding tactic block.
/-- **Item 74.5 — `prop:P08-decomp` (`eq:P08-decomp`) at the packet's data.**

    𝒯_α = 𝒞_α − 𝒱_α − 𝒮ⁱⁿ_α + 𝒮ᵒᵘᵗ_α ,

by `decomposition_composed` at `σ := σ + 1`, `E := fieldSymbol W ρ`, `F := Fdrift`, with
`hdivfree` supplied by `MainData.divfree` (the H9 discharge).

Every other hypothesis is a field of `MainData`, read at the right index: `Finset.Iic α`-indexed
hypotheses come from the `multiIndexLeDeg`-indexed fields through
`mem_multiIndexLeDeg_of_mem_Iic`, and the two-index symbol families are read at `(β, α − β)`.

Regime: every `α` of degree `≤ m`; the identity is pure algebra and needs no sign condition on
`t`. -/
theorem decomposition_eq (D : MainData d m ε σ lam s t) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d m) :
    calT (D.Buu α) (D.BvaSepsLg α)
      = calC (D.BW α) (D.BLw α) (D.LBW α) - calV α (D.BW α) (D.BFw α)
        - calSin α (fun β => D.TinB β (α - β)) (D.BvaLg α)
        + calSout α (D.Buu α) (fun β => D.ToutB β (α - β)) := by
  classical
  have hαm : (∑ j, α j) ≤ m := mem_multiIndexLeDeg.mp hα
  exact decomposition_composed (m := m) (ε := ε) (σ := σ + 1) (lam := lam) (s := s) (t := t)
    (α := α) (hα := hαm)
    (f := D.f) (g := D.g) (Lg := D.Lg) (SepsLg := D.SepsLg)
    (vaSepsLg := D.vaSepsLg α) (BvaSepsLg := D.BvaSepsLg α)
    (vaLg := D.vaLg) (Tout := fun β => D.Tout β (α - β))
    (ToutB := fun β => D.ToutB β (α - β))
    (Sepsuα := D.Sepsu α) (Buα := D.Buu α) (BSepsuα := D.BSepsu α)
    (uu := D.uu) (ww := D.ww) (Tin := fun β => D.Tin β (α - β))
    (TinB := fun β => D.TinB β (α - β))
    (Lwα := D.Lw α) (BvaLg := D.BvaLg α) (BLwα := D.BLw α) (SepsBvaLg := D.SepsBvaLg α)
    (wj := fun j => D.ww (α - Pi.single j 1)) (Fw := D.Fw α) (Dtg := D.Dtg)
    (Dtwα := D.DtwEl α) (BFw := D.BFw α)
    (G := D.G) (E := fieldSymbol D.W D.rho) (Dt := D.Dt) (Dtw := D.DtwLift α)
    (Bwα := D.BW α) (LBwα := D.LBW α)
    (descend := D.descend) (ulift := D.ulift α) (F := D.Fdrift)
    (hvaSepsLg := D.hvaSepsLg α hα)
    (hvaLg := fun γ hγ => D.hvaLg γ (mem_multiIndexLeDeg_of_mem_Iic hα hγ))
    (hTout := fun β hβ => D.hTout β (mem_multiIndexLeDeg_of_mem_Iic hα hβ) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (hregvaSepsLg := D.hregvaSepsLg α hα)
    (hregTout := fun β hβ => D.hregTout β (mem_multiIndexLeDeg_of_mem_Iic hα hβ) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (hmomLg := fun k p hp => D.hmomLg k p (le_trans hp hαm)) (hmeasLg := D.hmeasLg)
    (hmomSepsLg := fun k p hp => D.hmomSepsLg k p (le_trans hp hαm))
    (hmeasSepsLg := D.hmeasSepsLg)
    (hSepsLg := D.hSepsLg) (hSepsuα := D.hSepsu α hα)
    (hu := fun γ hγ => D.hu γ (mem_multiIndexLeDeg_of_mem_Iic hα hγ))
    (hwα := D.hw α hα)
    (hTin := fun β hβ => D.hTin β
      (mem_multiIndexLeDeg_of_mem_Iic hα (Finset.mem_of_mem_erase hβ)) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (hregSepsuα := D.hregSepsu α hα) (hregwα := D.hregww α hα)
    (hregTin := fun β hβ => D.hregTin β
      (mem_multiIndexLeDeg_of_mem_Iic hα (Finset.mem_of_mem_erase hβ)) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (hmomf := fun k p hp => D.hmomf k p (le_trans hp hαm)) (hmeasf := D.hmeasf)
    (hmomg := fun k p hp => D.hmomg k p (le_trans hp hαm)) (hmeasg := D.hmeasg)
    (hSepsfg := D.hSepsfg)
    (hregBuα := D.hregBuu α hα) (hregBSepsuα := D.hregBSepsu α hα)
    (hregSepsBvaLg := D.hregSepsBvaLg α hα) (hregBvaLg := D.hregBvaLg α hα)
    (hSepsBvaLg := D.hSepsBvaLg α hα) (hSepsLeft := D.hSepsLeft α hα)
    (hGsmooth := D.hGsmooth) (hg := D.hg) (hDt := D.hDt) (hDtw := D.hDtwLift α hα)
    (hDtg := D.hDtg) (hDtwα := D.hDtwEl α hα)
    (hLg := D.hLg) (hLwα := D.hLw α hα) (hFw := D.hFw α hα)
    (hwj := fun j => D.hw (α - Pi.single j 1) (mem_multiIndexLeDeg_sub _ hα))
    (hBLwα := D.hBLw α hα) (hBFw := D.hBFw α hα)
    (hregLwα := D.hregLw α hα) (hregFw := D.hregFw α hα)
    (hregBLwα := D.hregBLw α hα) (hregBFw := D.hregBFw α hα)
    (hregvaLgα := D.hregvaLg α hα)
    (hBw := D.hBw α hα) (hLBw := D.hLBw α hα)
    (hulift := D.hulift α hα) (hF := D.hFsmooth) (hper := D.hper α hα)
    (hdivfree := D.divfree) (hdecay := D.hdecay α hα) (hIBP := D.hIBP α hα)
    (htransport := D.htransport α hα) (hureal := D.hureal α hα)
    (hdescendI := D.hdescendI α hα) (htransportI := D.htransportI α hα)
    (hBvaSepsLg := D.hBvaSepsLg α hα)
    (hToutB := fun β hβ => D.hToutB β (mem_multiIndexLeDeg_of_mem_Iic hα hβ) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (hregBvaSepsLg := D.hregBvaSepsLg α hα)
    (hregToutB := fun β hβ => D.hregToutB β (mem_multiIndexLeDeg_of_mem_Iic hα hβ) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (hBvaLg := D.hBvaLg α hα) (hBSepsuα := D.hBSepsu α hα) (hBwα := D.hBW α hα)
    (hTinB := fun β hβ => D.hTinB β
      (mem_multiIndexLeDeg_of_mem_Iic hα (Finset.mem_of_mem_erase hβ)) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (hregBwα := D.hregBW α hα)
    (hregTinB := fun β hβ => D.hregTinB β
      (mem_multiIndexLeDeg_of_mem_Iic hα (Finset.mem_of_mem_erase hβ)) (α - β)
      (mem_multiIndexLeDeg_sub β hα))

/-! ## `eq:P08-vaLg` at the bundle -/

/-- **`eq:P08-vaLg` (item 71) at every multi-index of degree `≤ m`.**

    B(v^γ L g) = B L w_γ − ∑_j γ_j B(𝓕_{ε,j} w_{γ−e_j}) .

`lem:P08-S` needs it twice with different indices — at `γ = α` for `𝒮ⁱⁿ` (the shared slot) and at
`γ = α − β` for `𝒮ᵒᵘᵗ` (the `β`-indexed slot) — which is exactly why `MainData` carries these
objects as families over `γ` rather than per-`α`. -/
theorem vaLg_step (D : MainData d m ε σ lam s t) {γ : Fin d → ℕ}
    (hγ : γ ∈ multiIndexLeDeg d m) :
    D.BvaLg γ = D.BLw γ - ∑ j : Fin d, (γ j : ℂ) • D.BFw γ j :=
  B_velocityMul_Lg_eq (σ := σ + 1) (lam := lam) (s := s) γ t D.g D.Lg (D.vaLg γ) (D.Lw γ)
    (D.BvaLg γ) (D.BLw γ) (fun j => D.ww (γ - Pi.single j 1)) (D.Fw γ) D.Dtg (D.DtwEl γ)
    (D.BFw γ) D.G (fieldSymbol D.W D.rho) D.Dt (D.DtwLift γ)
    D.hGsmooth D.hg D.hDt (D.hDtwLift γ hγ) D.hDtg (D.hDtwEl γ hγ) D.hLg (D.hLw γ hγ)
    (D.hvaLg γ hγ) (D.hFw γ hγ)
    (fun j => D.hw (γ - Pi.single j 1) (mem_multiIndexLeDeg_sub _ hγ))
    (D.hBvaLg γ hγ) (D.hBLw γ hγ) (D.hBFw γ hγ)
    (D.hregvaLg γ hγ) (D.hregLw γ hγ) (D.hregFw γ hγ)
    (D.hregBvaLg γ hγ) (D.hregBLw γ hγ) (D.hregBFw γ hγ)

/-! ## The two carrier bounds `lem:P08-vSeps-norm` supplies at `w_α` -/

/-- `‖B ŵ_α‖ ≤ Γ_m·𝖤(t)`, with the two finiteness clauses, at the bundle: item 37 through
`weightMul_srcCoeffIntegral_eq_energyFamily`. -/
theorem memLp_summable_mixedL2_ww_E (D : MainData d m ε σ lam s t) (hε : 0 < ε)
    {γ : Fin d → ℕ} (hγ : γ ∈ multiIndexLeDeg d m) :
    (∀ k, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s)
        (srcCoeffIntegral d d (D.ww γ)) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (Summable fun k => fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
          (srcCoeffIntegral d d (D.ww γ))) k ^ 2)
      ∧ mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
          (srcCoeffIntegral d d (D.ww γ)))
        ≤ GammaConst d m * Efun m σ lam s D.f :=
  memLp_summable_and_mixedL2_weightMul_le_GammaConst_Efun hε γ (mem_multiIndexLeDeg.mp hγ)
    σ lam s D.f D.g (D.ww γ) D.hmomf D.hmeasf D.hmomg D.hmeasg D.seps_fibre D.hmemE D.hsumE
    (D.hw γ hγ)

/-- The `⟨∇⟩^{s/2}` twin: `‖B_{σ+1+s/2} ŵ_α‖ ≤ Γ_m·𝖣₁(t)`, with its finiteness clauses. -/
theorem memLp_summable_mixedL2_ww_D (D : MainData d m ε σ lam s t) (hε : 0 < ε)
    {γ : Fin d → ℕ} (hγ : γ ∈ multiIndexLeDeg d m) :
    (∀ k, MemLp (weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s)
        (srcCoeffIntegral d d (D.ww γ)) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (Summable fun k => fiberL2 (weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s)
          (srcCoeffIntegral d d (D.ww γ))) k ^ 2)
      ∧ mixedL2 (weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s)
          (srcCoeffIntegral d d (D.ww γ)))
        ≤ GammaConst d m * Dfun1 m σ lam s D.f :=
  memLp_summable_and_mixedL2_weightMul_le_GammaConst_Dfun1 hε γ (mem_multiIndexLeDeg.mp hγ)
    σ lam s D.f D.g (D.ww γ) D.hmomf D.hmeasf D.hmomg D.hmeasg D.seps_fibre D.hmemD D.hsumD
    (D.hw γ hγ)

/-! ## `cor:P08-maincomm` at the bundle -/

/-- **Item 74.6 — `cor:P08-maincomm` (`eq:P08-maincomm`) at the packet's data.**

    (2π)^d|𝒞_α| ≤ M₁⟨t⟩²‖Aρ_ε(t)‖‖B ŵ_α‖² + M₂λ⟨t⟩^{2−κ}‖Aρ_ε(t)‖‖⟨·⟩^{s/2}B ŵ_α‖² ,

with the three finiteness clauses in **conclusion** position, as item 66 states them.

`calC Bwα BLwα LBwα = ⟪B w_α, B L w_α − L B w_α⟫` unfolds by `inner_sub_right` into exactly item
66's difference of pairings, which is what `eq:P08-Cdef`'s deliberate spelling was for.

The two `IsDtCoeff` hypotheses item 66 needs are **produced**, not carried: `isDtCoeff_ww` and
`isDtCoeff_BW` are the H6 discharge (`isDtCoeff_of_shiftedVelocityDeriv`). -/
theorem abs_C_le (D : MainData d m ε σ lam s t) {C_W γW : ℝ} (hε : 0 < ε)
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (ht : 0 ≤ t)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖D.W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d m) :
    ennStreamNormA σ lam s t D.rho ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1) lam s (srcCoeffIntegral d d (D.ww α))) ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1 + s / 2) lam s
          (srcCoeffIntegral d d (D.ww α))) ≠ ⊤
      ∧ (2 * Real.pi) ^ d * ‖calC (D.BW α) (D.BLw α) (D.LBW α)‖
        ≤ M1 d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t D.rho
              * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                  (srcCoeffIntegral d d (D.ww α))) ^ 2
            + M2 d s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ)))
              * streamNormA σ lam s t D.rho
              * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s)
                  (srcCoeffIntegral d d (D.ww α))) ^ 2 := by
  obtain ⟨hmemB, hsumB, -⟩ := D.memLp_summable_mixedL2_ww_E hε hα
  obtain ⟨hmemD, hsumD, -⟩ := D.memLp_summable_mixedL2_ww_D hε hα
  obtain ⟨hA, hB, hDtop, hbd⟩ :=
    abs_inner_commutator_le hσq hs0 hs1 hlam hC_W hγW S t ht D.W D.rho hW
      (D.ww α) (D.BW α) (D.DtwEl α) (D.DtBW α) (D.BLw α) (D.LBW α) (D.Lw α) D.hE
      (D.hregDtwEl α hα) (D.hregDtBW α hα) (D.isDtCoeff_ww hα) (D.isDtCoeff_BW hα)
      (D.hBW α hα) (D.hregww α hα) (D.hregBW α hα) (D.hregBLw α hα) (D.hregLBW α hα)
      (D.hLw α hα) (D.hLBWfield α hα) (D.hBLw α hα) (D.hmeasw α hα) D.hrho
      hmemB hsumB hmemD hsumD
  refine ⟨hA, hB, hDtop, ?_⟩
  rwa [calC, inner_sub_right]

/-! ## `lem:P08-V` at the bundle -/

/-- **`lem:P08-V` (`eq:P08-V`) at the packet's data**, item 72 with every hypothesis read off
`MainData`.  `w_{α−e_j}` is `ww (α - Pi.single j 1)`, and truncated `ℕ` subtraction needs no case
split: `α − e_j` stays of degree `≤ m` at every `j`. -/
theorem abs_V_le' (D : MainData d m ε σ lam s t) {C_W γW : ℝ} (hε : 0 < ε)
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (ht : 0 ≤ t)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖D.W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d m) :
    (2 * Real.pi) ^ d * ‖calV α (D.BW α) (D.BFw α)‖
      ≤ (∑ j, α j : ℝ) * Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t
          * streamNormA σ lam s t D.rho * Efun m σ lam s D.f ^ 2 :=
  abs_V_le hε hσq hs0 hs1 hlam hC_W hγW S t ht D.W D.rho hW D.hE D.hrho α
    (mem_multiIndexLeDeg.mp hα) D.f D.g (D.ww α) (D.BW α)
    (fun j => D.ww (α - Pi.single j 1)) (D.Fw α) (D.BFw α)
    D.hmomf D.hmeasf D.hmomg D.hmeasg D.seps_fibre D.hmemE D.hsumE
    (D.hw α hα) (fun j => D.hw (α - Pi.single j 1) (mem_multiIndexLeDeg_sub _ hα))
    (D.hFw α hα) (D.hBW α hα) (D.hBFw α hα)
    (fun j => D.hregww (α - Pi.single j 1) (mem_multiIndexLeDeg_sub _ hα))
    (D.hregBW α hα) (D.hregBFw α hα) (D.hmeasw α hα)
    (fun j => D.hmeasw (α - Pi.single j 1) (mem_multiIndexLeDeg_sub _ hα))

/-! ## `lem:P08-S` at the bundle -/

/-- **`lem:P08-S`, the `𝒮ⁱⁿ` half (`eq:P08-Sin`), at the packet's data**, item 73b.  `eq:P08-vaLg`
is spent on the **second** slot at `γ = α`, so its data is shared across `β` and the weight is
`(1 + |α|)`. -/
theorem abs_Sin_le' (D : MainData d m ε σ lam s t) {C_W γW : ℝ} (hε : 0 < ε)
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (ht : 0 ≤ t)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖D.W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d m) :
    (2 * Real.pi) ^ d * ‖calSin α (fun β => D.TinB β (α - β)) (D.BvaLg α)‖
      ≤ Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t ^ 2 * streamNormA σ lam s t D.rho
          * Efun m σ lam s D.f ^ 2
          * ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
              (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j) * (1 + (∑ j, α j : ℝ)) :=
  abs_Sin_le hε hσq hs0 hs1 hlam hC_W hγW S t ht D.W D.rho hW D.hE D.hrho α hα
    D.f D.g (D.ww α) (D.Lw α) (D.BLw α) (D.BvaLg α)
    D.uu D.Buu (fun β => D.Tin β (α - β)) (fun β => D.TinB β (α - β))
    (D.DtwEl α) (fun j => D.ww (α - Pi.single j 1)) (D.Fw α) (D.BFw α)
    D.hmomf D.hmeasf D.hmomg D.hmeasg D.seps_fibre D.hmemE D.hsumE
    (fun β _ => D.hu (α - β) (mem_multiIndexLeDeg_sub β hα)) (D.hw α hα)
    (fun j => D.hw (α - Pi.single j 1) (mem_multiIndexLeDeg_sub _ hα)) (D.hFw α hα)
    (D.hLw α hα)
    (fun β _ => D.hBuu (α - β) (mem_multiIndexLeDeg_sub β hα))
    (fun β hβ => D.hTin β
      (mem_multiIndexLeDeg_of_mem_Iic hα (Finset.mem_of_mem_erase hβ)) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (fun β hβ => D.hTinB β
      (mem_multiIndexLeDeg_of_mem_Iic hα (Finset.mem_of_mem_erase hβ)) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (D.isDtCoeff_ww hα) (D.hBLw α hα) (D.hBFw α hα) (D.vaLg_step hα)
    (fun β hβ => D.hregTinB β
      (mem_multiIndexLeDeg_of_mem_Iic hα (Finset.mem_of_mem_erase hβ)) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (D.hregDtwEl α hα) (D.hregBLw α hα)
    (fun j => D.hregww (α - Pi.single j 1) (mem_multiIndexLeDeg_sub _ hα))
    (D.hregBFw α hα)
    (fun β _ => D.hmeasu (α - β) (mem_multiIndexLeDeg_sub β hα)) (D.hmeasw α hα)
    (fun j => D.hmeasw (α - Pi.single j 1) (mem_multiIndexLeDeg_sub _ hα))

/-- **`lem:P08-S`, the `𝒮ᵒᵘᵗ` half (`eq:P08-Sout`), at the packet's data**, item 73a.  Here
`eq:P08-vaLg` is spent at `γ = α − β`, so the whole transport bundle is `β`-indexed and the weight
is `(1 + |α−β|)`.  That difference from `𝒮ⁱⁿ` is by design, not an accident of the proof. -/
theorem abs_Sout_le' (D : MainData d m ε σ lam s t) {C_W γW : ℝ} (hε : 0 < ε)
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (ht : 0 ≤ t)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖D.W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d m) :
    (2 * Real.pi) ^ d * ‖calSout α (D.Buu α) (fun β => D.ToutB β (α - β))‖
      ≤ Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t ^ 2 * streamNormA σ lam s t D.rho
          * Efun m σ lam s D.f ^ 2
          * ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
              (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j)
                * (1 + (∑ j, (α j - β j) : ℝ)) :=
  abs_Sout_le hε hσq hs0 hs1 hlam hC_W hγW S t ht D.W D.rho hW D.hE D.hrho α hα
    D.f D.g (D.uu α) (D.Buu α)
    (fun β => D.vaLg (α - β)) (fun β => D.Tout β (α - β)) (fun β => D.BvaLg (α - β))
    (fun β => D.ww (α - β)) (fun β => D.Lw (α - β)) (fun β => D.BLw (α - β))
    (fun β => D.TBLw β (α - β)) (fun β => D.ToutB β (α - β))
    (fun β => D.DtwEl (α - β)) (fun β j => D.ww ((α - β) - Pi.single j 1))
    (fun β => D.Fw (α - β)) (fun β => D.BFw (α - β)) (fun β => D.TBFw β (α - β))
    D.hmomf D.hmeasf D.hmomg D.hmeasg D.seps_fibre D.hmemE D.hsumE
    (D.hu α hα)
    (fun β _ => D.hw (α - β) (mem_multiIndexLeDeg_sub β hα))
    (fun β _ j => D.hw ((α - β) - Pi.single j 1)
      (mem_multiIndexLeDeg_sub _ (mem_multiIndexLeDeg_sub β hα)))
    (fun β _ => D.hFw (α - β) (mem_multiIndexLeDeg_sub β hα))
    (fun β _ => D.hLw (α - β) (mem_multiIndexLeDeg_sub β hα))
    (D.hBuu α hα)
    (fun β _ => D.isDtCoeff_ww (mem_multiIndexLeDeg_sub β hα))
    (fun β _ => D.hBLw (α - β) (mem_multiIndexLeDeg_sub β hα))
    (fun β _ => D.hBFw (α - β) (mem_multiIndexLeDeg_sub β hα))
    (fun β hβ => D.hTBLw β
      (mem_multiIndexLeDeg_of_mem_Iic hα (Finset.mem_of_mem_erase hβ)) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (fun β hβ => D.hTBFw β
      (mem_multiIndexLeDeg_of_mem_Iic hα (Finset.mem_of_mem_erase hβ)) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (fun β _ => D.vaLg_step (mem_multiIndexLeDeg_sub β hα))
    (fun β hβ => D.hTout β
      (mem_multiIndexLeDeg_of_mem_Iic hα (Finset.mem_of_mem_erase hβ)) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (fun β _ => D.hBvaLg (α - β) (mem_multiIndexLeDeg_sub β hα))
    (fun β hβ => D.hToutB β
      (mem_multiIndexLeDeg_of_mem_Iic hα (Finset.mem_of_mem_erase hβ)) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (D.hregBuu α hα)
    (fun β _ => D.hregDtwEl (α - β) (mem_multiIndexLeDeg_sub β hα))
    (fun β hβ => D.hregTBLw β
      (mem_multiIndexLeDeg_of_mem_Iic hα (Finset.mem_of_mem_erase hβ)) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (fun β _ j => D.hregww ((α - β) - Pi.single j 1)
      (mem_multiIndexLeDeg_sub _ (mem_multiIndexLeDeg_sub β hα)))
    (fun β hβ => D.hregTBFw β
      (mem_multiIndexLeDeg_of_mem_Iic hα (Finset.mem_of_mem_erase hβ)) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (fun β _ => D.hregBvaLg (α - β) (mem_multiIndexLeDeg_sub β hα))
    (fun β _ => D.hregBLw (α - β) (mem_multiIndexLeDeg_sub β hα))
    (fun β _ => D.hregBFw (α - β) (mem_multiIndexLeDeg_sub β hα))
    (fun β hβ => D.hregToutB β
      (mem_multiIndexLeDeg_of_mem_Iic hα (Finset.mem_of_mem_erase hβ)) (α - β)
      (mem_multiIndexLeDeg_sub β hα))
    (fun k => D.hmeasu α hα k)
    (fun β _ => D.hmeasw (α - β) (mem_multiIndexLeDeg_sub β hα))
    (fun β _ j k => D.hmeasw ((α - β) - Pi.single j 1)
      (mem_multiIndexLeDeg_sub _ (mem_multiIndexLeDeg_sub β hα)) k)

end MainData

end

end LandauDamping.Nonlinear
