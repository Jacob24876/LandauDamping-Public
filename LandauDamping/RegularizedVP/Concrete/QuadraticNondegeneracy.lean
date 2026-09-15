import LandauDamping.RegularizedVP.Concrete.Quadratic
import LandauDamping.RegularizedVP.Concrete.Nondegeneracy

/-!
# The quadratic bundle's field does not vanish

Register entry `MATH-P16-quadratic-nondegeneracy`, **half closed**: the `Feps ≠ 0` conjunct for
`quadraticBundle`, transferred from `P16a`'s single-mode witness.

## Why this is now a wrapper

The entry priced this at 150-250 lines, and the price was for *generalizing the witness chain
over an arbitrary `physRep`*: `Concrete/SingleMode.lean` and `Concrete/Nondegeneracy.lean` were
hard-wired to the inverse Gevrey multiplier `physicalOf d 0 r s hr`, while the quadratic bundle's
recovery was a separate, isometric map. That price is gone, because the reversal of gate `G3` to
branch **(P-A)** (`DEC-7`) leaves exactly **one** recovery — the carrier inclusion
`physicalOf d 0` — and both bundles use it. So the witness chain applies verbatim and the whole
transfer is one `rfl` lemma away.

## What is closed here, and what is not

Closed: `quadraticBundle_Feps_singleMode_ne_zero` and `quadraticBundle_Feps_ne_zero`, together
with `exists_quadraticBundle_Feps_ne_zero`, which discharges the three witness hypotheses at
concrete data so that the statement is not itself vacuous.

**Not closed, deliberately: `NL_ε ≠ 0`.** `NL_ε = L₁ + L₂` with both summands nonzero does not
give `NL_ε ≠ 0` — cancellation between them is not excluded, and nothing in the development rules
it out. `P16a` never faced this, because there `L₂` vanished identically and one summand
sufficed. A witness needs either an `L²`-independence argument for the two summands (this
repository has no machinery for it) or a smallness regime in `ε` that would make the claim
`ε`-conditional. The register entry carries both routes; `quadraticBundle_L2_ne_zero_of_prod_ne`
(`Concrete/Quadratic.lean`) is the reduction available meanwhile.

So the headline `regularizedVP_quadratic_gwp` is still not accompanied by a full non-vacuity
conjunct. What it *is* accompanied by is: `Feps ≠ 0` (here), `S_ε` injective
(`quadraticBundle_Seps_ne_zero`), and three `rfl` lemmas pinning the bundle's data to the honest
objects. A bundle with an identically-zero field functional is ruled out.
-/

/-! ### Elaboration note: the graded-degree-zero instances, again

Budget `M = 0` makes the carrier type syntactically `↥(Xast d 0)`, which is the pattern
`SetLike.GradeZero.inst*` is keyed on; the resulting `SetLike ?σ (ZV d →ₘ[μ] ℂ)` search blows the
default `synthInstance.maxHeartbeats`. `Concrete/Smoothing.lean` records the full diagnosis, and
attribute removal is not exported, so every module at this budget repeats the erasure. -/

attribute [-instance] SetLike.GradeZero.instMonoid
attribute [-instance] SetLike.GradeZero.instCommMonoid
attribute [-instance] SetLike.GradeZero.instSemiring
attribute [-instance] SetLike.GradeZero.instCommSemiring
attribute [-instance] SetLike.GradeZero.instRing
attribute [-instance] SetLike.GradeZero.instCommRing
attribute [-instance] SetLike.GradeZero.instAlgebra

open MeasureTheory Geometry
open CylinderFourier PeriodicBox PeriodicSynthesis FieldTrace

namespace RegularizedVP

/-! ## The field is nonzero at the single-mode witness -/

/-- **The quadratic bundle's field is nonzero at the single-mode witness**, at time `0` and for
every choice of `∇_v f⁰` and of the `v`-decay class.

`quadraticBundle_Feps_apply` identifies the bundle's field with `FepsTotal` at the recovery
`physicalOf d 0`, which is the *same* recovery `Concrete/Nondegeneracy.lean`'s witness chain is
stated at, so `fieldAlongSection_FepsTotal_singleMode_ne_zero` applies unchanged. The three
hypotheses on `(k₀, Ŵ)` are `P16a`'s, and are discharged at concrete data by
`exists_quadraticBundle_Feps_ne_zero`. -/
theorem quadraticBundle_Feps_singleMode_ne_zero (d N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (gradVf0 : Fin d → Xast d (0 + 0)) (vdc : Prop) (hvdc : vdc)
    (k0 : LatticeVec d) (hk0ne : k0 ≠ 0) (hk0 : latticeNorm k0 ≤ ε⁻¹) (hW0 : W k0 ≠ 0) :
    (quadraticBundle d N hε W hC_W hγW hW q hq hT hr hs gradVf0 vdc hvdc).Feps
      (singleModeXast d k0) 0 ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk0ne
  intro hzero
  have hF : FepsTotal d 0 N hε W hC_W hγW hW q hq hT (physicalOf d 0)
      (singleModeXast d k0) 0 = 0 :=
    (quadraticBundle_Feps_apply d N hε W hC_W hγW hW q hq hT hr hs gradVf0 vdc hvdc
      (singleModeXast d k0) 0).symm.trans hzero
  refine fieldAlongSection_FepsTotal_singleMode_ne_zero d N hε W hC_W hγW hW q hq hT
    k0 hk0 hW0 (j := j) hj 0 ?_
  rw [hF, fieldAlongSection_apply, PhaseSupW.zero_toFun]
  rfl

/-- **The quadratic bundle's field functional is not the zero one.** The existential form of the
previous lemma -- half of what a full non-vacuity conjunct for `regularizedVP_quadratic_gwp`
would need; the `NL_ε ≠ 0` half stays open (`MATH-P16-quadratic-nondegeneracy`). -/
theorem quadraticBundle_Feps_ne_zero (d N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (gradVf0 : Fin d → Xast d (0 + 0)) (vdc : Prop) (hvdc : vdc)
    (k0 : LatticeVec d) (hk0ne : k0 ≠ 0) (hk0 : latticeNorm k0 ≤ ε⁻¹) (hW0 : W k0 ≠ 0) :
    ∃ (x : Xast d 0) (t : ℝ),
      (quadraticBundle d N hε W hC_W hγW hW q hq hT hr hs gradVf0 vdc hvdc).Feps x t ≠ 0 :=
  ⟨singleModeXast d k0, 0,
    quadraticBundle_Feps_singleMode_ne_zero d N hε W hC_W hγW hW q hq hT hr hs gradVf0 vdc hvdc
      k0 hk0ne hk0 hW0⟩

/-! ## The hypotheses are satisfiable

Same discharge as `P16a`'s: the Coulomb-type symbol of `Concrete/Nondegeneracy.lean` at the first
unit lattice vector, which fits inside the cutoff `Π_ε` exactly when `ε ≤ 1`. -/

/-- **The `Feps ≠ 0` statement above has content.** At any dimension `0 < d`, any regularization
`0 < ε ≤ 1` and the Coulomb-type symbol `Ŵ(k) = |k|⁻¹`, the quadratic bundle's field functional is
nonzero somewhere.

`ε ≤ 1` is sharp rather than convenient: for `ε > 1` the cutoff `Π_ε` admits only `k = 0`, where
`fieldCoeff`'s `-i k` prefactor vanishes unconditionally, so the field really is identically zero
and no witness exists. -/
theorem exists_quadraticBundle_Feps_ne_zero (d N : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (gradVf0 : Fin d → Xast d (0 + 0)) (vdc : Prop) (hvdc : vdc) :
    ∃ (x : Xast d 0) (t : ℝ),
      (quadraticBundle d N hε (coulombSymbol d) one_pos le_rfl
        (fun k hk => norm_coulombSymbol_le d k hk) q hq hT hr hs
        gradVf0 vdc hvdc).Feps x t ≠ 0 := by
  have hcut : latticeNorm (unitLatticeVec d ⟨0, hd⟩) ≤ ε⁻¹ := by
    rw [latticeNorm_unitLatticeVec]
    exact (one_le_inv₀ hε).mpr hε1
  exact quadraticBundle_Feps_ne_zero d N hε (coulombSymbol d) one_pos le_rfl
    (fun k hk => norm_coulombSymbol_le d k hk) q hq hT hr hs gradVf0 vdc hvdc
    (unitLatticeVec d ⟨0, hd⟩) (unitLatticeVec_ne_zero d ⟨0, hd⟩) hcut
    (coulombSymbol_ne_zero d (unitLatticeVec_ne_zero d ⟨0, hd⟩))

end RegularizedVP
