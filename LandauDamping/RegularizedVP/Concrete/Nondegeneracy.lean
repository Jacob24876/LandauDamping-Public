import LandauDamping.RegularizedVP.Concrete.Assemble
import LandauDamping.RegularizedVP.Concrete.SingleMode

/-!
# The linearized bundle is non-degenerate

Register entry `MATH-P16-nondegeneracy`, closed: blueprint item 26 of `P16a`, the statement that
distinguishes `linearizedBundle` from a `scatteringData_zero`-style vacuous instance.

`Concrete/Assemble.lean` proves that every field of `ass:P00B-imported-estimates` is discharged
at `linearizedBundle`, and pins its data to the honest objects by `rfl` — but a bundle whose
field functional happened to be identically zero would satisfy all of that too. What is proved
here is that it is not: there is a datum at which

* the bundle's field `𝓕_ε` is nonzero (`linearizedBundle_Feps_singleMode_ne_zero`), and
* the bundle's vector field `NL_ε(t, ·) = −𝓕_ε[·](t)·∇_v f⁰` is nonzero
  (`linearizedBundle_NL_singleMode_ne_zero`),

so the unconditional headline `regularizedVP_linearized_gwp` solves an equation with content.
The two together are `linearizedBundle_nondegenerate`, and
`exists_linearizedBundle_nondegenerate` discharges its hypotheses at a concrete interaction
symbol, so that the statement itself is not vacuous either.

## The witness, and what it costs

The datum is the single-mode carrier element of `Concrete/SingleMode.lean`, whose field is
nonzero at **every** point of phase space. Given that, the two bundle-level statements are
bookkeeping:

* `Feps ≠ 0` because a `PhaseSupW` is determined by its function, and that function is nonzero
  somewhere;
* `NL ≠ 0` because `prodLowConcrete_single` reads the `d`-term contraction at
  `∇_v f⁰ = Pi.single j x` as a **one-term** product, whose `L²` class is zero only if the
  carrier factor is a.e. zero — impossible, since the field factor is nonzero pointwise and the
  carrier factor is the nonzero witness itself.

Three hypotheses are genuinely spent, all of them on the *choice* of witness rather than on the
result:

* `k₀ ≠ 0` — the field coefficient carries the prefactor `-i k` (`fieldCoeff`), which kills the
  zero mode unconditionally. This forces `0 < d`, `LatticeVec 0` being a singleton; it is the
  companion of `MATH-P08-witness-dim-positive`.
* `latticeNorm k₀ ≤ ε⁻¹` — the mode must lie inside the support of the cutoff `Π_ε`, or
  `Ĵ^♭_ε` kills it. Satisfiable for `ε ≤ 1` by any unit lattice vector.
* `Ŵ(k₀) ≠ 0` — the interaction symbol is constrained only by the **upper** decay bound
  `hW`, so it may be identically zero, in which case the field really is zero and no witness
  exists. `coulombSymbol` is a concrete admissible symbol that vanishes only at the zero mode.

`∇_v f⁰` is chosen too, hence the `∃ gradVf0` in the statements: the bundle's vector field is
`𝓕_ε · ∇_v f⁰`, which is zero for `∇_v f⁰ = 0` no matter what the field does. The `Feps`
conjunct holds for *every* `gradVf0`, and is stated that way.

## Regime: `M = 0` is a witness, not a recommendation

Everything is at budget `M = 0`, where `P_0 ≡ 1` and the carrier is the unweighted `L²`
(`muXast_zero`) — that is what lets `Fcyl.symm` realize a prescribed coefficient family in the
carrier. `M` does not enter non-degeneracy in any other way, and nothing here suggests that
`M = 0` is the intended regime: `def:P00-Xast` wants `M ≫ d`, and at `M = 0` the carrier's
embedding clauses are degenerate (the velocity weight is trivial, so `X_*` is just `L²_{z,v}`).
A reader who wants the witness at a large `M` needs a coefficient family whose inverse transform
is polynomially weighted `L²` — a Gaussian rather than an indicator — which is a different and
strictly heavier construction.
-/

open MeasureTheory Geometry
open CylinderFourier PeriodicBox PeriodicSynthesis FieldTrace

namespace RegularizedVP

/-! ## The field factor, read along the section

`fieldAlongSection` is the only way the field enters the tame product, so this is the exact
statement the product argument needs: not a norm bound, but non-vanishing at every base point. -/

/-- **The witness field is nonzero at every point of the carrier's base space.** The field
functional at time `0` is the honest `pullbackField` (`FepsTotal_of_mem`, since `0 ∈ [0,T]`), and
`field_singleMode_ne_zero` is pointwise in the spatial variable — so the measurable section
`boxSection` may land anywhere. -/
theorem fieldAlongSection_FepsTotal_singleMode_ne_zero (d N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (k0 : LatticeVec d) (hk0 : latticeNorm k0 ≤ ε⁻¹) (hW0 : W k0 ≠ 0)
    {j : Fin d} (hj : k0 j ≠ 0) (p : ZV d) :
    fieldAlongSection d N (FepsTotal d 0 N hε W hC_W hγW hW q hq hT
      (physicalOf d 0) (singleModeXast d k0) 0) j p ≠ 0 := by
  rw [fieldAlongSection_apply,
    FepsTotal_of_mem hε W hC_W hγW hW q hq hT (physicalOf d 0)
      (singleModeXast d k0) 0 (Set.left_mem_Icc.mpr hT),
    FepsConcrete_toFun, pullbackField_apply]
  exact field_singleMode_ne_zero d hε W k0 hk0 hW0 hj _

/-! ## Item 26 (i) -- the bundle's field does not vanish -/

/-- **The bundle's field is nonzero at the single-mode witness**, at time `0` and for *every*
choice of `∇_v f⁰`. Together with `linearizedBundle_Feps_apply` this says that the bundle's
`Feps` field is not the degenerate `0`. -/
theorem linearizedBundle_Feps_singleMode_ne_zero (d N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T) {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (gradVf0 : Fin d → Xast d (0 + 0))
    (k0 : LatticeVec d) (hk0ne : k0 ≠ 0) (hk0 : latticeNorm k0 ≤ ε⁻¹) (hW0 : W k0 ≠ 0) :
    (linearizedBundle d 0 N hε W hC_W hγW hW q hq hT hr hs gradVf0).Feps
      (singleModeXast d k0) 0 ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk0ne
  intro hzero
  have hF : FepsTotal d 0 N hε W hC_W hγW hW q hq hT (physicalOf d 0)
      (singleModeXast d k0) 0 = 0 :=
    (linearizedBundle_Feps_apply d 0 N hε W hC_W hγW hW q hq hT hr hs gradVf0
      (singleModeXast d k0) 0).symm.trans hzero
  refine fieldAlongSection_FepsTotal_singleMode_ne_zero d N hε W hC_W hγW hW q hq hT
    k0 hk0 hW0 (j := j) hj 0 ?_
  rw [hF, fieldAlongSection_apply, PhaseSupW.zero_toFun]
  rfl

/-! ## Item 26 (ii) -- the bundle's vector field does not vanish

The product is read at a single carrier direction, so `prodLowConcrete_single` turns the `L²`
non-vanishing into a pointwise statement about two factors. -/

/-- **The one-term product does not vanish.** Its `L²` representative is the pointwise product of
the field factor -- nonzero at every base point -- with the carrier witness, which is nonzero in
`L²`. So the product's class is zero only if the witness is. -/
theorem prodLowTerm_singleMode_ne_zero (d N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (k0 : LatticeVec d) (hk0 : latticeNorm k0 ≤ ε⁻¹) (hW0 : W k0 ≠ 0)
    {j : Fin d} (hj : k0 j ≠ 0) :
    prodLowTerm d 0 N (FepsTotal d 0 N hε W hC_W hγW hW q hq hT
        (physicalOf d 0) (singleModeXast d k0) 0) j
      (singleModeXast d k0 : Lp ℂ 2 (muXast d (0 + 0))) ≠ 0 := by
  intro hzero
  have hprod : (fun p : ZV d =>
      fieldAlongSection d N (FepsTotal d 0 N hε W hC_W hγW hW q hq hT
        (physicalOf d 0) (singleModeXast d k0) 0) j p
      * (singleModeXast d k0 : ZV d → ℂ) p) =ᵐ[muXast d 0] 0 := by
    refine (coeFn_prodLowTerm (M := 0) (N := N) _ j
      (singleModeXast d k0 : Lp ℂ 2 (muXast d (0 + 0)))).symm.trans ?_
    rw [hzero]
    exact Lp.coeFn_zero ℂ 2 (muXast d 0)
  refine singleModeXast_ne_zero d k0 (Lp.eq_zero_iff_ae_eq_zero.mpr ?_)
  filter_upwards [hprod] with p hp
  simp only [Pi.zero_apply] at hp ⊢
  exact (mul_eq_zero.mp hp).resolve_left
    (fieldAlongSection_FepsTotal_singleMode_ne_zero d N hε W hC_W hγW hW q hq hT
      k0 hk0 hW0 hj p)

/-- **The bundle's vector field is nonzero**, at the single-mode witness, at time `0`, for the
`∇_v f⁰` supported in the one direction the field coefficient survives in.

The existential over `∇_v f⁰` is essential and not a weakening: `NL_ε(t,·) = −𝓕_ε[·](t)·∇_v f⁰`
vanishes identically at `∇_v f⁰ = 0` however nondegenerate the field is, so *some* choice must
be made. -/
theorem linearizedBundle_NL_singleMode_ne_zero (d N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T) {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (k0 : LatticeVec d) (hk0ne : k0 ≠ 0) (hk0 : latticeNorm k0 ≤ ε⁻¹) (hW0 : W k0 ≠ 0) :
    ∃ gradVf0 : Fin d → Xast d (0 + 0),
      (linearizedBundle d 0 N hε W hC_W hγW hW q hq hT hr hs gradVf0).NL 0
        (singleModeXast d k0) ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk0ne
  refine ⟨(Pi.single j (singleModeXast d k0 : Lp ℂ 2 (muXast d (0 + 0))) :
    Fin d → Lp ℂ 2 (muXast d (0 + 0))), ?_⟩
  refine linearizedBundle_NL_ne_zero_of_prod_ne d 0 N hε W hC_W hγW hW q hq hT hr hs _ 0
    (singleModeXast d k0) ?_
  rw [prodLowConcrete_single]
  exact prodLowTerm_singleMode_ne_zero d N hε W hC_W hγW hW q hq hT k0 hk0 hW0 hj

/-! ## Item 26 -- the two conjuncts together -/

/-- **`MATH-P16-nondegeneracy`, closed.** The linearized bundle of `Concrete/Assemble.lean` is
**not** the degenerate instance: there is a `∇_v f⁰` and a datum at which both the bundle's
field and the bundle's vector field are nonzero.

Blueprint item 26 of `P16a`, at the `M = 0` witness. See the module docstring for the three
hypotheses on `k₀` and `Ŵ` -- each is a genuine constraint on the *choice* of witness, and
`exists_linearizedBundle_nondegenerate` shows they are jointly satisfiable. -/
theorem linearizedBundle_nondegenerate (d N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T) {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (k0 : LatticeVec d) (hk0ne : k0 ≠ 0) (hk0 : latticeNorm k0 ≤ ε⁻¹) (hW0 : W k0 ≠ 0) :
    ∃ gradVf0 : Fin d → Xast d (0 + 0),
      (∃ (x : Xast d 0) (t : ℝ),
        (linearizedBundle d 0 N hε W hC_W hγW hW q hq hT hr hs gradVf0).Feps x t ≠ 0) ∧
      (∃ (t : ℝ) (x : Xast d 0),
        (linearizedBundle d 0 N hε W hC_W hγW hW q hq hT hr hs gradVf0).NL t x ≠ 0) := by
  obtain ⟨gradVf0, hNL⟩ := linearizedBundle_NL_singleMode_ne_zero d N hε W hC_W hγW hW q hq
    hT hr hs k0 hk0ne hk0 hW0
  refine ⟨gradVf0, ⟨singleModeXast d k0, 0, ?_⟩, ⟨0, singleModeXast d k0, hNL⟩⟩
  exact linearizedBundle_Feps_singleMode_ne_zero d N hε W hC_W hγW hW q hq hT hr hs gradVf0
    k0 hk0ne hk0 hW0

/-! ## The hypotheses are satisfiable

A statement with unsatisfiable hypotheses is as vacuous as the instance it was meant to rule
out, so the three constraints on `(k₀, Ŵ)` are discharged here at concrete data. -/

/-- The `i`-th unit lattice vector, the shortest nonzero mode: `latticeNorm = 1`. -/
def unitLatticeVec (d : ℕ) (i : Fin d) : LatticeVec d := Pi.single i 1

theorem unitLatticeVec_ne_zero (d : ℕ) (i : Fin d) : unitLatticeVec d i ≠ 0 := by
  intro h
  have hi := congrFun h i
  rw [unitLatticeVec, Pi.single_eq_same] at hi
  exact one_ne_zero hi

theorem latticeNorm_unitLatticeVec (d : ℕ) (i : Fin d) :
    latticeNorm (unitLatticeVec d i) = 1 := by
  rw [latticeNorm_eq_sqrt_sum]
  have h : (∑ jj, ((unitLatticeVec d i jj : ℤ) : ℝ) ^ 2) = 1 := by
    refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun b _ hb => ?_)).trans ?_
    · rw [unitLatticeVec, Pi.single_eq_of_ne hb]
      norm_num
    · rw [unitLatticeVec, Pi.single_eq_same]
      norm_num
  rw [h, Real.sqrt_one]

/-- A concrete admissible interaction symbol: `Ŵ(k) = |k|⁻¹` off the zero mode, `0` at it.

Admissible with `C_W = 1`, `γ_W = 0` -- the decay bound of `hW` holds with *equality*
(`norm_coulombSymbol_le`) -- and nonvanishing at every nonzero mode
(`coulombSymbol_ne_zero`). -/
noncomputable def coulombSymbol (d : ℕ) : LatticeVec d → ℂ :=
  fun k => if k = 0 then 0 else (((latticeNorm k)⁻¹ : ℝ) : ℂ)

theorem norm_coulombSymbol_le (d : ℕ) (k : LatticeVec d) (hk : k ≠ 0) :
    ‖coulombSymbol d k‖ ≤ 1 * latticeNorm k ^ (-(1 + (0 : ℝ))) := by
  have hpos : 0 < latticeNorm k := latticeNorm_pos hk
  rw [coulombSymbol, if_neg hk, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), one_mul,
    show -(1 + (0 : ℝ)) = -(1 : ℝ) by ring, Real.rpow_neg hpos.le, Real.rpow_one]

theorem coulombSymbol_ne_zero (d : ℕ) {k : LatticeVec d} (hk : k ≠ 0) :
    coulombSymbol d k ≠ 0 := by
  rw [coulombSymbol, if_neg hk]
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (latticeNorm_pos hk).ne')

/-- **Item 26's hypotheses are jointly satisfiable, so the statement has content.**

At any dimension `0 < d`, any regularization `0 < ε ≤ 1`, and the Coulomb-type symbol
`Ŵ(k) = |k|⁻¹`, the linearized bundle has a `∇_v f⁰` and a datum at which both its field and
its vector field are nonzero. Unconditional in `(N, q, T, r, s)` beyond the bundle's own
admissibility hypotheses.

`ε ≤ 1` is what makes a unit lattice vector fit inside the cutoff `Π_ε`'s support
(`latticeNorm = 1 ≤ ε⁻¹`), and it is sharp rather than convenient: for `ε > 1` the cutoff admits
only `k = 0`, where `fieldCoeff`'s `-i k` prefactor vanishes unconditionally, so the field really
is identically zero and **no** witness exists. The regularization has to be finer than the box
before the regularized field can carry anything. -/
theorem exists_linearizedBundle_nondegenerate (d N : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T) {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ gradVf0 : Fin d → Xast d (0 + 0),
      (∃ (x : Xast d 0) (t : ℝ),
        (linearizedBundle d 0 N hε (coulombSymbol d) one_pos le_rfl
          (fun k hk => norm_coulombSymbol_le d k hk) q hq hT hr hs gradVf0).Feps x t ≠ 0) ∧
      (∃ (t : ℝ) (x : Xast d 0),
        (linearizedBundle d 0 N hε (coulombSymbol d) one_pos le_rfl
          (fun k hk => norm_coulombSymbol_le d k hk) q hq hT hr hs gradVf0).NL t x ≠ 0) := by
  have hcut : latticeNorm (unitLatticeVec d ⟨0, hd⟩) ≤ ε⁻¹ := by
    rw [latticeNorm_unitLatticeVec]
    exact (one_le_inv₀ hε).mpr hε1
  exact linearizedBundle_nondegenerate d N hε (coulombSymbol d) one_pos le_rfl
    (fun k hk => norm_coulombSymbol_le d k hk) q hq hT hr hs
    (unitLatticeVec d ⟨0, hd⟩) (unitLatticeVec_ne_zero d ⟨0, hd⟩) hcut
    (coulombSymbol_ne_zero d (unitLatticeVec_ne_zero d ⟨0, hd⟩))

end RegularizedVP
