import LandauDamping.RegularizedVP.Concrete.Continuity
import LandauDamping.RegularizedVP.Concrete.Ceiling
import LandauDamping.RegularizedVP.ProfileGWP.Headline

/-!
# The linearized instance, and the headline it makes unconditional

Layer F of `P16a` (blueprint items 25-27): a **term** of `ImportedRegularizedEstimates`, and the
`regularizedVP_gwp_headline` instance it produces.

## What this proves, stated so nobody over-reads it

`linearizedBundle` is a bundle whose `Seps` is `0`, hence whose `NL_ε` is the **linearized**
regularized profile field

    NL_ε(t, f) = −𝓕_ε[f](t) · ∇_v f⁰,

the first term of `eq:reg-profile` with the quadratic term `S_ε(𝓕_ε[f]·𝒟ₜS_ε f)` absent. Every
field of `ass:P00B-imported-estimates` is discharged, so `regularizedVP_localSolution`,
`regularizedVP_globalOfAprioriBound`, `mr2_maximalSolution` and `regularizedVP_gwp_headline`
hold at this bundle **unconditionally** — `regularizedVP_linearized_gwp` is that headline with
no bundle hypothesis and no `hL2ceil` hypothesis left.

What is *not* claimed: the quadratic equation (that is `P16b`). The witness that the field is
somewhere nonzero — blueprint item 26 — is `Concrete/Nondegeneracy.lean`; see *Non-degeneracy*
below.

## Why `Seps := 0` still leaves the field honest

The degenerate reading of this instantiation would be `Feps := 0` too, which is the
`scatteringData_zero` failure mode: every field discharged and nothing said. That is **not** what
happens here. `Feps` is `FepsTotal`, the genuine field functional of `eq:P00-field-functional`
built from `pullbackField` over the physical representative, and `physRep` is the carrier
inclusion `A₀` of `Concrete/Recovery.lean`. Concretely:

* `linearizedBundle_Feps_apply` — the bundle's field **is** `FepsTotal`, by `rfl`;
* `linearizedBundle_NL_apply` — the bundle's `NL_ε` **is** `−𝓕_ε[·]·∇_v f⁰`, by `rfl` after the
  `L₂` collapse;
* `linearizedBundle_physRep_apply` — the bundle's recovery **is** `A₀`.

The recovery is *not* the source's `m(D)⁻¹`: branch **(P-A)** of gate `G3`, reverted from (P-B)
on 2026-08-21 because the inverse multiplier does not commute with multiplication by the field
and so makes the skew bridge unsatisfiable. `DEC-7` carries the account; `r` and `s` are still
bundle fields and are unused by the recovery.

So the three constants `CF`, `CP` are the real ones (`CP = d`, `CF` from
`pullbackField_WNinf_bound`), and A1/A2/A4 are the real estimates, not `0 ≤ 0`.

## Non-degeneracy: proved, one module downstream

Blueprint item 26 asked for `∃ x t, Feps x t ≠ 0` and `∃ t x, NL t x ≠ 0`. **Neither is proved
here.** What is proved here is the *reduction*: `linearizedBundle_NL_ne_zero_of_prod_ne` says
`NL t x ≠ 0` follows from non-vanishing of the concrete product, and the three `_apply` lemmas
above pin the bundle's data to the honest objects, so a witness is a statement about
`pullbackField` and not about this file.

The witness itself is `Concrete/SingleMode.lean` + `Concrete/Nondegeneracy.lean`, which close
register entry `MATH-P16-nondegeneracy` along exactly the route that entry priced: take `M = 0`,
where the carrier **is** `CylinderL2 d d` (`P_0 ≡ 1`), use `Fcyl.symm` to realize a coefficient
family supported at a single mode `k₀ ≠ 0` inside `Pieps ε`'s support, get `densityTrace ≠ 0`
from `thetaepsHeat_pos` (a strictly positive kernel against a nonnegative bump), and read `field`
off `field_eq_finsum` as a **one-term** sum, nonzero at every point.
`linearizedBundle_nondegenerate` is item 26 and `exists_linearizedBundle_nondegenerate` discharges
its hypotheses at a concrete interaction symbol. That was the analogue of P08's `calC ≠ 0`
obligation, which blueprint risk `R4` records as having cost two resumptions; `R4` authorized
registering it rather than weakening item 25, and items 25 and 27 did land unweakened.

The witness is at `M = 0`, which is a **witness regime and not the intended one**: `def:P00-Xast`
wants `M ≫ d`, and `M = 0` makes the carrier's embedding clauses degenerate. `M` plays no part in
non-degeneracy itself.
-/

open MeasureTheory Geometry
open CylinderFourier PeriodicBox FieldTrace
open scoped Topology

namespace RegularizedVP

/-! ## The operator record

Split out from the estimate bundle so that the `L₂`-collapse and the joint-continuity proof can
be stated *about* it — inside a single structure instance there is no name for the record under
construction. -/

/-- **The linearized operator data.** `Seps := 0`, `Dt := 0`, `inclMm := id` at budget `m = 0`,
with the honest field functional and the honest tame product. -/
noncomputable def linearizedOperators (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (gradVf0 : Fin d → Xast d (M + 0)) :
    RegularizedOperators d M 0 (PhaseSupW d N) where
  Feps := FepsTotal d M N hε W hC_W hγW hW q hq hT (physicalOf d M)
  Seps := fun _ => 0
  inclMm := id
  Dt := fun _ _ => 0
  prodLow := prodLowConcrete d M N
  gradVf0 := gradVf0

/-- **The transport term vanishes.** `Seps := 0` makes `L₂` identically `0`, which is what puts
the `L²` ceiling of `Concrete/Ceiling.lean` — and hence the headline — within reach without the
skew cancellation (`DEC-8`). -/
@[simp] theorem linearizedOperators_L2_eq_zero (d M N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (gradVf0 : Fin d → Xast d (M + 0)) (t : ℝ) (f : Xast d M) :
    L2 (linearizedOperators d M N hε W hC_W hγW hW q hq hT gradVf0) t f
      = 0 := by
  simp [L2, linearizedOperators]

/-- The vector field is the linear part of `eq:reg-profile`: `NL_ε(t,f) = −𝓕_ε[f](t)·∇_v f⁰`. -/
theorem linearizedOperators_NLeps (d M N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (gradVf0 : Fin d → Xast d (M + 0)) (t : ℝ) (f : Xast d M) :
    NLeps (linearizedOperators d M N hε W hC_W hγW hW q hq hT gradVf0) t f
      = -(prodLowConcrete d M N
            (FepsTotal d M N hε W hC_W hγW hW q hq hT (physicalOf d M) f t) gradVf0) := by
  rw [NLeps_eq_L1_add_L2,
    linearizedOperators_L2_eq_zero d M N hε W hC_W hγW hW q hq hT gradVf0,
    add_zero]
  rfl

/-- **B3′ for the linearized instance**: `(t,f) ↦ NL_ε(t,f)` is jointly continuous into `X_*`.

This is the field the bundle needs, and it is where `Concrete/Continuity.lean` is consumed. Note
it is *not* obtained from continuity of `t ↦ Feps f t` in `PhaseSupW`, which is false — see
`MATH-P16-feps-continuity`. -/
theorem linearizedOperators_NL_jointContinuous (d M N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (gradVf0 : Fin d → Xast d (M + 0)) :
    Continuous (Function.uncurry
      (NLeps (linearizedOperators d M N hε W hC_W hγW hW q hq hT
        gradVf0))) := by
  have h := (continuous_prodLowConcrete_FepsTotal d M N hε W hC_W hγW hW q hq hT
    (physicalOf d M) gradVf0).neg
  have key : Function.uncurry
      (NLeps (linearizedOperators d M N hε W hC_W hγW hW q hq hT
        gradVf0))
      = fun p : ℝ × Xast d M =>
          -(prodLowConcrete d M N
            (FepsTotal d M N hε W hC_W hγW hW q hq hT (physicalOf d M) p.2 p.1)
            gradVf0) := by
    funext p
    exact linearizedOperators_NLeps d M N hε W hC_W hγW hW q hq hT
      gradVf0 p.1 p.2
  rw [key]
  exact h

/-! ## The field constant

A1 and A2 come out of `Concrete/Field.lean` with *independent* constants, while the bundle
carries a single `CF`. Take the larger of the two. -/

/-- The bundle's field constant `C^F_{ε,N,T}`: the larger of A1's and A2's. -/
noncomputable def linearizedCF (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (physRep : Xast d M →L[ℂ] H_phys d) : ℝ :=
  max (FepsTotal_norm_le d M N hε W hC_W hγW hW q hq hT physRep).choose
    (FepsTotal_diff_norm_le d M N hε W hC_W hγW hW q hq hT physRep).choose

theorem linearizedCF_nonneg (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (physRep : Xast d M →L[ℂ] H_phys d) :
    0 ≤ linearizedCF d M N hε W hC_W hγW hW q hq hT physRep :=
  le_trans (FepsTotal_norm_le d M N hε W hC_W hγW hW q hq hT physRep).choose_spec.1
    (le_max_left _ _)

theorem linearizedCF_field_bound (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (physRep : Xast d M →L[ℂ] H_phys d) (x : Xast d M) (t : ℝ) :
    ‖FepsTotal d M N hε W hC_W hγW hW q hq hT physRep x t‖
      ≤ linearizedCF d M N hε W hC_W hγW hW q hq hT physRep * ‖physRep x‖ := by
  refine le_trans
    ((FepsTotal_norm_le d M N hε W hC_W hγW hW q hq hT physRep).choose_spec.2 x t) ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

theorem linearizedCF_field_diff_bound (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (physRep : Xast d M →L[ℂ] H_phys d) (x y : Xast d M) (t : ℝ) :
    ‖FepsTotal d M N hε W hC_W hγW hW q hq hT physRep x t
        - FepsTotal d M N hε W hC_W hγW hW q hq hT physRep y t‖
      ≤ linearizedCF d M N hε W hC_W hγW hW q hq hT physRep * ‖physRep (x - y)‖ := by
  refine le_trans
    ((FepsTotal_diff_norm_le d M N hε W hC_W hγW hW q hq hT physRep).choose_spec.2 x y t) ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-! ## Item 25 -- the bundle

The `v`-decay class is instantiated at the **honest** `VDecayFlux` proposition and never at
`True` (blueprint decision `D5`), taken at the zero lift, which is the lift `Seps := 0`
produces. -/

/-- **A term of `ass:P00B-imported-estimates`** at `m = 0`, `Seps = 0`.

Every field is discharged: A1/A2 from `Concrete/Field.lean`, A4 from `Concrete/Product.lean`, the
physical recovery from `Concrete/Recovery.lean`, B3′ from `Concrete/Continuity.lean`, and A3
trivially because both of its summands vanish. -/
noncomputable def linearizedBundle (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T) {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (gradVf0 : Fin d → Xast d (M + 0)) :
    ImportedRegularizedEstimates d M 0 N ε s r T (PhaseSupW d N)
      (∀ (t : ℝ) (F : Geometry.X d → Geometry.X d → (Fin d → ℝ)),
        VDecayFlux t F (fun _ _ => 0)) where
  toRegularizedOperators :=
    linearizedOperators d M N hε W hC_W hγW hW q hq hT gradVf0
  hr := hr
  hs := hs
  physRep := physicalOf d M
  physRep_dominated := physicalOf_dominated d M
  CF := linearizedCF d M N hε W hC_W hγW hW q hq hT (physicalOf d M)
  CS := 0
  CP := (d : ℝ)
  CF_nonneg := linearizedCF_nonneg d M N hε W hC_W hγW hW q hq hT _
  CS_nonneg := le_rfl
  CP_nonneg := Nat.cast_nonneg d
  field_bound := fun f t _ => linearizedCF_field_bound d M N hε W hC_W hγW hW q hq hT _ f t
  field_diff_bound := fun f g t _ =>
    linearizedCF_field_diff_bound d M N hε W hC_W hγW hW q hq hT _ f g t
  smoothing_bound := by intro h t _; simp [linearizedOperators]
  tame_product := fun a b => norm_prodLowConcrete_le a b
  inclMm_norm_le := fun _ => le_rfl
  prodLowL := prodLowConcreteL d M N
  prodLow_eq := fun a b => prodLowConcrete_eq a b
  SepsL := 0
  Seps_eq := fun _ => rfl
  inclMmL := (ContinuousLinearMap.id ℂ (Xast d M) : Xast d (M + 0) →L[ℂ] Xast d M)
  inclMm_eq := fun _ => rfl
  gradVSeps := 0
  gradZSeps := 0
  Dt_Seps_affine := by intro t h; simp [linearizedOperators]
  NL_jointContinuous :=
    linearizedOperators_NL_jointContinuous d M N hε W hC_W hγW hW q hq hT
      gradVf0
  SepsPhys := 0
  Seps_selfAdjoint := by intro u v; simp
  vDecay := by intro t F z; simpa using tendsto_const_nhds
  gradVf0_L2 := 0

/-! ## Item 26 -- what the bundle's data actually is

Three `rfl` lemmas pinning the bundle to the honest objects, plus the reduction of
non-degeneracy to a statement about the concrete field. See the module docstring for exactly
what is and is not established. -/

/-- The bundle's field **is** the honest field functional of `eq:P00-field-functional`. -/
theorem linearizedBundle_Feps_apply (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T) {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (gradVf0 : Fin d → Xast d (M + 0))
    (x : Xast d M) (t : ℝ) :
    (linearizedBundle d M N hε W hC_W hγW hW q hq hT hr hs gradVf0).Feps x t
      = FepsTotal d M N hε W hC_W hγW hW q hq hT (physicalOf d M) x t := rfl

/-- The bundle's recovery **is** the inclusion `A₀ : L²(P_M·μ) ↪ L²(μ)` of
`Concrete/Recovery.lean` -- not the source's `m(D)⁻¹`; see `DEC-7`. -/
theorem linearizedBundle_physRep_apply (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T) {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (gradVf0 : Fin d → Xast d (M + 0)) :
    (linearizedBundle d M N hε W hC_W hγW hW q hq hT hr hs gradVf0).physRep
      = physicalOf d M := rfl

/-- The bundle's `NL_ε` **is** the linear part of `eq:reg-profile`, `−𝓕_ε[f](t)·∇_v f⁰`. -/
theorem linearizedBundle_NL_apply (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T) {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (gradVf0 : Fin d → Xast d (M + 0))
    (t : ℝ) (x : Xast d M) :
    (linearizedBundle d M N hε W hC_W hγW hW q hq hT hr hs gradVf0).NL t x
      = -(prodLowConcrete d M N
            (FepsTotal d M N hε W hC_W hγW hW q hq hT (physicalOf d M) x t)
            gradVf0) :=
  linearizedOperators_NLeps d M N hε W hC_W hγW hW q hq hT gradVf0 t x

/-- The bundle's transport term vanishes, in the shape `Concrete/Ceiling.lean` consumes. -/
theorem linearizedBundle_L2_eq_zero (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T) {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (gradVf0 : Fin d → Xast d (M + 0)) :
    ∀ (t : ℝ) (g : Xast d M),
      L2 (linearizedBundle d M N hε W hC_W hγW hW q hq hT hr hs
        gradVf0).toRegularizedOperators t g = 0 :=
  fun t g =>
    linearizedOperators_L2_eq_zero d M N hε W hC_W hγW hW q hq hT
      gradVf0 t g

/-- **The reduction of non-degeneracy.** `NL_ε(t,x) ≠ 0` as soon as the concrete product does not
vanish. Together with `linearizedBundle_NL_apply` this places the whole question in
`pullbackField`, where register entry `MATH-P16-nondegeneracy` prices it. -/
theorem linearizedBundle_NL_ne_zero_of_prod_ne (d M N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T) {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (gradVf0 : Fin d → Xast d (M + 0))
    (t : ℝ) (x : Xast d M)
    (h : prodLowConcrete d M N
      (FepsTotal d M N hε W hC_W hγW hW q hq hT (physicalOf d M) x t) gradVf0 ≠ 0) :
    (linearizedBundle d M N hε W hC_W hγW hW q hq hT hr hs gradVf0).NL t x ≠ 0 := by
  rw [linearizedBundle_NL_apply]
  exact neg_ne_zero.mpr h

/-! ## Item 27 -- the headline, unconditional -/

/-- **`regularizedVP_linearized_gwp`**: the P00 headline for the **linearized** regularized
profile equation, with **no bundle hypothesis and no `hL2ceil` hypothesis**.

For horizon `T > 0` and any datum `f_in ∈ X_*` there is `f : ℝ → X_*` which starts at the datum,
is a maximal solution reaching the horizon, obeys the verbatim `eq:P00-continuation` /
`eq:P00B-global-bound` finite-interval bound, and is unique among maximal solutions with that
datum.

`regularizedVP_gwp_headline` at `linearizedBundle`, with `hL2ceil` supplied by
`hL2ceil_of_L2_zero` — which applies because `Seps := 0` makes `L₂` vanish, so the ceiling needs
no skew cancellation and no energy identity (`DEC-8` is not on this path). -/
theorem regularizedVP_linearized_gwp (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : 0 < T) {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (gradVf0 : Fin d → Xast d (M + 0)) (f_in : Xast d M) :
    ∃ f : ℝ → Xast d M,
      f 0 = f_in ∧
      AbstractODE.IsMaximalSolution
        (linearizedBundle d M N hε W hC_W hγW hW q hq hT.le hr hs gradVf0).NL T f T ∧
      (∃ C ≥ 0, ∀ t ∈ Set.Ico (0 : ℝ) T,
        ‖f t‖ ≤ (‖f_in‖ + C) * Real.exp (C * (1 +
          ‖(linearizedBundle d M N hε W hC_W hγW hW q hq hT.le hr hs
            gradVf0).physRep f_in‖))) ∧
      (∀ (g : ℝ → Xast d M) (Tmax' : ℝ), g 0 = f_in →
        AbstractODE.IsMaximalSolution
          (linearizedBundle d M N hε W hC_W hγW hW q hq hT.le hr hs gradVf0).NL T g Tmax' →
        Set.EqOn g f (Set.Ico (0 : ℝ) T)) :=
  regularizedVP_gwp_headline
    (linearizedBundle d M N hε W hC_W hγW hW q hq hT.le hr hs gradVf0) hT f_in
    (hL2ceil_of_L2_zero _
      (linearizedBundle_L2_eq_zero d M N hε W hC_W hγW hW q hq hT.le hr hs gradVf0) f_in)

end RegularizedVP
