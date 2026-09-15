import LandauDamping.RegularizedVP.Concrete.Product
import LandauDamping.RegularizedVP.Concrete.Recovery
import LandauDamping.Base.FieldTrace.PullbackField.Bounds
import LandauDamping.Base.FieldTrace.FieldBound.Assembly

/-!
# The concrete regularized field functional, and A1/A2

Layer E of `P16a` (blueprint items 22-24): the field functional `𝓕_ε[f](t)` of
`eq:P00-field-functional` as an element of the `W^{N,∞}_{z,v}` space `PhaseSupW`, and the two
imported estimates **A1** (`lem:P00-field-bound`) and **A2** built rather than assumed.

## What is constructed

`FepsConcrete … physRep x t ht` is the `PhaseSupW d N` whose underlying function is
`FieldTrace.pullbackField ε W (coeffFieldOf (physRep x)) t`, i.e. `𝓕_ε[f](t,z,v) = E_ε(t,z+tv)`
built from the coefficient field of the *physical* representative `physRep x`. Its two structure
fields are discharged from landed results:

* `smooth` from `FieldTrace.field_contDiff` composed with the affine characteristic shift
  `(z,v) ↦ z + t•v`, which is a continuous linear map, hence `C^∞`;
* `finite` from `FieldTrace.pullbackField_WNinf_bound` itself -- the bound is against
  `ENNReal.ofReal _`, which is never `⊤`.

A1 and A2 are then the same two landed bounds with their right-hand sides rewritten through the
Plancherel identities of `Base/FieldTrace/FiberSobolev/Plancherel.lean`:
`mixedL2Norm (coeffFieldOf F) = ‖F‖` turns `mixedL2Norm a` into `‖physRep x‖` **exactly**, with
no constant, and `mixedL2Norm_coeffFieldOf_sub` does the same for the difference.

## Why `t` carries a hypothesis, and what that costs

Both landed inputs are stated for `t ∈ Set.Icc 0 T`: the `t`-dependence enters through
`densityTrace ε a t k = Ĵ_ε a k (t·k)`, and the uniform mode-sum bound behind them is proved on
a bounded time interval. So `FepsConcrete` takes `T` and `ht : t ∈ Set.Icc 0 T` as arguments and
is **not** a total function of `t`.

The estimate bundle's `Feps : Xast d M → ℝ → W` field *is* total, so an instantiation must
extend this in `t`. Extending by the value at `t = 0` (i.e. using `max t 0`) is total,
continuous where the honest field is, and agrees with `eq:P00-field-functional` on `[0,T]`,
which is the only interval on which `eq:reg-profile` is posed. **That extension is deliberately
not made here**, because it is not what blocks the instantiation -- see the next section.

## The obstruction this module found: B3 is unsatisfiable in this norm, and the repair it triggered

`ImportedRegularizedEstimates` used to carry, as part of its B3 enrichment,

    Feps_continuous      : ∀ f, Continuous (fun t => Feps f t)
    Feps_jointContinuous : Continuous (Function.uncurry Feps)

**No non-constant concrete field can satisfy either**, and the reason is the sup over `v`, not
any defect of this construction. Write `𝓕_ε[f](t)(z,v) = E(z + tv)` with `E = E_ε(t,·)` the
torus field. `PhaseSupW`'s norm is a supremum over **all** `(z,v) ∈ ℝ^d × ℝ^d`, and for fixed
`t` and any `h ≠ 0` the change of variables `(z,v) ↦ (w,u) := (z + tv, hv)` is a **bijection**
of `ℝ^d × ℝ^d`, so

    ‖𝓕_ε[f](t+h) − 𝓕_ε[f](t)‖_{W^{0,∞}} = sup_{w,u} |E(w) − E(w+u)| = osc(E),

independently of `h`. The difference does not merely fail to be small -- it is bounded **below**
by the oscillation of the field, so `t ↦ Feps f t` is *nowhere* continuous unless the field is
constant in `x`, i.e. unless `Ŵ(k)ρ̂_ε(t,k) = 0` for every `k ≠ 0`.

That is a defect of the same kind as the two `P16a` had already repaired
(`DEC-P16-dt-bounded`, `DEC-P16-vector-index`): a bundle field the real object cannot satisfy,
and **stronger than the source claims** -- P00B's `prop:P00B-local-lipschitz` asserts continuity
of `(t,f) ↦ NL_ε(t,f)` into `X_*`, an *integral* norm, and never continuity of `𝓕_ε` in
`W^{N,∞}`.

**Resolved at the human gate, branch (i)**: the two fields are gone and
`ImportedRegularizedEstimates` now carries `NL_jointContinuous`, the source's clause verbatim,
in the `X_*` norm. Register entry `MATH-P16-feps-continuity` carries the proof of the negative
claim, the numerical check, and the two rejected repairs. Nothing in *this* module depended on
either form: A1 and A2 are uniform bounds on `Icc 0 T`, not continuity statements.
-/

open MeasureTheory Geometry
open CylinderFourier PeriodicBox FieldTrace CoordSobolev

namespace RegularizedVP

/-! ## The coefficient side of a physical representative -/

/-- The coefficient field of a physical representative is `L²` -- one of the two side conditions
`pullbackField_WNinf_bound` takes. -/
theorem mixedCoeffL2_coeffFieldOf_physRep {d M : ℕ} (physRep : Xast d M →L[ℂ] H_phys d)
    (x : Xast d M) : MixedCoeffL2 (coeffFieldOf (physRep x)) :=
  mixedCoeffL2_coeffFieldOf _

/-- Each velocity-frequency fibre of that coefficient field is a.e.-strongly-measurable -- the
other side condition. -/
theorem aestronglyMeasurable_coeffFieldOf_physRep {d M : ℕ}
    (physRep : Xast d M →L[ℂ] H_phys d)
    (x : Xast d M) (k : LatticeVec d) :
    AEStronglyMeasurable (coeffFieldOf (physRep x) k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  aestronglyMeasurable_coeffSlice (Fcyl d d (physRep x)) k

/-! ## Item 22 -- smoothness of the pullback field

The characteristic shift `(z,v) ↦ z + t•v` is a continuous linear map, so smoothness of the
pullback reduces to smoothness of the torus field, which is landed
(`FieldTrace.field_contDiff`). There is **no** landed regularity lemma for `pullbackField`
itself; this supplies it. -/

/-- The characteristic shift is `C^∞`: it is linear in `(z,v)` for fixed `t`. -/
theorem contDiff_charShift {d : ℕ} (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Geometry.X d × Geometry.X d => p.1 + t • p.2) :=
  contDiff_fst.add (contDiff_snd.const_smul t)

/-- **The pullback field is jointly `C^∞` in `(z,v)`.** `field_contDiff` for the torus field,
composed with the characteristic shift. -/
theorem contDiff_uncurry_pullbackField {d : ℕ} {ε : ℝ} (W : LatticeVec d → ℂ) {C_W γW : ℝ}
    (q : ℕ) (hε : 0 < ε) (hq : d < 2 * q) (T : ℝ) (hC_W : 0 < C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (a : MixedCoeffField d d)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
    (ha : MixedCoeffL2 a) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Geometry.X d × Geometry.X d => pullbackField ε W a t p.1 p.2) := by
  have hfield : ContDiff ℝ (⊤ : ℕ∞) (fun y : Geometry.X d => field ε W a t y) :=
    field_contDiff W q hε hq T hC_W hW a hmeas ha t ht ⊤
  exact hfield.comp (contDiff_charShift t)

/-! ## Item 22 -- the field functional as an element of `W^{N,∞}_{z,v}` -/

/-- **The concrete regularized field functional** (`eq:P00-field-functional`, `def:P00-field`):
`𝓕_ε[f](t,z,v) = E_ε(t, z+tv)`, as an element of the field space `PhaseSupW d N`.

The datum is the *physical* representative `physRep x` of the carrier element `x`, matching the
source, whose A1 is stated against `‖f‖_{L²_{z,v}}`. -/
noncomputable def FepsConcrete (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) (T : ℝ)
    (physRep : Xast d M →L[ℂ] H_phys d) (x : Xast d M)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : PhaseSupW d N where
  toFun := pullbackField ε W (coeffFieldOf (physRep x)) t
  smooth :=
    contDiff_uncurry_pullbackField W q hε hq T hC_W hW _
      (aestronglyMeasurable_coeffFieldOf_physRep physRep x)
      (mixedCoeffL2_coeffFieldOf_physRep physRep x) t ht
  finite := by
    obtain ⟨C, _hC, hbound⟩ := pullbackField_WNinf_bound W hε hC_W hγW hW q hq T N
    have hb := hbound (coeffFieldOf (physRep x))
      (aestronglyMeasurable_coeffFieldOf_physRep physRep x)
      (mixedCoeffL2_coeffFieldOf_physRep physRep x) t ht
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb

@[simp] theorem FepsConcrete_toFun {d M N : ℕ} {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) (T : ℝ)
    (physRep : Xast d M →L[ℂ] H_phys d) (x : Xast d M)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (FepsConcrete d M N hε W hC_W hγW hW q hq T physRep x t ht).toFun
      = pullbackField ε W (coeffFieldOf (physRep x)) t := rfl

/-! ## Item 23 -- A1, the field bound -/

/-- **A1, the field bound** (`lem:P00-field-bound`, `eq:P00-field-bound`):

    sup_{t ∈ [0,T]} ‖𝓕_ε[f](t)‖_{W^{N,∞}_{z,v}} ≤ C_{ε,N,T} ‖f‖_{L²_{z,v}} .

The constant is bound **outside** the quantifier over `(x,t)`, as `AGENTS.md` requires and as
the source states it. The right-hand side is `‖physRep x‖` *exactly*, with no constant, because
`FieldTrace.mixedL2Norm_coeffFieldOf` is an identity with Plancherel constant `1`. -/
theorem FepsConcrete_norm_le (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) (T : ℝ) (physRep : Xast d M →L[ℂ] H_phys d) :
    ∃ C ≥ 0, ∀ (x : Xast d M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
      ‖FepsConcrete d M N hε W hC_W hγW hW q hq T physRep x t ht‖ ≤ C * ‖physRep x‖ := by
  obtain ⟨C, hCpos, hbound⟩ := pullbackField_WNinf_bound W hε hC_W hγW hW q hq T N
  refine ⟨C, hCpos.le, fun x t ht => ?_⟩
  have hb := hbound (coeffFieldOf (physRep x))
    (aestronglyMeasurable_coeffFieldOf_physRep physRep x)
    (mixedCoeffL2_coeffFieldOf_physRep physRep x) t ht
  rw [mixedL2Norm_coeffFieldOf] at hb
  rw [PhaseSupW.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb

/-! ## Item 24 -- A2, the field difference bound -/

/-- The underlying function of a difference of field elements is the pointwise difference. -/
theorem FepsConcrete_sub_toFun {d M N : ℕ} {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) (T : ℝ)
    (physRep : Xast d M →L[ℂ] H_phys d) (x y : Xast d M)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (FepsConcrete d M N hε W hC_W hγW hW q hq T physRep x t ht
        - FepsConcrete d M N hε W hC_W hγW hW q hq T physRep y t ht).toFun
      = fun z v => pullbackField ε W (coeffFieldOf (physRep x)) t z v
          - pullbackField ε W (coeffFieldOf (physRep y)) t z v := by
  rw [sub_eq_add_neg, PhaseSupW.add_toFun, PhaseSupW.neg_toFun]
  funext z v
  simp [sub_eq_add_neg]

/-- **A2, the field difference bound**:

    sup_{t ∈ [0,T]} ‖𝓕_ε[f](t) − 𝓕_ε[g](t)‖_{W^{N,∞}_{z,v}} ≤ C_{ε,N,T} ‖f − g‖_{L²_{z,v}} .

Same constant and same quantifier order as A1. The right-hand side is `‖physRep (x − y)‖`
exactly: `mixedL2Norm_coeffFieldOf_sub` is the difference form of the Plancherel identity, and
`physRep` is linear. -/
theorem FepsConcrete_diff_norm_le (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) (T : ℝ) (physRep : Xast d M →L[ℂ] H_phys d) :
    ∃ C ≥ 0, ∀ (x y : Xast d M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
      ‖FepsConcrete d M N hε W hC_W hγW hW q hq T physRep x t ht
          - FepsConcrete d M N hε W hC_W hγW hW q hq T physRep y t ht‖
        ≤ C * ‖physRep (x - y)‖ := by
  obtain ⟨C, hCpos, hbound⟩ := pullbackField_lipschitz_diff W hε hC_W hγW hW q hq T N
  refine ⟨C, hCpos.le, fun x y t ht => ?_⟩
  have hb := hbound (coeffFieldOf (physRep x)) (coeffFieldOf (physRep y))
    (aestronglyMeasurable_coeffFieldOf_physRep physRep x)
    (mixedCoeffL2_coeffFieldOf_physRep physRep x)
    (aestronglyMeasurable_coeffFieldOf_physRep physRep y)
    (mixedCoeffL2_coeffFieldOf_physRep physRep y) t ht
  rw [mixedL2Norm_coeffFieldOf_sub, ← map_sub physRep] at hb
  rw [PhaseSupW.norm_def,
    FepsConcrete_sub_toFun hε W hC_W hγW hW q hq T physRep x y t ht]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb

end RegularizedVP
