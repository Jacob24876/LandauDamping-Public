import LandauDamping.RegularizedVP.SkewCancellation
import AnalysisBase.HarmonicAnalysis.Cylinder.Internal.TorusBox

/-!
# A measurable section of the `2π`-cover, and periodic descent along it

Layer D of `P16a`, first half (blueprint items 14-18), and the resolution of gate **G4**
in branch **(b)**.

## The problem

The regularized field is a function on the `2π`-cover: `FieldTrace.pullbackField` takes
arguments in `Geometry.X d × Geometry.X d = (Fin d → ℝ)²`, because that is where
`fourierMode k x = (2π)^{-d/2} e^{ik·x}` and the `z + t•v` characteristic shift live. The
carrier lives on `ZV d = CylinderFourier.Cylinder d d`, whose position factor is the
*quotient* `UnitAddTorus (Fin d)`. To multiply a field by a carrier element -- which is what
the tame product `prodLow` of `eq:P00-product` does -- one of the two has to move.

## Why a section and not a quotient descent

Gate G4 offered two routes. **(a) Quotient descent**: build the torus-side field from the
`2π`-periodicity of the cover-side field by `Function.Periodic.lift`, `d`-fold. Faithful, but
Mathlib's `Periodic.lift` is one-dimensional and the `d`-fold lift over a `Pi` type is fiddly.
**(b) A measurable section**, taken here: `boxSection` picks the representative in
`[0,2π)^d` using `AddCircle.equivIco`, and `prodLow` is defined as an `Lp` class of a product
evaluated along it. **An `Lp` class needs only measurability of the section, never
continuity** -- and `boxSection` is discontinuous at the seam, unavoidably, since a continuous
global section of a nontrivial cover does not exist.

The price is that `a ∘ boxSection` is only *a priori* some measurable representative of `a`.
`apply_boxSection_eq_of_zPeriodicLift` (item 18) is what removes the "a priori": for a
`2π`-periodic `a` the value along the section agrees with the value at **any** other lift of
the same torus point, so `a ∘ boxSection` **is** the honest descent, everywhere and not merely
a.e. The concrete field is `2π`-periodic (it is a finite Fourier sum), so that hypothesis is
free where it is used.

## The period is `2π`, not `1`

Decision `D4`: the character normalization `fourierMode k x = (2π)^{-d/2}e^{ik·x}` is pinned
by P00A, so every lift in this development is `2π`-periodic and
`RegularizedVP.fundamentalDomain d (2 * Real.pi)` is the cell. `boxSection`'s range is exactly
that cell (item 16). The underlying `SkewCancellation` layer is already `P`-parameterized, so
nothing there needs changing; what *is* hardcoded at `P = 1` is `L2SkewBridgeData`, which is
`P16b` item 34.
-/

open MeasureTheory Geometry
open CylinderFourier

namespace RegularizedVP

variable {d : ℕ}

/-! ## Item 14 -- the section -/

/-- The **`Ico` representative** of a point of the unit additive circle, scaled to `[0, 2π)`.

`AddCircle.equivIco (1:ℝ) 0` is Mathlib's canonical section of `ℝ ⧸ ℤ → [0,1)`; multiplying by
`2π` moves it to the period this development uses (`D4`). -/
noncomputable def circleRep (y : UnitAddCircle) : ℝ :=
  2 * Real.pi * ((AddCircle.equivIco (1 : ℝ) 0 y : ℝ))

theorem circleRep_def (y : UnitAddCircle) :
    circleRep y = 2 * Real.pi * ((AddCircle.equivIco (1 : ℝ) 0 y : ℝ)) := rfl

/-- The `Ico` representative lies in `[0,1)` before scaling. -/
theorem equivIco_mem_Ico (y : UnitAddCircle) :
    ((AddCircle.equivIco (1 : ℝ) 0 y : ℝ)) ∈ Set.Ico (0 : ℝ) 1 := by
  have h := (AddCircle.equivIco (1 : ℝ) 0 y).2
  simpa using h

theorem circleRep_nonneg (y : UnitAddCircle) : 0 ≤ circleRep y := by
  have h := (equivIco_mem_Ico y).1
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  exact mul_nonneg hpi h

theorem circleRep_lt (y : UnitAddCircle) : circleRep y < 2 * Real.pi := by
  have h := (equivIco_mem_Ico y).2
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  calc circleRep y = 2 * Real.pi * ((AddCircle.equivIco (1 : ℝ) 0 y : ℝ)) := rfl
    _ < 2 * Real.pi * 1 := mul_lt_mul_of_pos_left h hpi
    _ = 2 * Real.pi := by ring

/-- The representative really represents: pushing it back through `boxToTorus` -- which divides
by `2π` and quotients -- returns the point it came from. -/
theorem boxToTorus_circleRep (y : UnitAddCircle) :
    ((circleRep y / (2 * Real.pi) : ℝ) : UnitAddCircle) = y := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hdiv : circleRep y / (2 * Real.pi) = ((AddCircle.equivIco (1 : ℝ) 0 y : ℝ)) := by
    rw [circleRep_def]
    field_simp
  rw [hdiv]
  exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply y

/-- **A measurable section of the `2π`-cover** `X d × X d → Cylinder d d`.

Position is sent to its `[0,2π)` representative coordinatewise; velocity is the identity (the
velocity factor of `Cylinder d d` is already `EuclideanSpace ℝ (Fin d)`, which is `Fin d → ℝ`
as a type, and only the norm differs). No continuity is claimed and none is available: a
continuous global section of a nontrivial cover does not exist. -/
noncomputable def boxSection (d : ℕ) : Cylinder d d → Geometry.X d × Geometry.X d :=
  fun p => (fun j => circleRep (p.1 j), fun j => p.2 j)

@[simp] theorem boxSection_fst (p : Cylinder d d) (j : Fin d) :
    (boxSection d p).1 j = circleRep (p.1 j) := rfl

@[simp] theorem boxSection_snd (p : Cylinder d d) (j : Fin d) :
    (boxSection d p).2 j = p.2 j := rfl

/-! ## Item 15 -- measurability -/

/-- The `Ico` representative is measurable. `AddCircle.measurableEquivIco` is the measurable
equivalence `AddCircle T ≃ᵐ Ico a (a+T)`; there is no bare `measurable_toIcoMod` in Mathlib, so
this goes through the bundled equivalence. -/
theorem measurable_circleRep : Measurable circleRep := by
  have h : Measurable fun y : UnitAddCircle => ((AddCircle.equivIco (1 : ℝ) 0 y : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  exact h.const_mul _

/-- **Item 15.** The section is measurable -- the only regularity an `Lp` class needs. -/
theorem measurable_boxSection (d : ℕ) : Measurable (boxSection d) := by
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_lambda _ fun j =>
      measurable_circleRep.comp ((measurable_pi_apply j).comp measurable_fst)
  · -- the velocity factor of `Cylinder d d` is `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)`,
    -- so the coordinate map factors through `WithLp.ofLp`
    exact measurable_pi_lambda _ fun j =>
      (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd)

/-! ## Item 16 -- the range is the fundamental domain -/

/-- **Item 16.** The section lands in the `2π` fundamental cell
`fundamentalDomain d (2π) = Ico 0 (2π) ×ˢ univ`.

**Requires `0 < d`.** In the `Pi` order `x < y` unfolds to `x ≤ y ∧ ¬ y ≤ x`, and at `d = 0`
the type `X 0` is a singleton, so `Set.Ico` is *empty* and the statement is false rather than
vacuous. This is the `d = 0` hazard `run_acceleration.md` §3.8 records; every statement from
here on carries `0 < d`. -/
theorem boxSection_mem_fundamentalDomain (hd : 0 < d) (p : Cylinder d d) :
    boxSection d p ∈ fundamentalDomain d (2 * Real.pi) := by
  refine Set.mk_mem_prod ?_ (Set.mem_univ _)
  refine Set.mem_Ico.mpr ⟨fun j => circleRep_nonneg _, ?_⟩
  refine lt_of_le_of_ne (fun j => (circleRep_lt (p.1 j)).le) ?_
  intro hEq
  exact absurd (congrFun hEq (⟨0, hd⟩ : Fin d)) (circleRep_lt (p.1 ⟨0, hd⟩)).ne

/-! ## Item 17 -- it really is a section -/

/-- **Item 17.** `boxToTorus ∘ (boxSection ·).1 = id`: the section is a genuine right inverse
of the covering map.

The blueprint stated this as `fun j => boxToTorus ((boxSection d p).1 j) = p.1`, which is
ill-typed -- `Internal.TorusBox.boxToTorus` consumes a whole vector `X d`, not a coordinate --
so the statement is corrected to apply it once, to the whole position vector. -/
theorem boxToTorus_boxSection (d : ℕ) (p : Cylinder d d) :
    Internal.TorusBox.boxToTorus (boxSection d p).1 = p.1 := by
  funext i
  change ((circleRep (p.1 i) / (2 * Real.pi) : ℝ) : UnitAddCircle) = p.1 i
  exact boxToTorus_circleRep (p.1 i)

/-! ## Item 18 -- periodic descent along the section

The section is only *a priori* a choice of representative. For a `2π`-periodic lift it is not a
choice at all: the value along the section equals the value at any other lift of the same torus
point. That is what makes `a ∘ boxSection` the honest descent rather than one representative of
it, and it is the only place in Layer D where periodicity is used.

The route is the obvious one and needs three steps: extend `ZPeriodicLift`'s single-`P` shift to
an arbitrary **integer** multiple, then to a shift in every coordinate at once, then identify
"same image under `boxToTorus`" with "differ by such a shift". -/

/-- `ZPeriodicLift` extended to **natural** multiples of the period, one coordinate at a time.
`ZPeriodicLift` gives only the single `+P` shift; this is the obvious induction. -/
theorem zPeriodicLift_nat (P : ℝ) {u : Geometry.X d → Geometry.X d → ℂ}
    (hper : ZPeriodicLift P u) (j : Fin d) (n : ℕ) (z v : Geometry.X d) :
    u (z + Pi.single j ((n : ℝ) * P)) v = u z v := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hsplit : (Pi.single j (((n + 1 : ℕ) : ℝ) * P) : Geometry.X d)
          = (Pi.single j ((n : ℝ) * P) : Geometry.X d) + (Pi.single j P : Geometry.X d) := by
        rw [← Pi.single_add (f := fun _ : Fin d => ℝ)]
        congr 1
        push_cast
        ring
      rw [hsplit, ← add_assoc, hper, ih]

/-- `ZPeriodicLift` extended to **integer** multiples of the period, one coordinate at a time.

The negative direction is not a second induction: shifting a negative multiple and then the
matching positive multiple returns to the start, so `zPeriodicLift_nat` applied at that shifted
point already gives it. -/
theorem zPeriodicLift_int (P : ℝ) {u : Geometry.X d → Geometry.X d → ℂ}
    (hper : ZPeriodicLift P u) (j : Fin d) (m : ℤ) (z v : Geometry.X d) :
    u (z + Pi.single j ((m : ℝ) * P)) v = u z v := by
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg m
  · subst hn
    simpa using zPeriodicLift_nat P hper j n z v
  · subst hn
    have hback : (z + Pi.single j (((-(n : ℤ) : ℤ) : ℝ) * P)) + Pi.single j ((n : ℝ) * P) = z := by
      rw [add_assoc, ← Pi.single_add]
      push_cast
      simp
    calc u (z + Pi.single j (((-(n : ℤ) : ℤ) : ℝ) * P)) v
        = u ((z + Pi.single j (((-(n : ℤ) : ℤ) : ℝ) * P)) + Pi.single j ((n : ℝ) * P)) v :=
          (zPeriodicLift_nat P hper j n _ v).symm
      _ = u z v := by rw [hback]

/-- `ZPeriodicLift` extended to a simultaneous integer shift in every coordinate. Induction on
the `Finset`, each step being `zPeriodicLift_int`. -/
theorem zPeriodicLift_finsetSum (P : ℝ) {u : Geometry.X d → Geometry.X d → ℂ}
    (hper : ZPeriodicLift P u) (m : Fin d → ℤ) (s : Finset (Fin d)) (z v : Geometry.X d) :
    u (z + ∑ i ∈ s, (Pi.single i ((m i : ℝ) * P) : Geometry.X d)) v = u z v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hreassoc :
          z + ((Pi.single a ((m a : ℝ) * P) : Geometry.X d)
              + ∑ i ∈ s, (Pi.single i ((m i : ℝ) * P) : Geometry.X d))
            = (z + ∑ i ∈ s, (Pi.single i ((m i : ℝ) * P) : Geometry.X d))
              + (Pi.single a ((m a : ℝ) * P) : Geometry.X d) := by
        abel
      rw [hreassoc, zPeriodicLift_int P hper a (m a), ih]

/-- Two lifts of the same torus point differ by an integer multiple of `2π` in each coordinate.

The `AddCircle` half is `AddCircle.coe_eq_zero_iff` applied to the difference; the vector half is
`Finset.univ_sum_single`, which turns the coordinatewise integers into a single `∑ i, Pi.single i`
shift. -/
theorem exists_intShift_of_boxToTorus_eq {z z' : Geometry.X d}
    (h : Internal.TorusBox.boxToTorus z = Internal.TorusBox.boxToTorus z') :
    ∃ m : Fin d → ℤ,
      z' = z + ∑ i, (Pi.single i ((m i : ℝ) * (2 * Real.pi)) : Geometry.X d) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hcoord : ∀ i : Fin d, ∃ n : ℤ, z' i - z i = (n : ℝ) * (2 * Real.pi) := by
    intro i
    have hi : ((z i / (2 * Real.pi) : ℝ) : UnitAddCircle)
        = ((z' i / (2 * Real.pi) : ℝ) : UnitAddCircle) := congrFun h i
    have hzero : ((z' i / (2 * Real.pi) - z i / (2 * Real.pi) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, ← hi, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
    refine ⟨n, ?_⟩
    have hn' : (n : ℝ) = z' i / (2 * Real.pi) - z i / (2 * Real.pi) := by
      simpa using hn
    field_simp at hn' ⊢
    linarith [hn']
  choose m hm using hcoord
  refine ⟨m, ?_⟩
  have hsum : (∑ i, (Pi.single i ((m i : ℝ) * (2 * Real.pi)) : Geometry.X d))
      = fun i => (m i : ℝ) * (2 * Real.pi) :=
    Finset.univ_sum_single _
  rw [hsum]
  funext i
  have := hm i
  simp only [Pi.add_apply]
  linarith [this]

/-- **Item 18 -- periodic descent along the section.**

For a `2π`-periodic lift `u`, the value along `boxSection` agrees with the value at **any** other
lift of the same torus point. So `u ∘ boxSection` is not one representative of the descent of `u`
but *the* descent, pointwise and not merely a.e.

This is the only place in Layer D where periodicity is used, and it is what makes the
measurable-section route (gate G4 branch (b)) faithful rather than merely well typed. -/
theorem apply_boxSection_eq_of_zPeriodicLift {u : Geometry.X d → Geometry.X d → ℂ}
    (hper : ZPeriodicLift (2 * Real.pi) u) (p : Cylinder d d) (z : Geometry.X d)
    (hz : Internal.TorusBox.boxToTorus z = p.1) (v : Geometry.X d) :
    u (boxSection d p).1 v = u z v := by
  obtain ⟨m, hm⟩ := exists_intShift_of_boxToTorus_eq
    (z := z) (z' := (boxSection d p).1) (by rw [hz, boxToTorus_boxSection])
  rw [hm]
  exact zPeriodicLift_finsetSum (2 * Real.pi) hper m Finset.univ z v

end RegularizedVP
