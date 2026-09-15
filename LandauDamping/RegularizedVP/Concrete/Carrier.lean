import LandauDamping.RegularizedVP.CarrierBridge
import LandauDamping.Base.FieldTrace.FiberSobolev.Plancherel

/-!
# The carrier ↔ coefficient bridge, hypothesis-free

Layer A of `P16a` (`_formalization/p16_regularized_bundle_instantiation.blueprint.md`,
items 4-8b): the graph operators `A_α` bundled as continuous linear maps, the
coefficient field of a carrier element, and the **exact** Plancherel identity
between the coefficient norm and the carrier's own `L²` norm.

## What this module is for, and why it is three lines of mathematics

The `FieldTrace`/`FiberSobolev` layer bounds a field against
`FieldTrace.mixedL2Norm (coeffFieldOf F)` for `F : CylinderL2 d d`
(`pullbackField_WNinf_bound`); the `X_*` carrier of `Carrier/Graph.lean` is a
weighted `L²` on `ZV d`. Connecting them used to be impossible at the term level:
`ZV d` and `Cylinder d d` are the same `abbrev`, but the position factor carried two
competing `MeasureSpace UnitAddCircle` paths, so `Lp ℂ 2 (volume : Measure (ZV d))`
and `CylinderL2 d d` differed by an instance argument. That is register entry
`MATH-torus-instance`, and every statement in `Gevrey/CarrierDomination.lean` and
`Gevrey/XastBridge/Domination.lean` that needed the bridge carried an unprovable
real-number hypothesis `hF : ∀ α ∈ 𝒜, ‖A_α x‖ = ‖F α‖` in its place.

Item 1 of `P16a` pinned the carrier's base measure to
`CylinderFourier.cylinderMeasure d d`, which is instance-free by construction. So
`A_α` now lands in `CylinderL2 d d` on the nose, and:

* `mixedL2Norm_coeffOfXast` is `FieldTrace.mixedL2Norm_coeffFieldOf` applied
  directly -- an identity with constant `1` (`eq:P00-parseval` in this framework's
  normalization), not a domination;
* `hF_of_coeffOfXast` is `fun _ _ => rfl`, which is what
  `xast_normSq_le_Ener_eps_sq_of_carrier` uses to give `MATH-xast-ener`'s headline
  its first instance with no instance-diamond hypothesis at all.

## What is *not* claimed

`coeffOfXast d M (x - y) = coeffOfXast d M x - coeffOfXast d M y` is **false** as an
equation of functions: `coeffFieldOf` reads the `Lp` *representative* of `Fcyl`, and an
`Lp` coercion is additive only a.e. The usable difference statement is
`mixedL2Norm_coeffOfXast_sub`, which is an identity between the two *norms*; see
`FieldTrace.mixedL2Norm_coeffFieldOf_sub`. This is a correction to the blueprint's
item 8, recorded on this module's page.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped BigOperators

namespace RegularizedVP

/-! ## Item 4 -- `A_α` as a continuous linear map -/

/-- **The graph operator `A_α` as a bounded linear map** `X_* →L[ℂ] CylinderL2 d d`,
for `α` in the velocity index set `𝒜`.

Additivity and homogeneity are `Aalpha_add` / `Aalpha_smul`; the operator bound is
`norm_Aalpha_le`, which gives the bound with constant `1` (`eq:P00B-Xast-norm`'s single
summand against the whole sum). Bundling is what lets the physical recovery of Layer C
be a `ContinuousLinearMap` composite rather than a bare function. -/
noncomputable def AalphaCLM (d M : ℕ) {α : Fin d → ℕ} (hα : α ∈ Aindex d M) :
    Xast d M →L[ℂ] CylinderL2 d d :=
  LinearMap.mkContinuous
    { toFun := fun x => Aalpha d M α x
      map_add' := Aalpha_add d M α
      map_smul' := Aalpha_smul d M α } 1
    (fun x => by simpa using norm_Aalpha_le d M hα x)

@[simp] theorem AalphaCLM_apply (d M : ℕ) {α : Fin d → ℕ} (hα : α ∈ Aindex d M)
    (x : Xast d M) : AalphaCLM d M hα x = Aalpha d M α x := rfl

/-- The bundled graph operator is a contraction: operator norm at most `1`. -/
theorem opNorm_AalphaCLM_le_one (d M : ℕ) {α : Fin d → ℕ} (hα : α ∈ Aindex d M) :
    ‖AalphaCLM d M hα‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ## Items 5-7 -- the coefficient field of a carrier element -/

/-- The **coefficient field** of a carrier element: the mixed Fourier coefficients of
its `α = 0` graph image `A₀ x`, which in the `g`-parametrization is the carrier element
read as an unweighted `L²` function.

`A₀ = ` multiplication by `v^0 = 1`, so this is exactly the inclusion
`L²(μ_M) ↪ L²(μ_phys)` followed by the base's mixed Fourier transform. -/
noncomputable def coeffOfXast (d M : ℕ) (x : Xast d M) : FieldTrace.MixedCoeffField d d :=
  FieldTrace.coeffFieldOf (Aalpha d M 0 x)

theorem coeffOfXast_def (d M : ℕ) (x : Xast d M) :
    coeffOfXast d M x = FieldTrace.coeffFieldOf (Aalpha d M 0 x) := rfl

/-- **`eq:P00-parseval` on the carrier** -- the whole of the carrier ↔ coefficient
bridge, with constant `1`.

`FieldTrace.mixedL2Norm_coeffFieldOf` after item 1 makes the two types agree. This is an
**identity**, not a domination: the framework's Plancherel constant is `1`, so the
source's `c_d` does not appear. -/
theorem mixedL2Norm_coeffOfXast (d M : ℕ) (x : Xast d M) :
    FieldTrace.mixedL2Norm (coeffOfXast d M x) = ‖Aalpha d M 0 x‖ :=
  FieldTrace.mixedL2Norm_coeffFieldOf _

/-- The coefficient field of a carrier element is `L²` -- one of the two side hypotheses
`FieldTrace.pullbackField_WNinf_bound` takes. -/
theorem mixedCoeffL2_coeffOfXast (d M : ℕ) (x : Xast d M) :
    FieldTrace.MixedCoeffL2 (coeffOfXast d M x) :=
  FieldTrace.mixedCoeffL2_coeffFieldOf _

/-- Each velocity-frequency fibre of the coefficient field is a.e.-strongly-measurable --
the other side hypothesis of `FieldTrace.pullbackField_WNinf_bound`.

The fibre is a slice of an `Lp` element of `CoeffL2 d d`, so this is
`CylinderFourier.aestronglyMeasurable_coeffSlice`. -/
theorem aestronglyMeasurable_coeffOfXast (d M : ℕ) (x : Xast d M) (k : LatticeVec d) :
    AEStronglyMeasurable (coeffOfXast d M x k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  aestronglyMeasurable_coeffSlice (Fcyl d d (Aalpha d M 0 x)) k

/-! ## Item 8 -- the difference form (corrected: a norm identity, not a pointwise one) -/

/-- `A₀` is additive on the carrier, as a `ContinuousLinearMap` consequence. -/
theorem Aalpha_zero_sub (d M : ℕ) (x y : Xast d M) :
    Aalpha d M 0 (x - y) = Aalpha d M 0 x - Aalpha d M 0 y := by
  have h := map_sub (AalphaCLM d M (zero_mem_Aindex d M)) x y
  simpa using h

/-- **The difference form of the carrier bridge.** The coefficient norm of the *pointwise*
difference of two carrier elements' coefficient fields equals the carrier's `A₀`-norm of
their difference.

Stated on the norms rather than pointwise, because `coeffOfXast` reads an `Lp`
representative and so is additive only a.e.; see the module docstring. This is the shape
`FieldTrace.pullbackField_lipschitz_diff` consumes. -/
theorem mixedL2Norm_coeffOfXast_sub (d M : ℕ) (x y : Xast d M) :
    FieldTrace.mixedL2Norm (coeffOfXast d M x - coeffOfXast d M y)
      = ‖Aalpha d M 0 (x - y)‖ := by
  rw [coeffOfXast_def, coeffOfXast_def, FieldTrace.mixedL2Norm_coeffFieldOf_sub,
    Aalpha_zero_sub]

/-! ## Item 8b -- the `hF` idiom becomes `rfl` -/

end RegularizedVP

namespace LandauDamping

open CylinderFourier

/-- **Item 8b -- the instance-diamond hypothesis evaporates.**

`Gevrey/CarrierDomination.lean` and `Gevrey/XastBridge/Domination.lean` state their
carrier-side dominations over an abstract cylinder-side moment family `F` with
`hF : ∀ α ∈ 𝒜, ‖A_α x‖ = ‖F α‖`, because on the pre-`P16a` instance paths
`F α = A_α x` did not typecheck (`MATH-torus-instance`). After `P16a` item 1 the two
spaces are the same type, so at `F := fun α => Aalpha d M α x` the hypothesis is `rfl`
and carries no mathematical content at all -- which is exactly what those modules'
docstrings predicted.

This is not a re-proof of anything; it is the certificate that the hypothesis was a type
mismatch and not a gap. -/
theorem hF_of_coeffOfXast (d M : ℕ) (x : RegularizedVP.Xast d M) :
    ∀ α ∈ RegularizedVP.Aindex d M,
      ‖RegularizedVP.Aalpha d M α x‖
        = ‖(RegularizedVP.Aalpha d M α x : CylinderL2 d d)‖ :=
  fun _ _ => rfl

end LandauDamping
