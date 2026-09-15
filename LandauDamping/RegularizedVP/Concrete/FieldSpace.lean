import Mathlib
import LandauDamping.Base.CoordSobolev.Linearity

/-!
# `W^{N,∞}_{z,v}` as a concrete `ℂ`-normed space

P00 item 9 of `_formalization/p16_regularized_bundle_instantiation.blueprint.md`: the field-space
parameter `W` of `RegularizedVP.ImportedRegularizedEstimates` is an abstract
`NormedAddCommGroup` + `NormedSpace ℂ`, and nothing in either repository bundles the source's
`W^{N,∞}_{z,v}` as one. `CoordSobolev.phaseSupSobolevNorm` is an `ℝ≥0∞`-valued functional on the
**raw** type `X d → X d → (Fin d → ℂ)`; this module cuts out the subtype on which it is a norm and
proves it is one.

## The carrier requires `C^∞`, and that is a recorded divergence

`iteratedPhaseDeriv` is built from `CoordSobolev.coordDerivX`, i.e. from `fderiv`, which returns
the junk value `0` at a non-differentiable point. So `iteratedPhaseDeriv α β (g + h)` is **not**
`iteratedPhaseDeriv α β g + iteratedPhaseDeriv α β h` in general, and the triangle inequality for
`phaseSupSobolevNorm` fails on non-differentiable elements. The structure therefore carries a
`smooth` field alongside the finiteness field.

The source's `W^{N,∞}_{z,v}` is the space of functions with `N` bounded derivatives, so
`PhaseSupW d N` is narrower — recorded as the `partial` `alignment:` row for `def:P00-Xast` on this
module's page. It costs nothing where it is used: for `ε > 0` the concrete field is a finite
trigonometric polynomial (`FieldTrace.finite_support_Pieps`), hence `C^∞`.

## Interval and regime

Every `d` and every order `N`, including `d = 0` and `N = 0`. Nothing here is an inequality in a
parameter; the only estimate is `norm_apply_le`, valid at every `(z, v)` and every component `j`.

## What the bundle actually consumes

Exactly two things: the `NormedAddCommGroup`/`NormedSpace ℂ` pair (so that `prodLowL` can be a
continuous bilinear map and `Feps` can be normed), and `norm_apply_le` — the pointwise bound that
`A4`'s tame-product estimate integrates against. Everything else here exists to build those.
-/

open Geometry
open scoped BigOperators ContDiff ENNReal NNReal

namespace RegularizedVP

/-- **`W^{N,∞}_{z,v}`** (`def:P00-Xast`): a `ℂ^d`-valued phase-space field with all derivatives of
total order `≤ N` bounded, carried as a structure over its underlying function.

Three fields:
* `toFun` — the field `(z, v) ↦ E(z, v) ∈ ℂ^d` on the `2π`-cover `X d × X d`;
* `smooth` — joint `C^∞` regularity of the **uncurried** function. This is the divergence from the
  source (which asks only for `N` bounded derivatives) and it is forced: `phaseSupSobolevNorm` is
  built from the junk-tolerant `fderiv`, so its triangle inequality is false without it;
* `finite` — the `W^{N,∞}_{z,v}` norm is not `⊤`.

`Geometry.X d = Fin d → ℝ` carries the **sup** norm, and so does the target `Fin d → ℂ`; the norm
below is therefore a sup over derivative order, over phase space, and over the vector index. -/
structure PhaseSupW (d N : ℕ) where
  /-- The underlying `ℂ^d`-valued phase-space field. -/
  toFun : Geometry.X d → Geometry.X d → (Fin d → ℂ)
  /-- Joint `C^∞` regularity of the uncurried field -- see the structure docstring. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : Geometry.X d × Geometry.X d => toFun p.1 p.2)
  /-- Finiteness of the `W^{N,∞}_{z,v}` norm. -/
  finite : CoordSobolev.phaseSupSobolevNorm N toFun ≠ ⊤

namespace PhaseSupW

variable {d N : ℕ}

/-- A `PhaseSupW` is determined by its underlying function: the other two fields are propositions,
hence proof-irrelevant. -/
@[ext]
theorem ext {a b : PhaseSupW d N} (h : a.toFun = b.toFun) : a = b := by
  cases a
  cases b
  subst h
  rfl

/-- `toFun` is injective, the function form of `PhaseSupW.ext`. -/
theorem toFun_injective : Function.Injective (fun a : PhaseSupW d N => a.toFun) :=
  fun _ _ h => ext h

/-- The `smooth` field in the `Function.uncurry` spelling that `Base/CoordSobolev/Linearity.lean`
states its linearity lemmas in. The two are the same term. -/
theorem contDiff_uncurry (a : PhaseSupW d N) : ContDiff ℝ ∞ (Function.uncurry a.toFun) :=
  a.smooth

/-! ## The `ℂ`-module structure

Componentwise, with each closure obligation discharged from `ContDiff` algebra and from the norm
axioms of `Base/CoordSobolev/Linearity.lean`. -/

instance instZero : Zero (PhaseSupW d N) where
  zero :=
    { toFun := 0
      smooth := contDiff_const
      finite := by
        rw [CoordSobolev.phaseSupSobolevNorm_zero]
        exact ENNReal.zero_ne_top }

instance instAdd : Add (PhaseSupW d N) where
  add a b :=
    { toFun := a.toFun + b.toFun
      smooth := by
        have h : (fun p : Geometry.X d × Geometry.X d => (a.toFun + b.toFun) p.1 p.2)
            = fun p : Geometry.X d × Geometry.X d =>
                Function.uncurry a.toFun p + Function.uncurry b.toFun p := rfl
        rw [h]
        exact a.contDiff_uncurry.add b.contDiff_uncurry
      finite :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨a.finite, b.finite⟩)
          (CoordSobolev.phaseSupSobolevNorm_add_le a.contDiff_uncurry b.contDiff_uncurry) }

instance instNeg : Neg (PhaseSupW d N) where
  neg a :=
    { toFun := -a.toFun
      smooth := by
        have h : (fun p : Geometry.X d × Geometry.X d => (-a.toFun) p.1 p.2)
            = fun p : Geometry.X d × Geometry.X d => -Function.uncurry a.toFun p := rfl
        rw [h]
        exact a.contDiff_uncurry.neg
      finite := by
        rw [CoordSobolev.phaseSupSobolevNorm_neg a.contDiff_uncurry]
        exact a.finite }

instance instSMul : SMul ℂ (PhaseSupW d N) where
  smul c a :=
    { toFun := c • a.toFun
      smooth := by
        have h : (fun p : Geometry.X d × Geometry.X d => (c • a.toFun) p.1 p.2)
            = fun p : Geometry.X d × Geometry.X d => c • Function.uncurry a.toFun p := rfl
        rw [h]
        exact a.contDiff_uncurry.const_smul c
      finite := by
        rw [CoordSobolev.phaseSupSobolevNorm_complex_smul c a.contDiff_uncurry]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top a.finite }

@[simp] theorem zero_toFun : (0 : PhaseSupW d N).toFun = 0 := rfl

@[simp] theorem add_toFun (a b : PhaseSupW d N) : (a + b).toFun = a.toFun + b.toFun := rfl

@[simp] theorem neg_toFun (a : PhaseSupW d N) : (-a).toFun = -a.toFun := rfl

@[simp] theorem smul_toFun (c : ℂ) (a : PhaseSupW d N) : (c • a).toFun = c • a.toFun := rfl

instance instAddCommGroup : AddCommGroup (PhaseSupW d N) where
  add := (· + ·)
  add_assoc a b c := ext (add_assoc a.toFun b.toFun c.toFun)
  zero := 0
  zero_add a := ext (zero_add a.toFun)
  add_zero a := ext (add_zero a.toFun)
  neg a := -a
  sub a b := a + -b
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.toFun)
  add_comm a b := ext (add_comm a.toFun b.toFun)

instance instModule : Module ℂ (PhaseSupW d N) where
  smul := (· • ·)
  one_smul a := ext (one_smul ℂ a.toFun)
  mul_smul c c' a := ext (mul_smul c c' a.toFun)
  smul_zero c := ext (smul_zero c)
  smul_add c a b := ext (smul_add c a.toFun b.toFun)
  add_smul c c' a := ext (add_smul c c' a.toFun)
  zero_smul a := ext (zero_smul ℂ a.toFun)

/-! ## The norm -/

/-- The `W^{N,∞}_{z,v}` norm of `PhaseSupW d N`, bundled as an `AddGroupNorm`:
`‖a‖ = (phaseSupSobolevNorm N a.toFun).toReal`.

The three axioms are exactly the three theorems of `Base/CoordSobolev/Linearity.lean`, descended
from `ℝ≥0∞` under the carrier's own `finite` field:
`phaseSupSobolevNorm_zero`, `phaseSupSobolevNorm_add_le`, `phaseSupSobolevNorm_neg`, and
`phaseSupSobolevNorm_eq_zero_iff` for definiteness. -/
noncomputable def normAux (d N : ℕ) : AddGroupNorm (PhaseSupW d N) where
  toFun a := (CoordSobolev.phaseSupSobolevNorm N a.toFun).toReal
  map_zero' := by
    change (CoordSobolev.phaseSupSobolevNorm N (0 : PhaseSupW d N).toFun).toReal = 0
    rw [zero_toFun, CoordSobolev.phaseSupSobolevNorm_zero, ENNReal.toReal_zero]
  add_le' a b := by
    have hle := CoordSobolev.phaseSupSobolevNorm_add_le (N := N)
      a.contDiff_uncurry b.contDiff_uncurry
    have hne : CoordSobolev.phaseSupSobolevNorm N a.toFun
        + CoordSobolev.phaseSupSobolevNorm N b.toFun ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨a.finite, b.finite⟩
    calc (CoordSobolev.phaseSupSobolevNorm N (a + b).toFun).toReal
        = (CoordSobolev.phaseSupSobolevNorm N (a.toFun + b.toFun)).toReal := by rw [add_toFun]
      _ ≤ (CoordSobolev.phaseSupSobolevNorm N a.toFun
            + CoordSobolev.phaseSupSobolevNorm N b.toFun).toReal := ENNReal.toReal_mono hne hle
      _ = (CoordSobolev.phaseSupSobolevNorm N a.toFun).toReal
            + (CoordSobolev.phaseSupSobolevNorm N b.toFun).toReal :=
          ENNReal.toReal_add a.finite b.finite
  neg' a := by
    change (CoordSobolev.phaseSupSobolevNorm N (-a).toFun).toReal
      = (CoordSobolev.phaseSupSobolevNorm N a.toFun).toReal
    rw [neg_toFun, CoordSobolev.phaseSupSobolevNorm_neg a.contDiff_uncurry]
  eq_zero_of_map_eq_zero' a h := by
    have h0 : CoordSobolev.phaseSupSobolevNorm N a.toFun = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).mp h with h1 | h1
      · exact h1
      · exact absurd h1 a.finite
    exact ext ((CoordSobolev.phaseSupSobolevNorm_eq_zero_iff a.toFun).mp h0)

/-- **`W^{N,∞}_{z,v}` is a normed additive group.** Built from `normAux` through
`AddGroupNorm.toNormedAddCommGroup`, so `‖a‖` is `(phaseSupSobolevNorm N a.toFun).toReal` by
`rfl` (`norm_def`). -/
noncomputable instance instNormedAddCommGroup (d N : ℕ) : NormedAddCommGroup (PhaseSupW d N) :=
  AddGroupNorm.toNormedAddCommGroup (normAux d N)

theorem norm_def (a : PhaseSupW d N) :
    ‖a‖ = (CoordSobolev.phaseSupSobolevNorm N a.toFun).toReal := rfl

/-- Nonnegativity of the norm, read off `ENNReal.toReal_nonneg` without going through the
`NormedAddCommGroup` interface. -/
theorem norm_nonneg (a : PhaseSupW d N) : 0 ≤ ‖a‖ := by
  rw [norm_def]
  exact ENNReal.toReal_nonneg

/-- **Absolute homogeneity, as an equality.** This is what the `NormedSpace ℂ` instance needs; the
`ℝ≥0∞` statement `CoordSobolev.phaseSupSobolevNorm_complex_smul` is an equality too, so nothing is
lost descending to `ℝ`. -/
theorem norm_smul (c : ℂ) (a : PhaseSupW d N) : ‖c • a‖ = ‖c‖ * ‖a‖ := by
  rw [norm_def, norm_def, smul_toFun,
    CoordSobolev.phaseSupSobolevNorm_complex_smul c a.contDiff_uncurry, ENNReal.toReal_mul,
    ENNReal.coe_toReal, coe_nnnorm]

/-- **`W^{N,∞}_{z,v}` is a `ℂ`-normed space.** -/
noncomputable instance instNormedSpace (d N : ℕ) : NormedSpace ℂ (PhaseSupW d N) where
  norm_smul_le c a := le_of_eq (norm_smul c a)

/-- **The pointwise bound `A4` runs on** (blueprint item 11): every component of the field at
every phase-space point is bounded by the `W^{N,∞}_{z,v}` norm,

    ‖E_j(z, v)‖ ≤ ‖E‖_{W^{N,∞}_{z,v}} .

Regime: every `d`, `N`, `(z, v)` and `j`; no smoothness beyond what the carrier already provides,
because `CoordSobolev.apply_le_phaseSupSobolevNorm` is the `α = β = 0` term of the supremum and
takes no derivative. The two steps are `norm_le_pi_norm` (the sup norm on `Fin d → ℂ` dominates
each component) and `ENNReal.toReal_mono` under `a.finite`. -/
theorem norm_apply_le (a : PhaseSupW d N) (z v : Geometry.X d) (j : Fin d) :
    ‖a.toFun z v j‖ ≤ ‖a‖ := by
  have h1 : ‖a.toFun z v j‖ ≤ ‖a.toFun z v‖ := norm_le_pi_norm _ j
  have h2 : ((‖a.toFun z v‖₊ : ℝ≥0∞)) ≤ CoordSobolev.phaseSupSobolevNorm N a.toFun :=
    CoordSobolev.apply_le_phaseSupSobolevNorm a.toFun z v
  have h3 : ‖a.toFun z v‖ ≤ ‖a‖ := by
    rw [norm_def]
    have h4 := ENNReal.toReal_mono a.finite h2
    rwa [ENNReal.coe_toReal, coe_nnnorm] at h4
  exact h1.trans h3

end PhaseSupW

end RegularizedVP
