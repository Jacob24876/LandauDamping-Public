import LandauDamping.RegularizedVP.Concrete.FieldSpace
import LandauDamping.RegularizedVP.Concrete.Section
import LandauDamping.RegularizedVP.Concrete.Carrier

/-!
# The tame product `𝓕_ε · b`, concretely

Layer D of `P16a`, second half (blueprint items 19-21): the imported tame product **A4** of
`ass:P00B-imported-estimates`, built rather than assumed.

## The statement

`eq:P00-product` bounds `‖φ·h‖_{X_*}` by `‖φ‖_{Gev} ‖h‖_{X_*}` and reduces the field factor to
P03's Gevrey algebra estimate. Here the product is the **dot product in the vector index** --
`(𝓕_ε · b)(p) = ∑_j 𝓕_{ε,j}(p) b_j(p)`, matching `eq:reg-profile`'s `𝓕_ε[f_ε]·∇_v f⁰` and
`𝓕_ε[f_ε]·𝒟ₜ S_ε f_ε` -- and the field factor is measured in the `W^{N,∞}_{z,v}` sup-Sobolev
norm of `PhaseSupW` rather than in a Gevrey algebra norm. That substitution is the point: in the
`g`-parametrization the carrier weight is a velocity **polynomial**, so the estimate is a
pointwise `L^∞ · L²` bound with no Gevrey convolution anywhere, and the constant is `d` --
purely the cost of the `d`-term contraction.

## How the field reaches the carrier

The field lives on the `2π`-cover `X d × X d`; the carrier lives on `ZV d`. `boxSection`
(item 14) is the measurable section, and an `Lp` class needs nothing more than its
measurability. Gate G4 branch (b).

## Why the construction is termwise

`prodLowConcrete` is defined as `∑ j, prodLowTerm …`, a **finite sum of `Lp` elements**, not as
one `MemLp.toLp` of the summed integrand. Both give the same class, but the termwise route makes
every obligation a one-term statement: `MemLp` is `MemLp.of_le_mul` against `b j` alone, the
operator bound is `Lp.norm_le_mul_norm_of_ae_le_mul` against `b j` alone, and bilinearity is a
`Finset.sum` of the termwise bilinearity. Nothing needs `MemLp` of a `Finset.sum`.

## Why the signatures say `Lp ℂ 2 (muXast d ·)` and not `Xast d ·`

`Xast d M` **is** `Lp ℂ 2 (muXast d M)` by `def`, and the two are interchangeable by defeq at
every use site. But `Xast`'s `AddCommGroup`/`Module` instances are *forwarded* through
`inferInstanceAs`, so the `+` and `•` in a statement written at `Xast d M` are not
**syntactically** the ones `Lp.coeFn_add` / `Lp.coeFn_smul` are stated about. `rw` and
`simp only` need syntactic matches, so the bilinearity proofs below silently fail to fire at the
`Xast` spelling -- measured here, and the same trap `AGENTS.md` records for
`pullback_coordDerivX_v`. `Carrier/Graph.lean` avoids it the same way, by stating `Aalpha_add`
and `Aalpha_smul` over `Lp ℂ 2 (muXast d M)`. Consumers that want `Xast` get it for free.
-/

open MeasureTheory Geometry
open CylinderFourier

namespace RegularizedVP

variable {d M N : ℕ}

/-! ## The field, read along the section -/

/-- The `j`-th component of a `W^{N,∞}_{z,v}` field, pulled back to the carrier's base space
along the measurable section `boxSection`. -/
noncomputable def fieldAlongSection (d N : ℕ) (a : PhaseSupW d N) (j : Fin d) : ZV d → ℂ :=
  fun p => a.toFun (boxSection d p).1 (boxSection d p).2 j

theorem fieldAlongSection_apply (a : PhaseSupW d N) (j : Fin d) (p : ZV d) :
    fieldAlongSection d N a j p = a.toFun (boxSection d p).1 (boxSection d p).2 j := rfl

/-- The pulled-back field is measurable: the field is `C^∞`, hence continuous, and the section is
measurable (item 15). **No continuity of the section is used or available.** -/
theorem measurable_fieldAlongSection (a : PhaseSupW d N) (j : Fin d) :
    Measurable (fieldAlongSection d N a j) := by
  have hcont : Continuous (fun q : Geometry.X d × Geometry.X d => a.toFun q.1 q.2) :=
    a.smooth.continuous
  exact (measurable_pi_apply j).comp (hcont.measurable.comp (measurable_boxSection d))

theorem aestronglyMeasurable_fieldAlongSection (a : PhaseSupW d N) (j : Fin d) :
    AEStronglyMeasurable (fieldAlongSection d N a j) (muXast d M) :=
  (measurable_fieldAlongSection a j).stronglyMeasurable.aestronglyMeasurable

/-- **Item 11 transported to the carrier's base space**: the pulled-back field is bounded by the
`W^{N,∞}` norm, at every point. This is the only property of the field factor A4 uses. -/
theorem norm_fieldAlongSection_le (a : PhaseSupW d N) (j : Fin d) (p : ZV d) :
    ‖fieldAlongSection d N a j p‖ ≤ ‖a‖ :=
  PhaseSupW.norm_apply_le a _ _ j

/-! ## One term of the contraction -/

/-- `L²`-membership of a single term `𝓕_{ε,j} · b_j`, by domination against `b_j` alone. The
field factor contributes only the constant `‖a‖`, which is what makes this an `L^∞ · L²` bound
and not a convolution estimate. -/
theorem memLp_prodLowTermFun (a : PhaseSupW d N) (j : Fin d)
    (bj : Lp ℂ 2 (muXast d (M + 0))) :
    MemLp (fun p => fieldAlongSection d N a j p * (bj : ZV d → ℂ) p) 2 (muXast d M) := by
  refine MemLp.of_le_mul (c := ‖a‖) (Lp.memLp bj) ?_ ?_
  · exact (aestronglyMeasurable_fieldAlongSection a j).mul (Lp.aestronglyMeasurable bj)
  · refine Filter.Eventually.of_forall fun p => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_fieldAlongSection_le a j p) (norm_nonneg _)

/-- One term of the dot-product contraction, as a carrier element. -/
noncomputable def prodLowTerm (d M N : ℕ) (a : PhaseSupW d N) (j : Fin d)
    (bj : Lp ℂ 2 (muXast d (M + 0))) : Lp ℂ 2 (muXast d M) :=
  (memLp_prodLowTermFun (M := M) a j bj).toLp _

theorem coeFn_prodLowTerm (a : PhaseSupW d N) (j : Fin d)
    (bj : Lp ℂ 2 (muXast d (M + 0))) :
    (prodLowTerm d M N a j bj : ZV d → ℂ)
      =ᵐ[muXast d M] fun p => fieldAlongSection d N a j p * (bj : ZV d → ℂ) p :=
  MemLp.coeFn_toLp _

/-- **The one-term operator bound**: `‖𝓕_{ε,j}·b_j‖_{X_*} ≤ ‖𝓕_ε‖_{W^{N,∞}} ‖b_j‖_{X_*}`.

`Lp.norm_le_mul_norm_of_ae_le_mul` is stated for an **arbitrary** measure, so the weight `P_M`
never appears -- which is exactly why the `g`-parametrization makes A4 elementary. -/
theorem norm_prodLowTerm_le (a : PhaseSupW d N) (j : Fin d)
    (bj : Lp ℂ 2 (muXast d (M + 0))) :
    ‖prodLowTerm d M N a j bj‖ ≤ ‖a‖ * ‖bj‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul (c := ‖a‖) ?_
  filter_upwards [coeFn_prodLowTerm (M := M) (N := N) a j bj] with p hp
  rw [hp, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_fieldAlongSection_le a j p) (norm_nonneg _)

/-! ## Item 19 -- the tame product -/

/-- **The concrete tame product** (`eq:P00-product`, A4): the dot product of a
`W^{N,∞}_{z,v}` field with an `ℝ^d`-indexed family of carrier elements, read along the
measurable section of the `2π`-cover.

`(a · b)(p) = ∑_j a_j(section p) · b_j(p)`. Built as a finite sum of `Lp` elements; see the
module docstring for why termwise. -/
noncomputable def prodLowConcrete (d M N : ℕ) (a : PhaseSupW d N)
    (b : Fin d → Lp ℂ 2 (muXast d (M + 0))) : Lp ℂ 2 (muXast d M) :=
  ∑ j, prodLowTerm d M N a j (b j)

theorem prodLowConcrete_def (a : PhaseSupW d N) (b : Fin d → Lp ℂ 2 (muXast d (M + 0))) :
    prodLowConcrete d M N a b = ∑ j, prodLowTerm d M N a j (b j) := rfl

/-! ## Item 20 -- A4, with constant `d` -/

/-- **A4, the tame-product estimate** (`eq:P00-product`, `lem:P00-product`):

    ‖a · b‖_{X_*} ≤ d · ‖a‖_{W^{N,∞}} · ‖b‖_{X_*^{+0}} .

The constant is `(d : ℝ)` and nothing else: `‖b‖` is the `Pi` **sup** norm on
`Fin d → Xast d (M+0)`, so the `d` is purely the cost of the `d`-term contraction, and the
carrier weight `P_M` never enters because the one-term bound is stated for an arbitrary
measure. -/
theorem norm_prodLowConcrete_le (a : PhaseSupW d N)
    (b : Fin d → Lp ℂ 2 (muXast d (M + 0))) :
    ‖prodLowConcrete d M N a b‖ ≤ (d : ℝ) * ‖a‖ * ‖b‖ := by
  have hterm : ∀ j : Fin d, ‖prodLowTerm d M N a j (b j)‖ ≤ ‖a‖ * ‖b‖ := by
    intro j
    exact (norm_prodLowTerm_le a j (b j)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm b j) (PhaseSupW.norm_nonneg a))
  calc ‖prodLowConcrete d M N a b‖
      ≤ ∑ j : Fin d, ‖prodLowTerm d M N a j (b j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, ‖a‖ * ‖b‖ := Finset.sum_le_sum fun j _ => hterm j
    _ = (d : ℝ) * ‖a‖ * ‖b‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! ## Item 21 -- B1, the product as a bounded bilinear map

Bilinearity is proved one term at a time and then summed. Each termwise law is an `Lp`
extensionality against `MemLp.coeFn_toLp`, which is why `coeFn_prodLowTerm` exists. -/

theorem prodLowTerm_add_right (a : PhaseSupW d N) (j : Fin d)
    (b₁ b₂ : Lp ℂ 2 (muXast d (M + 0))) :
    prodLowTerm d M N a j (b₁ + b₂)
      = prodLowTerm d M N a j b₁ + prodLowTerm d M N a j b₂ := by
  refine Lp_ext_of_coeFn ?_
  filter_upwards [coeFn_prodLowTerm (M := M) (N := N) a j (b₁ + b₂),
    Lp.coeFn_add (prodLowTerm d M N a j b₁) (prodLowTerm d M N a j b₂),
    coeFn_prodLowTerm (M := M) (N := N) a j b₁, coeFn_prodLowTerm (M := M) (N := N) a j b₂,
    Lp.coeFn_add b₁ b₂] with p h1 h2 h3 h4 h5
  simp only [h1, h2, h3, h4, h5, Pi.add_apply]
  ring

theorem prodLowTerm_smul_right (a : PhaseSupW d N) (j : Fin d) (c : ℂ)
    (bj : Lp ℂ 2 (muXast d (M + 0))) :
    prodLowTerm d M N a j (c • bj) = c • prodLowTerm d M N a j bj := by
  refine Lp_ext_of_coeFn ?_
  filter_upwards [coeFn_prodLowTerm (M := M) (N := N) a j (c • bj),
    Lp.coeFn_smul c (prodLowTerm d M N a j bj),
    coeFn_prodLowTerm (M := M) (N := N) a j bj, Lp.coeFn_smul c bj] with p h1 h2 h3 h4
  simp only [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul]
  ring

theorem prodLowTerm_add_left (a₁ a₂ : PhaseSupW d N) (j : Fin d)
    (bj : Lp ℂ 2 (muXast d (M + 0))) :
    prodLowTerm d M N (a₁ + a₂) j bj
      = prodLowTerm d M N a₁ j bj + prodLowTerm d M N a₂ j bj := by
  refine Lp_ext_of_coeFn ?_
  filter_upwards [coeFn_prodLowTerm (M := M) (N := N) (a₁ + a₂) j bj,
    Lp.coeFn_add (prodLowTerm d M N a₁ j bj) (prodLowTerm d M N a₂ j bj),
    coeFn_prodLowTerm (M := M) (N := N) a₁ j bj,
    coeFn_prodLowTerm (M := M) (N := N) a₂ j bj] with p h1 h2 h3 h4
  simp only [h1, h2, h3, h4, Pi.add_apply, fieldAlongSection_apply, PhaseSupW.add_toFun]
  ring

theorem prodLowTerm_smul_left (c : ℂ) (a : PhaseSupW d N) (j : Fin d)
    (bj : Lp ℂ 2 (muXast d (M + 0))) :
    prodLowTerm d M N (c • a) j bj = c • prodLowTerm d M N a j bj := by
  refine Lp_ext_of_coeFn ?_
  filter_upwards [coeFn_prodLowTerm (M := M) (N := N) (c • a) j bj,
    Lp.coeFn_smul c (prodLowTerm d M N a j bj),
    coeFn_prodLowTerm (M := M) (N := N) a j bj] with p h1 h2 h3
  simp only [h1, h2, h3, Pi.smul_apply, smul_eq_mul, fieldAlongSection_apply,
    PhaseSupW.smul_toFun]
  ring

/-- One term against the zero carrier factor is zero -- the `c = 0` case of
`prodLowTerm_smul_right`. Stated separately because `prodLowConcrete_single` needs it under a
`Finset.sum`, where `simp` cannot see the scalar. -/
theorem prodLowTerm_zero_right (a : PhaseSupW d N) (j : Fin d) :
    prodLowTerm d M N a j (0 : Lp ℂ 2 (muXast d (M + 0))) = 0 := by
  simpa using prodLowTerm_smul_right (M := M) (N := N) a j (0 : ℂ)
    (0 : Lp ℂ 2 (muXast d (M + 0)))

/-- **The product against a single carrier direction.** `Pi.single` collapses the `d`-term
contraction to its one live term.

This is the shape a non-degeneracy witness reads: the product is `L²`-nonzero as soon as *one*
term is, and a one-term product is a pointwise product of two factors. -/
theorem prodLowConcrete_single (a : PhaseSupW d N) (j : Fin d)
    (bj : Lp ℂ 2 (muXast d (M + 0))) :
    prodLowConcrete d M N a (Pi.single j bj) = prodLowTerm d M N a j bj := by
  rw [prodLowConcrete_def]
  refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun i _ hi => ?_)).trans ?_
  · rw [Pi.single_eq_of_ne hi, prodLowTerm_zero_right]
  · rw [Pi.single_eq_same]

theorem prodLowConcrete_add_right (a : PhaseSupW d N)
    (b₁ b₂ : Fin d → Lp ℂ 2 (muXast d (M + 0))) :
    prodLowConcrete d M N a (b₁ + b₂)
      = prodLowConcrete d M N a b₁ + prodLowConcrete d M N a b₂ := by
  simp only [prodLowConcrete_def, Pi.add_apply, prodLowTerm_add_right, Finset.sum_add_distrib]

theorem prodLowConcrete_smul_right (a : PhaseSupW d N) (c : ℂ)
    (b : Fin d → Lp ℂ 2 (muXast d (M + 0))) :
    prodLowConcrete d M N a (c • b) = c • prodLowConcrete d M N a b := by
  simp only [prodLowConcrete_def, Pi.smul_apply, prodLowTerm_smul_right, Finset.smul_sum]

theorem prodLowConcrete_add_left (a₁ a₂ : PhaseSupW d N)
    (b : Fin d → Lp ℂ 2 (muXast d (M + 0))) :
    prodLowConcrete d M N (a₁ + a₂) b
      = prodLowConcrete d M N a₁ b + prodLowConcrete d M N a₂ b := by
  simp only [prodLowConcrete_def, prodLowTerm_add_left, Finset.sum_add_distrib]

theorem prodLowConcrete_smul_left (c : ℂ) (a : PhaseSupW d N)
    (b : Fin d → Lp ℂ 2 (muXast d (M + 0))) :
    prodLowConcrete d M N (c • a) b = c • prodLowConcrete d M N a b := by
  simp only [prodLowConcrete_def, prodLowTerm_smul_left, Finset.smul_sum]

/-- The tame product as a plain **bilinear** map, before the norm bound is attached.

Written as a nested `LinearMap` record rather than through `LinearMap.mk₂`: the latter has to
guess the module instances on `Fin d → Lp ℂ 2 (muXast d (M + 0))` from the four hypothesis
shapes, and doing so times out `whnf` here. Spelling the two levels out gives the elaborator the
codomain directly. -/
noncomputable def prodLowConcreteBilin (d M N : ℕ) :
    PhaseSupW d N →ₗ[ℂ]
      ((Fin d → Lp ℂ 2 (muXast d (M + 0))) →ₗ[ℂ] Lp ℂ 2 (muXast d M)) where
  toFun a :=
    { toFun := fun b => prodLowConcrete d M N a b
      map_add' := fun b₁ b₂ => prodLowConcrete_add_right a b₁ b₂
      map_smul' := fun c b => prodLowConcrete_smul_right a c b }
  map_add' a₁ a₂ := by
    refine LinearMap.ext fun b => ?_
    simpa using prodLowConcrete_add_left a₁ a₂ b
  map_smul' c a := by
    refine LinearMap.ext fun b => ?_
    simpa using prodLowConcrete_smul_left c a b

@[simp] theorem prodLowConcreteBilin_apply (a : PhaseSupW d N)
    (b : Fin d → Lp ℂ 2 (muXast d (M + 0))) :
    prodLowConcreteBilin d M N a b = prodLowConcrete d M N a b := rfl

/-- **B1 -- the tame product as a bounded bilinear map**, which is what the estimate bundle's
`prodLowL` field wants: `ℂ`-linear in each slot with `‖a·b‖ ≤ d‖a‖‖b‖`.

Bilinearity yields the slot-wise *difference* bounds L5 needs, which is why the bundle carries
the bilinear form alongside the bare function. -/
noncomputable def prodLowConcreteL (d M N : ℕ) :
    PhaseSupW d N →L[ℂ]
      ((Fin d → Lp ℂ 2 (muXast d (M + 0))) →L[ℂ] Lp ℂ 2 (muXast d M)) :=
  LinearMap.mkContinuous₂ (prodLowConcreteBilin d M N) (d : ℝ)
    (fun a b => norm_prodLowConcrete_le a b)

@[simp] theorem prodLowConcreteL_apply (a : PhaseSupW d N)
    (b : Fin d → Lp ℂ 2 (muXast d (M + 0))) :
    prodLowConcreteL d M N a b = prodLowConcrete d M N a b := rfl

/-- The bare product is exactly the bounded bilinear map -- the bundle's `prodLow_eq` field. -/
theorem prodLowConcrete_eq (a : PhaseSupW d N)
    (b : Fin d → Lp ℂ 2 (muXast d (M + 0))) :
    prodLowConcrete d M N a b = prodLowConcreteL d M N a b := rfl

/-- The bilinear map's operator norm is at most `d`. -/
theorem opNorm_prodLowConcreteL_le (d M N : ℕ) :
    ‖prodLowConcreteL d M N‖ ≤ (d : ℝ) :=
  LinearMap.mkContinuous₂_norm_le _ (Nat.cast_nonneg d) _

end RegularizedVP
