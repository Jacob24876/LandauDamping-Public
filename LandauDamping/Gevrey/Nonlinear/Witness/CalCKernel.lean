import LandauDamping.Gevrey.Nonlinear.Witness.CommutatorProfile

/-!
# P08 Stage C — the `d = 1` mode algebra of `𝒞₀`, and the reflected kernel

`Witness/CommutatorProfile.lean` reduced `eq:P08-Cdef` at the witness to a five-term sum of real
frequency integrals of `calCIntegrand`.  This module evaluates that sum **at `d = 1`, `ℓ₀ = 1`,
`σ = 1`, `lam = 0`**, where the Sobolev–Gevrey weight is the *polynomial* `1 + k² + η²` and a closed
form exists.  The output is `calCIntegrand_latticeOne`: the five-mode sum is a single Gaussian times
a polynomial kernel `calCRm` plus its reflection.

## Why the specialization is an evaluation and not a redesign

`witnessMainData` constrains only `0 < d`, `0 < τ` and `0 ≤ s < 2`; `ε`, `σ`, `lam`, `t`, `m` and
`ℓ₀` are free parameters of the definition.  So `d = 1`, `ℓ₀ = latticeOne`, `σ = 1` and `lam = 0`
all lie inside the datum's own admissible range: nothing about the datum changes,
`witness_nondegenerate` and `witness_main_estimate` are untouched, and `t` stays **arbitrary** — of
either sign and any size.  This was gate `C-1` of
`_formalization/p08_calC_nonzero.blueprint.md`, branch `C-1-A`.

`lam = 0` is a legitimate evaluation and **not** a retreat to a degenerate weight.  At `lam = 0` the
weight is `⟨k,η⟩^{σ+1}`, which at `σ = 1` is `1 + |k|² + ‖η‖² ≥ 1` and is the identity nowhere off
the origin.  (The register entries `MATH-P08-gevrey-schwartz-multiplier` and
`MATH-P08-decomp-nonvacuity` used to say otherwise; both carry the correction, quoting what they
said before.)

## The mode bookkeeping, done once

Every mode of `witS latticeOne` and every shifted mode `k − e` is a **constant** function
`Fin 1 → ℤ`, so the whole computation is arithmetic in one integer.  `latConst` names that
constant, `latConst_inj` makes mode equality an integer equality (`decide`-able, where `decide` on
function equality is not), and `witProfileOn1` is `witProfileOn` read as a function of the integer.
Two of the ten `(k, e)` branches die: at `k = ±2` the shift leaves the mode set (`±3 ∉ witS`), which
is what `witProfileOn1_of_notMem` supplies.

## Regime

`d = 1`, `ℓ₀ = latticeOne`, `σ = 1`, `lam = 0`.  `ε`, `τ`, `t` and `s` are arbitrary reals — `τ > 0`
is not needed for the algebra and is not assumed here; it enters only where an integral is computed.
-/

open MeasureTheory CylinderFourier
open scoped ComplexConjugate CylinderFourier SchwartzMap

namespace LandauDamping.Nonlinear.Witness

noncomputable section

/-! ## Constant lattice vectors at `d = 1` -/

/-- A constant frequency-lattice vector at `d = 1`.  Every mode this module touches is one. -/
def latConst (c : ℤ) : Fin 1 → ℤ := fun _ => c

@[simp] theorem latConst_apply (c : ℤ) (i : Fin 1) : latConst c i = c := rfl

theorem latConst_inj {a b : ℤ} : latConst a = latConst b ↔ a = b :=
  ⟨fun h => congrFun h 0, fun h => by rw [h]⟩

/-- At `d = 1` a lattice vector is determined by its one coordinate.  This replaces `decide`, which
does not fire on equality of functions. -/
theorem funext_one_iff {f g : Fin 1 → ℤ} : f = g ↔ f 0 = g 0 :=
  ⟨fun h => by rw [h], fun h => funext fun i => by
    rw [Subsingleton.elim i 0]; exact h⟩

theorem latConst_zero : latConst 0 = (0 : Fin 1 → ℤ) := rfl

theorem latConst_sub (a b : ℤ) : latConst a - latConst b = latConst (a - b) := rfl

/-- **The witness field mode at `d = 1`.** -/
def latticeOne : Fin 1 → ℤ := latConst 1

theorem latticeOne_eq : latticeOne = latConst 1 := rfl

theorem latticeOne_ne_zero : latticeOne ≠ 0 := by
  intro h
  exact absurd (congrFun h 0) (by decide)

@[simp] theorem latticeNorm_latConst_sq (c : ℤ) :
    latticeNorm (latConst c) ^ 2 = ((c : ℝ)) ^ 2 := by
  rw [latticeNorm_sq, Fin.sum_univ_one, latConst_apply]

@[simp] theorem latticeToEuclidean_latConst_apply (c : ℤ) :
    latticeToEuclidean (latConst c) 0 = ((c : ℝ)) := rfl

/-- `‖η‖² = (η 0)²` at `d = 1`. -/
theorem norm_sq_euclidean_one (η : EuclideanSpace ℝ (Fin 1)) : ‖η‖ ^ 2 = (η 0) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

/-- The real pairing against a constant lattice vector, at `d = 1`. -/
theorem inner_latConst (c : ℤ) (ζ : EuclideanSpace ℝ (Fin 1)) :
    (inner ℝ (latticeToEuclidean (latConst c)) ζ : ℝ) = ((c : ℝ)) * ζ 0 := by
  rw [real_inner_euclidean_eq_sum, Fin.sum_univ_one, latticeToEuclidean_latConst_apply]

/-- The frequency shift by a constant lattice vector, in the one coordinate. -/
@[simp] theorem shift_apply_zero (t : ℝ) (c : ℤ) (η : EuclideanSpace ℝ (Fin 1)) :
    (η - t • latticeToEuclidean (latConst c)) 0 = η 0 - t * ((c : ℝ)) := by
  simp

/-! ## The weight at `σ + 1 = 2`, `lam = 0` -/

/-- **The weight is a polynomial at `σ + 1 = 2`, `lam = 0`**: `W(k, η) = 1 + |k|² + ‖η‖²`.

Proved once, as the blueprint's risk note asks — the reduction goes through `Real.rpow_natCast`
after `norm_num` on `(1 : ℝ) + 1 = ((2 : ℕ) : ℝ)`, and would otherwise be re-derived at every one of
the ten `(k, e)` branches below. -/
theorem sobolevGevreyWeight_one_add_one {d n : ℕ} (s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight ((1 : ℝ) + 1) 0 s k η = 1 + latticeNorm k ^ 2 + ‖η‖ ^ 2 := by
  rw [sobolevGevreyWeight, zero_mul, Real.exp_zero, mul_one,
    show ((1 : ℝ) + 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mixedBracket_sq]

/-- The weight at `d = 1`, at a constant mode, as a polynomial in `η 0`. -/
theorem sobolevGevreyWeight_latConst (s : ℝ) (c : ℤ) (η : EuclideanSpace ℝ (Fin 1)) :
    sobolevGevreyWeight ((1 : ℝ) + 1) 0 s (latConst c) η
      = 1 + ((c : ℝ)) ^ 2 + (η 0) ^ 2 := by
  rw [sobolevGevreyWeight_one_add_one, latticeNorm_latConst_sq, norm_sq_euclidean_one]

/-! ## The profile, read as a function of the integer mode -/

/-- **The mode scalar of the witness profile**: `γ_ε(k) = e^{-ε²(1+|k|²)}`, which at `d = 1` depends
only on the integer mode.  Positive, and even in the mode. -/
def gaussMode (ε : ℝ) (c : ℤ) : ℝ := Real.exp (-(ε ^ 2) * (1 + (c : ℝ) ^ 2))

theorem gaussMode_pos (ε : ℝ) (c : ℤ) : 0 < gaussMode ε c := Real.exp_pos _

theorem gaussMode_zero (ε : ℝ) : gaussMode ε 0 = Real.exp (-(ε ^ 2)) := by
  rw [gaussMode]; norm_num

theorem gaussMode_one (ε : ℝ) : gaussMode ε 1 = Real.exp (-2 * ε ^ 2) := by
  rw [gaussMode]; congr 1; norm_num; ring

theorem gaussMode_two (ε : ℝ) : gaussMode ε 2 = Real.exp (-5 * ε ^ 2) := by
  rw [gaussMode]; congr 1; norm_num; ring

@[simp] theorem gaussMode_neg_one (ε : ℝ) : gaussMode ε (-1) = gaussMode ε 1 := by
  rw [gaussMode, gaussMode]; norm_num

@[simp] theorem gaussMode_neg_two (ε : ℝ) : gaussMode ε (-2) = gaussMode ε 2 := by
  rw [gaussMode, gaussMode]; norm_num

/-- **The Gaussian factor of the witness profile**, `e^{-(τ+ε²)x²}`.

Named rather than written out, and that is load-bearing rather than cosmetic: `ring_nf` normalizes
*inside* function arguments, so an inlined `Real.exp (-(τ + ε ^ 2) * (x - t) ^ 2)` is rewritten to
a different-looking exponent on the two sides of the mode-sum identity and `ring` then fails to see
the three Gaussians as atoms.  With `gaussWidth` opaque, the collapse below is a plain polynomial
identity in eight atoms. -/
def gaussWidth (ε τ x : ℝ) : ℝ := Real.exp (-(τ + ε ^ 2) * x ^ 2)

theorem gaussWidth_pos (ε τ x : ℝ) : 0 < gaussWidth ε τ x := Real.exp_pos _

theorem gaussWidth_eq (ε τ x : ℝ) :
    gaussWidth ε τ x = Real.exp (-(τ + ε ^ 2) * x ^ 2) := rfl

/-- The witness profile at `d = 1`, indexed by the integer mode. -/
def witProfile1 (ε τ : ℝ) (c : ℤ) (x : ℝ) : ℝ :=
  gaussMode ε c * gaussWidth ε τ x

/-- The witness profile at `d = 1`, extended by `0` off `witS latticeOne = {0, ±1, ±2}`. -/
def witProfileOn1 (ε τ : ℝ) (c : ℤ) (x : ℝ) : ℝ :=
  if c = 0 ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2 then witProfile1 ε τ c x else 0

/-- Membership in the witness mode set is an integer condition. -/
theorem mem_witS_latConst (c : ℤ) :
    latConst c ∈ witS latticeOne ↔ (c = 0 ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2) := by
  classical
  simp only [witS, Finset.mem_insert, Finset.mem_singleton, funext_one_iff, Pi.add_apply,
    Pi.neg_apply, Pi.zero_apply, latticeOne, latConst_apply]
  omega

/-- **The two-dimensional bridge**: `witProfileOn` at a constant mode is `witProfileOn1`. -/
theorem witProfileOn_latConst (ε τ : ℝ) (c : ℤ) (η : EuclideanSpace ℝ (Fin 1)) :
    witProfileOn ε τ latticeOne (latConst c) η = witProfileOn1 ε τ c (η 0) := by
  classical
  rw [witProfileOn, witProfileOn1]
  by_cases hc : c = 0 ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2
  · rw [if_pos ((mem_witS_latConst c).mpr hc), if_pos hc, witProfile, witProfile1, gaussMode,
      gaussWidth, latticeNorm_latConst_sq, norm_sq_euclidean_one]
  · rw [if_neg (fun h => hc ((mem_witS_latConst c).mp h)), if_neg hc]

/-- On the mode set the extension is the profile. -/
theorem witProfileOn1_of_mem (ε τ : ℝ) {c : ℤ}
    (hc : c = 0 ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2) (x : ℝ) :
    witProfileOn1 ε τ c x = witProfile1 ε τ c x := by
  rw [witProfileOn1, if_pos hc]

/-- Off the mode set the profile is `0`; this is what kills the `k = ±2` outer branches. -/
theorem witProfileOn1_of_notMem (ε τ : ℝ) {c : ℤ}
    (hc : ¬(c = 0 ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2)) (x : ℝ) :
    witProfileOn1 ε τ c x = 0 := by
  rw [witProfileOn1, if_neg hc]

/-! ## The five-element mode sum -/

/-- **The witness mode set at `d = 1` has five explicit elements.**  `decide` does not fire on
equality of functions, so every disequality is routed through `latConst_inj`. -/
theorem sum_witS_latticeOne {M : Type*} [AddCommMonoid M] (f : (Fin 1 → ℤ) → M) :
    ∑ k ∈ witS latticeOne, f k
      = f (latConst 0) + f (latConst 1) + f (latConst (-1)) + f (latConst 2)
        + f (latConst (-2)) := by
  classical
  have h1' : -latticeOne = latConst (-1) := by
    refine funext_one_iff.mpr ?_
    norm_num [latticeOne, latConst]
  have h2' : -(latticeOne + latticeOne) = latConst (-2) := by
    refine funext_one_iff.mpr ?_
    norm_num [latticeOne, latConst]
  have h2 : latticeOne + latticeOne = latConst 2 := by
    refine funext_one_iff.mpr ?_
    norm_num [latticeOne, latConst]
  have n0 : latConst 0 ∉ ({latConst 1, latConst (-1), latConst 2, latConst (-2)} :
      Finset (Fin 1 → ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, latConst_inj]
    decide
  have n1 : latConst 1 ∉ ({latConst (-1), latConst 2, latConst (-2)} :
      Finset (Fin 1 → ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, latConst_inj]
    decide
  have n2 : latConst (-1) ∉ ({latConst 2, latConst (-2)} : Finset (Fin 1 → ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, latConst_inj]
    decide
  have n3 : latConst 2 ∉ ({latConst (-2)} : Finset (Fin 1 → ℤ)) := by
    simp only [Finset.mem_singleton, latConst_inj]
    decide
  rw [witS, h1', h2', h2, latticeOne_eq, ← latConst_zero,
    Finset.sum_insert n0, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3,
    Finset.sum_singleton]
  abel

/-- **The field mode set at `d = 1` has two elements**, `witT latticeOne = {1, −1}`. -/
theorem sum_witT_latticeOne {M : Type*} [AddCommMonoid M] (f : (Fin 1 → ℤ) → M) :
    ∑ e ∈ Packet.witT latticeOne, f e = f (latConst 1) + f (latConst (-1)) := by
  classical
  have hne : latticeOne ≠ -latticeOne := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have hm1 : -latticeOne = latConst (-1) := by
    refine funext_one_iff.mpr ?_
    norm_num [latticeOne, latConst]
  rw [Packet.witT, Finset.sum_pair hne, hm1, latticeOne_eq]

/-! ## One mode of the integrand, at `d = 1` -/

/-- **`calCIntegrand` at a constant mode, `d = 1`, `σ = 1`, `lam = 0`.**

The two-element field sum `witT latticeOne = {1, −1}` is expanded, and every mode is an integer:

`T_c(x) = W_c ψ_c(x) [ (x − tc)(W_c − W_{c−1}(x−t)) ψ_{c−1}(x−t)
                     − (x − tc)(W_c − W_{c+1}(x+t)) ψ_{c+1}(x+t) ]`

with `W_c = 1 + c² + x²`.  This is the one place the geometry is unfolded; the five instantiations
below are integer arithmetic. -/
theorem calCIntegrand_latConst (ε s τ t : ℝ) (c : ℤ) (η : EuclideanSpace ℝ (Fin 1)) :
    calCIntegrand (d := 1) ε 1 0 s τ t latticeOne (latConst c) η
      = (1 + ((c : ℝ)) ^ 2 + (η 0) ^ 2) * witProfileOn1 ε τ c (η 0)
        * ((η 0 - t * ((c : ℝ)))
              * ((1 + ((c : ℝ)) ^ 2 + (η 0) ^ 2)
                  - (1 + ((c : ℝ) - 1) ^ 2 + (η 0 - t) ^ 2))
              * witProfileOn1 ε τ (c - 1) (η 0 - t)
            - (η 0 - t * ((c : ℝ)))
              * ((1 + ((c : ℝ)) ^ 2 + (η 0) ^ 2)
                  - (1 + ((c : ℝ) + 1) ^ 2 + (η 0 + t) ^ 2))
              * witProfileOn1 ε τ (c + 1) (η 0 + t)) := by
  classical
  rw [calCIntegrand, sum_witT_latticeOne]
  simp only [sobolevGevreyWeight_latConst, witProfileOn_latConst, inner_latConst,
    shift_apply_zero, latConst_sub, Int.cast_one, Int.cast_neg, mul_one, mul_neg_one,
    sub_neg_eq_add, Int.cast_sub, Int.cast_add]
  ring

/-! ## The reflected kernel -/

/-- **The reflected kernel of `eq:P08-Cdef` at the witness, `d = 1`.**

`Rm(x) = g₀g₁·(4t x⁴ − 4t² x³ + (t³+5t) x² − (7t²−1) x + 2t³ − 2t)`
      `+ g₁g₂·(4t x⁴ − 4t² x³ + (t³+5t) x² − (23t²−9) x + 8t³ − 36t)`

with `g₀ = e^{-ε²}`, `g₁ = e^{-2ε²}`, `g₂ = e^{-5ε²}` — the three mode scalars of `witProfile1` at
`|k|² = 0, 1, 4`.

**`τ` does not appear.**  The blueprint's item 26 gives `calCRm` a `τ` argument; it is genuinely
absent, because `a = τ + ε²` enters only through the two Gaussian factors and never the polynomial.
The argument is dropped rather than shadowed. -/
def calCRm (ε t x : ℝ) : ℝ :=
  gaussMode ε 0 * gaussMode ε 1
      * (4 * t * x ^ 4 - 4 * t ^ 2 * x ^ 3 + (t ^ 3 + 5 * t) * x ^ 2
          - (7 * t ^ 2 - 1) * x + 2 * t ^ 3 - 2 * t)
    + gaussMode ε 1 * gaussMode ε 2
      * (4 * t * x ^ 4 - 4 * t ^ 2 * x ^ 3 + (t ^ 3 + 5 * t) * x ^ 2
          - (23 * t ^ 2 - 9) * x + 8 * t ^ 3 - 36 * t)

/-- **The five-mode sum collapses to one Gaussian times the kernel plus its reflection.**

`∑_{k ∈ witS 1} calCIntegrand(k, η) = e^{-a x²}(e^{-a(x−t)²} Rm(x) + e^{-a(x+t)²} Rm(−x))`,
`a = τ + ε²`, `x = η 0`, the three Gaussians written as `gaussWidth`.

The second half is the first reflected — the `k ↦ −k`, `η ↦ −η` symmetry of the datum in computable
form.  It **doubles** the first half rather than cancelling it, and that is the whole mechanism by
which `𝒞₀` is nonzero: term by term no sign argument exists (the zero mode's integral is not sign
definite in `t`), and the sign appears only after this sum. -/
theorem calCIntegrand_latticeOne (ε s τ t : ℝ) (η : EuclideanSpace ℝ (Fin 1)) :
    ∑ k ∈ witS latticeOne, calCIntegrand (d := 1) ε 1 0 s τ t latticeOne k η
      = gaussWidth ε τ (η 0)
          * (gaussWidth ε τ (η 0 - t) * calCRm ε t (η 0)
            + gaussWidth ε τ (η 0 + t) * calCRm ε t (-(η 0))) := by
  classical
  rw [sum_witS_latticeOne]
  norm_num [calCIntegrand_latConst, witProfileOn1, witProfile1, calCRm]
  ring

end

end LandauDamping.Nonlinear.Witness
