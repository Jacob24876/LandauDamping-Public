import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentSupFinite
import LandauDamping.Limit.CauchyRepair.UniqData
import LandauDamping.Limit.EquilibriumBridge.Embedding

/-!
# R9 Stage 1 — the `S3` bundle at **every** retained moment, for **any** class member

`Limit.UnregClass` states its integrability and size data (`hL2`, `hfin`, `hbound`) at *every*
retained multi-index `α ∈ multiIndexLeDeg d ⌊P.m⌋`, but the smoothness half of the same bundle —
`hS3` and `hS3mid`, i.e. `FieldTrace.S3RegX`'s first conjunct together with its `L¹`/`L²` clauses —
only at the **zeroth** moment.  That asymmetry is what made every downstream pair-level estimate
reach for something solution-specific to bound "the other" member of a compared pair.

**It is removable, and removing it costs no new hypothesis.**  A member of the class already
carries the naming equations (`UnregProfileSolution.hvel`) and finite-order regularity of the
zeroth fibre (`UnregClass.hareg`, `C^{⌊m⌋+2}` since `MATH-R9-limit-class-membership` item (b1)), and
`Limit.s3RegX_moment_of_le` turns exactly those two into the `S3` bundle at a shifted base index.
So the bundle at `α ≠ 0` is a **theorem** about any `UnregClass` member, symmetric in whichever
member it is applied to, with no Gevrey, no exponential weight and no `ε`-limit fact anywhere in
sight.

## What is derived, and at which weight — stated exactly, because the two weights differ

* At the weight `q₀`, `UnregClass.s3RegX_moment` gives `S3RegX q` of the `β`-th weighted fibre for
  every `β` and every trace order `q` with `|β| + q ≤ ⌊P.m⌋`.  Its `L²` input is the class's own
  `hL2`, which sits at `p_mid = q₀ + d + 1`, and `d + 1` is exactly the order the Cauchy–Schwarz
  inside `FieldTrace.s3RegX_flat_of_fibre_L2` spends.  **In particular the class's own `hS3` field
  is redundant** — `UnregClass.hS3_derived` reproduces it verbatim from the other fields.
* At the weight `p_mid`, the same derivation would need the class's `L²` datum at
  `pmidOf (pmidOf q₀ d) d = q₀ + 2d + 2`, which the class does not carry.  So `hS3mid` is **not**
  redundant, and this module does not pretend otherwise; see `DEBT-P19-mid-order-class` and the
  measurement recorded on `MATH-P15a-uniqueness-assembly`.

## The disclosed cost: the trace budget shortens the range

`FieldTrace.fiber_sup_le_moment_sum_on` buys a statement at the base index `β` with the `L²` fibres
of the whole block `β + γ`, `|γ| ≤ q`.  So the range is `|β| + q ≤ ⌊P.m⌋`, not the full retained
range — the same shortening `Limit.unregDiffLicense_of_class` already pays, and physically free
because `Limit.hkm_profileReconstruction_eq` reads the uniqueness conclusion at `α = 0`.

## Interval and regime

Every real time `t` (the class's regularity fields carry no horizon), every lattice mode, every
base index inside the trace budget, every trace order `q`.  No size bound and no horizon is read
here at all: this module is about regularity, not about magnitude.

## Source

No source label: this is `lem:P15-field` Step 1 read at a shifted base index, whose provenance is
carried by `Limit.s3RegX_moment_of_le`.  Register entries `MATH-P15a-uniqueness-assembly`,
`MATH-R9-limit-class-membership`, `DEBT-P19-mid-order-class`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

section Member

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
  {U U' : UnregProfileSolution P W}

/-! ## The bundle at every retained moment, for one member -/

/-- **The `S3` bundle at every retained moment of a class member, at the weight `q₀`.**

    S3RegX q ( ⟨k,·⟩^{q₀} · â_β(t, k, ·) ) ,      |β| + q ≤ ⌊P.m⌋ .

Every hypothesis of `Limit.s3RegX_moment_of_le` is a class field read verbatim — the naming
equations are `UnregProfileSolution.hvel` truncated, the finite regularity is `UnregClass.hareg`
(whose budget `⌊P.m⌋ + 2` is exactly what the shift chain needs), the fibre measurability is
`UnregProfileSolution.measFibre`, and the intermediate-order `L²` datum is `UnregClass.hL2`.

**No new hypothesis on the class, and nothing solution-specific.**  This is the statement whose
absence made the class asymmetric: `hS3`/`hS3mid` are stated at `β = 0` only, and every consumer
that needed the bundle at `β ≠ 0` had to find it elsewhere.

Faithfulness: exact (`lem:P15-field` Step 1 at a shifted base index; no source label). -/
theorem UnregClass.s3RegX_moment (CU : UnregClass P W q0 T M C_W gamma N U) (t : ℝ)
    {q : ℕ} {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m)
    (k : LatticeVec d) :
    S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * U.a t beta k (xToEuclidean ζ)) :=
  s3RegX_moment_of_le (q0 := q0) (N := Nat.floor P.m + 2) (U.a t)
    (isVelocityMomentFamilyOn_of_full _ (U.hvel t)) (CU.hareg t)
    (fun α _ => U.measFibre t α)
    (fun α hα k' => CU.hL2mid t k' α hα) hbeta (by omega) k

/-- **`UnregClass.hS3` is redundant**: the class's own order-`q₀` fibre bundle at the zeroth
moment is the `β = 0`, `q = ⌊P.m⌋` instance of `UnregClass.s3RegX_moment`, hence a consequence of
`hareg`, `hvel`, `hmeas` and `hL2`.

Recorded rather than acted on: deleting the field would edit a landed structure and every producer
of it, and the packet that widens the class's `L²` order (see the module docstring) is where that
belongs.

Faithfulness: exact (an implication between landed class fields; no source label). -/
theorem UnregClass.hS3_derived (CU : UnregClass P W q0 T M C_W gamma N U) (t : ℝ)
    (k : LatticeVec d) :
    S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * U.a t 0 k (xToEuclidean ζ)) :=
  CU.s3RegX_moment t (q := Nat.floor P.m) (beta := 0) (by simp) k

/-! ## The bundle at every retained moment, for the difference of two members -/

/-- The difference of two class members has finite-order regularity of its zeroth fibre, at the
class's own budget `⌊P.m⌋ + 2`. -/
theorem diff_hareg (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U') (t : ℝ) (m : LatticeVec d) :
    ContDiff ℝ ((Nat.floor P.m + 2 : ℕ) : WithTop ℕ∞)
      (fun ζ : X d => (U.a t - U'.a t) 0 m (xToEuclidean ζ)) := by
  have hfun : (fun ζ : X d => (U.a t - U'.a t) 0 m (xToEuclidean ζ))
      = (fun ζ : X d => U.a t 0 m (xToEuclidean ζ))
        - fun ζ : X d => U'.a t 0 m (xToEuclidean ζ) := by
    funext ζ
    simp only [Pi.sub_apply]
  rw [hfun]
  exact (CU.hareg t m).sub (CU'.hareg t m)

/-- The difference of two class members carries the intermediate-order `L²` datum, at the weight
`p_mid` — the input `Limit.s3RegX_moment_of_le` reads.  The `q₀` form is the landed
`Limit.diff_integrable`. -/
theorem diff_integrable_mid (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U') (t : ℝ) (k : LatticeVec d) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d) 0 0 k ξ * ‖(U.a t - U'.a t) α k ξ‖) ^ 2) := by
  intro α hα
  exact integrable_weight_norm_sq_sub (sobolevGevreyWeight (pmidOf q0 d) 0 0)
    (fun k' => measurable_sobolevGevreyWeight (pmidOf q0 d) 0 0 k') (U.a t α) (U'.a t α) k
    (U.measFibre t α k) (U'.measFibre t α k) (CU.hL2mid t k α hα) (CU'.hL2mid t k α hα)

/-- **The `S3` bundle at every retained moment of the difference of two class members.**

The *symmetric* statement: it reads only the two class memberships, treats them identically, and
so is available for whichever of the two solutions of a compared pair the estimate needs.  This is
the form the pair-level licences consume, and the one `Limit.diff_S3RegX` states at `β = 0` only.

Faithfulness: exact (`lem:P15-field` Step 1 at a shifted base index, at the difference; no source
label). -/
theorem diff_s3RegX_moment (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U') (t : ℝ)
    {q : ℕ} {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m)
    (k : LatticeVec d) :
    S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * (U.a t - U'.a t) beta k (xToEuclidean ζ)) :=
  s3RegX_moment_of_le (q0 := q0) (N := Nat.floor P.m + 2) (U.a t - U'.a t)
    (diff_isVelocityMomentFamilyOn CU CU' t) (diff_hareg CU CU' t)
    (fun α _ k' => diff_measFibre t α k' U U')
    (fun α hα k' => diff_integrable_mid CU CU' t k' α hα) hbeta (by omega) k

/-! ## Continuity of every retained fibre of the difference -/

/-- Every retained moment fibre of a class member is continuous in the velocity frequency: the
naming equations propagate `UnregClass.hareg` from `α = 0` to every retained `α`, with slack (a
retained `α` spends at most `⌊P.m⌋` of the `⌊P.m⌋ + 2` budget, leaving `C²` where `C⁰` is
needed). -/
theorem UnregClass.continuous_moment_fibre (CU : UnregClass P W q0 T M C_W gamma N U) (t : ℝ)
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) (k : LatticeVec d) :
    Continuous fun η : EuclideanSpace ℝ (Fin d) => U.a t α k η := by
  have hdeg : (∑ i, α i) ≤ Nat.floor P.m := by rwa [mem_multiIndexLeDeg] at hα
  exact continuous_of_comp_xToEuclidean
    (contDiff_moment_fibre_of_le (n := 0) (isVelocityMomentFamilyOn_of_full _ (U.hvel t))
      (CU.hareg t) hα (by omega) k).continuous

/-- Every retained moment fibre of the difference of two class members is continuous in the
velocity frequency — the same derivation at the difference family, and symmetric in the pair. -/
theorem diff_continuous_fibre (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U') (t : ℝ) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) (k : LatticeVec d) :
    Continuous fun η : EuclideanSpace ℝ (Fin d) => (U.a t - U'.a t) α k η := by
  have hdeg : (∑ i, α i) ≤ Nat.floor P.m := by rwa [mem_multiIndexLeDeg] at hα
  exact continuous_of_comp_xToEuclidean
    (contDiff_moment_fibre_of_le (n := 0) (diff_isVelocityMomentFamilyOn CU CU' t)
      (diff_hareg CU CU' t) hα (by omega) k).continuous

end Member

end

end Limit

end LandauDamping
