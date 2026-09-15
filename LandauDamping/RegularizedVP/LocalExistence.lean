import AnalysisBase.FunctionalAnalysis.AbstractODE.BanachContinuation
import LandauDamping.RegularizedVP.LocalLipschitz

/-!
# L6 -- local existence and uniqueness for `NL_ε`, and the `(∗)` predicate

`prop:P00B-local-existence` (L6): the regularized Cauchy problem `eq:P00B-ODE` has a
local `C¹` solution, unique among solutions with the same datum. The stage deliverable
is the uniform-local-existence predicate `AbstractODE.UniformLocalExistence E.NL T`,
which the continuation criterion of slice 6 consumes.

## Where the ODE theory comes from

`AbstractODE.{IsSolutionOn, UniformLocalExistence}` are `AnalysisBase`'s, and they are
**byte-identical** to the migration source's own `AbstractODE` module -- verified by
`diff`, both repos pinned at Mathlib `5e932f97dd`. So this slice re-points an import
prefix and changes nothing else: `PDE.FunctionalAnalysis.AbstractODE.BanachContinuation`
becomes `AnalysisBase.FunctionalAnalysis.AbstractODE.BanachContinuation`, same
`AbstractODE` namespace, same declarations.

The Picard–Lindelöf machinery itself is Mathlib's `IsPicardLindelof` and
`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`; uniqueness is Mathlib's
`ODE_solution_unique_of_mem_Icc_right`. Both need `[NormedSpace ℝ (Xast d M)]` (free from
the carrier's `InnerProductSpace ℂ` via `NormedSpace.complexToReal`) and
`[CompleteSpace (Xast d M)]` (slice 1's `instCompleteSpaceXast`) -- which is the point at
which `prop:P00B-Xast-Hilbert` is actually *used* rather than merely proved.

## The scalar spine

Two parameters drive everything:

* `nlConst E R` -- the L5 Lipschitz/growth constant at the **Lipschitz radius**
  `R' := 2R+2`, extracted from `regularizedNL_locallyLipschitz` by `Classical.choose`.
  The extra slack over the *confinement* radius `2R+1` is what makes the uniqueness
  argument work: both solutions stay in `{‖·‖ ≤ 2R+1}`, strictly inside the ball on
  which the field is Lipschitz.
* `localTime E R := min T (1/(2(nlConst E R + 1)))` -- the local existence time, a
  function of `R` **alone**: base-point and datum independent, which is exactly what
  `UniformLocalExistence` demands and what makes the continuation argument work. The `+1`
  keeps the time strictly positive even if L5's constant is `0`, and only enlarges
  constants, so no downstream bound is affected.

## The crux

`regularizedVP_solution_confined` is the one genuinely nontrivial step, and it is proved
for **any** solution, not just the constructed one -- which is what lets the uniqueness
clause be *unconstrained* (no a-priori bound assumed on the competitor). It is a
first-exit/continuity bootstrap: take `c` to be the supremum of the good prefix on which
`‖w‖ ≤ 2R+1`, show the bound survives at `c` by continuity, bound the displacement by the
mean-value inequality, and observe that if `c < b` the bound at `c` is *strict*, so
continuity extends the good prefix past `c` -- contradicting the supremum.

## Provenance

Ported from `PDE/Kinetic/RegularizedVP/LocalExistence.lean` at TestProject tag
`phase4-reference` (`d806e17`). Statements and proofs verbatim; the only changes are the
import re-point above and the justification comments this repo's style linter requires on
each raised `maxHeartbeats`. The two explicit `Mathlib.Analysis.ODE.*` imports of the
source are dropped as redundant: `Carrier/Weight.lean` imports `Mathlib` wholesale.
-/

open MeasureTheory
open scoped NNReal Topology

namespace RegularizedVP

variable {d M m N : ℕ} {ε s r T : ℝ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] {vDecayClass : Prop}

/-! ## Scalar parameters `nlConst` / `localTime` -/

/-- **The L5 Lipschitz/growth constant at the Picard radius `R' := 2R+2`.**

`nlConst E R` is the constant `L ≥ 0` whose existence is asserted by
`regularizedNL_locallyLipschitz E (2R+2) _`. The Lipschitz radius `2R+2` (rather than
the confinement radius `2R+1`) provides the strict interior slack the uniqueness
argument uses.

The `dite` guard makes the definition total in `R`: for the only radii that occur
(`R > 0`, hence `0 < 2R+2`) it selects the genuine constant via `Classical.choose`; for
the degenerate branch it is `0`. Both branches are nonnegative. -/
noncomputable def nlConst
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) (R : ℝ) : ℝ :=
  if h : 0 < 2 * R + 2 then
    Classical.choose (regularizedNL_locallyLipschitz E (2 * R + 2) h).1
  else 0

/-- `nlConst E R` is nonnegative (both `dite` branches are `≥ 0`; the genuine branch
inherits L5's nonnegativity clause). -/
theorem nlConst_nonneg
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) (R : ℝ) :
    0 ≤ nlConst E R := by
  unfold nlConst
  split_ifs with h
  · exact (Classical.choose_spec (regularizedNL_locallyLipschitz E (2 * R + 2) h).1).1
  · exact le_refl 0

/-- **Defining property of `nlConst`.** For `R > 0`, `nlConst E R` realizes the L5
Lipschitz/growth bound on the ball of radius `2R+2`. Consumed by the
`IsPicardLindelof` structure fields. -/
theorem nlConst_spec
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) (R : ℝ) (hR : 0 < R) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ f g : Xast d M,
      ‖f‖ ≤ 2 * R + 2 → ‖g‖ ≤ 2 * R + 2 →
        ‖E.NL t f‖ ≤ nlConst E R * (1 + ‖f‖) ∧
          ‖E.NL t f - E.NL t g‖ ≤ nlConst E R * ‖f - g‖ := by
  have h : 0 < 2 * R + 2 := by linarith
  have hnl : nlConst E R
      = Classical.choose (regularizedNL_locallyLipschitz E (2 * R + 2) h).1 := by
    simp only [nlConst, dif_pos h]
  rw [hnl]
  exact (Classical.choose_spec (regularizedNL_locallyLipschitz E (2 * R + 2) h).1).2

/-- **The Picard local-existence time** `localTime E R := min T (1/(2(nlConst+1)))`, a
function of the radius `R` alone (base-point and datum independent). -/
noncomputable def localTime
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) (R : ℝ) : ℝ :=
  min T (1 / (2 * (nlConst E R + 1)))

/-- `localTime E R ≤ T` (it is a `min` with `T`). -/
theorem localTime_le
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) (R : ℝ) :
    localTime E R ≤ T := by
  simp only [localTime]; exact min_le_left _ _

/-- `localTime E R > 0` whenever the horizon is positive. The `+1` in `nlConst + 1` keeps
the second `min` argument strictly positive irrespective of L5's constant. -/
theorem localTime_pos
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) (R : ℝ)
    (hT : 0 < T) :
    0 < localTime E R := by
  have ha : 0 < nlConst E R + 1 := by linarith [nlConst_nonneg E R]
  have h2 : 0 < 1 / (2 * (nlConst E R + 1)) := div_pos one_pos (by linarith)
  simp only [localTime]
  exact lt_min hT h2

/-- `0 ≤ localTime E R` whenever `0 ≤ T`. Unlike `localTime_pos` this needs only
nonnegativity of the horizon (available for any base point `t₀ ∈ [0,T]`), and is what the
Picard interval-membership argument uses. -/
theorem localTime_nonneg
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) (R : ℝ)
    (hT : 0 ≤ T) :
    0 ≤ localTime E R := by
  have h2 : (0 : ℝ) ≤ 1 / (2 * (nlConst E R + 1)) :=
    div_nonneg zero_le_one (by linarith [nlConst_nonneg E R])
  simp only [localTime]
  exact le_min hT h2

/-- **Picard interval-length condition** `((nlConst+1)·(2R+2)) · localTime ≤ R+1`, i.e.
`τ ≤ a / L` with `a := R+1` and `L := (nlConst+1)·(2R+2)`. Since `nlConst + 1 > 0`, the
velocity ceiling and the time `localTime ≤ 1/(2(nlConst+1))` multiply to at most
`(2R+2)/2 = R+1`. -/
theorem picard_mul_max_le
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) (R : ℝ)
    (hR : 0 < R) :
    ((nlConst E R + 1) * (2 * R + 2)) * localTime E R ≤ R + 1 := by
  have hL : 0 ≤ nlConst E R := nlConst_nonneg E R
  have ha : 0 < nlConst E R + 1 := by linarith
  have ha' : (nlConst E R + 1) ≠ 0 := ne_of_gt ha
  have hc : 0 ≤ (nlConst E R + 1) * (2 * R + 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hτ : localTime E R ≤ 1 / (2 * (nlConst E R + 1)) := by
    simp only [localTime]; exact min_le_right _ _
  calc ((nlConst E R + 1) * (2 * R + 2)) * localTime E R
      ≤ ((nlConst E R + 1) * (2 * R + 2)) * (1 / (2 * (nlConst E R + 1))) :=
        mul_le_mul_of_nonneg_left hτ hc
    _ = R + 1 := by field_simp

/-! ## Ball inclusions -- the strict interior slack `R+1 ⊆ 2R+1 ⊆ 2R+2` -/

/-- **Inner ball inclusion.** For a base point with `‖x₀‖ ≤ R`, the confinement ball
`closedBall x₀ (R+1)` lands inside the norm-`(2R+1)` slab. -/
theorem closedBall_subset_normLe
    (x₀ : Xast d M) (R : ℝ) (hx₀ : ‖x₀‖ ≤ R) :
    Metric.closedBall x₀ (R + 1) ⊆ {y : Xast d M | ‖y‖ ≤ 2 * R + 1} := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have htri : ‖y‖ - ‖x₀‖ ≤ ‖y - x₀‖ := norm_sub_norm_le y x₀
  simp only [Set.mem_setOf_eq]
  linarith

/-- **Outer ball inclusion.** The norm-`(2R+1)` slab sits strictly inside the L5
Lipschitz ball `closedBall 0 (2R+2)`. The strict slack `2R+1 < 2R+2` is what the
uniqueness argument exploits. -/
theorem normLe_subset_closedBall (R : ℝ) :
    {y : Xast d M | ‖y‖ ≤ 2 * R + 1} ⊆ Metric.closedBall (0 : Xast d M) (2 * R + 2) := by
  intro y hy
  simp only [Set.mem_setOf_eq] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith

/-! ## The `IsPicardLindelof` core (base-point parametric) -/

set_option maxHeartbeats 800000 in
-- Four Picard-Lindelof structure fields, each unifying an `NNReal`-valued parameter
-- against an `Lp`-instance norm on `Xast d M`, plus two `nlinarith` calls. Inherited
-- from the source, which needed the same limit.
/-- **The base-point-parametric `IsPicardLindelof` core.**

For radius `R > 0`, base time `t₀ ∈ [0,T]` and datum `x₀` with `‖x₀‖ ≤ R`, the field
`NL_ε` satisfies the four Picard–Lindelöf hypotheses over
`Icc t₀ (min T (t₀ + localTime E R))`, with centre-ball radius `a := R+1`, flow slack
`r := 0`, velocity ceiling `L := (nlConst E R + 1)·(2R+2)` and Lipschitz constant
`K := nlConst E R`.

The four fields come from L5 (at the Lipschitz radius `2R+2`) and the scalar spine:
`lipschitzOnWith` from the difference clause via `LipschitzOnWith.of_dist_le_mul` with
the inner ball inclusion; `continuousOn` from L5's joint continuity composed with the
affine slice `t ↦ (t,x)`; `norm_le` from the growth clause enlarged on the ball; and
`mul_max_le` from `picard_mul_max_le`.

Parametric in `t₀` so that both the `(∗)` predicate (arbitrary base point) and the named
local-solution surface (`t₀ = 0`) reuse it. -/
theorem regularizedVP_isPicardLindelof
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) T)
    (x₀ : Xast d M) (hx₀ : ‖x₀‖ ≤ R) :
    IsPicardLindelof (f := E.NL)
      (t₀ := (⟨t₀, Set.mem_Icc.mpr ⟨le_refl t₀,
        le_min ht₀.2 (by linarith [localTime_nonneg E R (le_trans ht₀.1 ht₀.2)])⟩⟩ :
          ↥(Set.Icc t₀ (min T (t₀ + localTime E R)))))
      (x₀ := x₀)
      (a := ⟨R + 1, by linarith⟩)
      (r := 0)
      (L := ⟨(nlConst E R + 1) * (2 * R + 2),
        mul_nonneg (by linarith [nlConst_nonneg E R]) (by linarith)⟩)
      (K := ⟨nlConst E R, nlConst_nonneg E R⟩) := by
  have hTnn : (0 : ℝ) ≤ T := le_trans ht₀.1 ht₀.2
  refine
    { lipschitzOnWith := ?_, continuousOn := ?_, norm_le := ?_, mul_max_le := ?_ }
  · -- (i) Lipschitz on `closedBall x₀ (R+1)`.
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) T :=
      ⟨le_trans ht₀.1 ht.1, le_trans ht.2 (min_le_left _ _)⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hx2 : ‖x‖ ≤ 2 * R + 2 := by
      have := closedBall_subset_normLe x₀ R hx₀ hx; simp only [Set.mem_setOf_eq] at this
      linarith
    have hy2 : ‖y‖ ≤ 2 * R + 2 := by
      have := closedBall_subset_normLe x₀ R hx₀ hy; simp only [Set.mem_setOf_eq] at this
      linarith
    simp only [dist_eq_norm]
    change ‖E.NL t x - E.NL t y‖ ≤ nlConst E R * ‖x - y‖
    exact (nlConst_spec E R hR t htIcc x y hx2 hy2).2
  · -- (ii) Continuity in time on the interval.
    intro x _hx
    have hcont : Continuous (Function.uncurry E.NL) :=
      (regularizedNL_locallyLipschitz E (2 * R + 2) (by linarith)).2
    exact (hcont.comp (continuous_id.prodMk continuous_const)).continuousOn
  · -- (iii) Norm bound `‖NL t x‖ ≤ L` on the ball.
    intro t ht x hx
    have htIcc : t ∈ Set.Icc (0 : ℝ) T :=
      ⟨le_trans ht₀.1 ht.1, le_trans ht.2 (min_le_left _ _)⟩
    have hx1 : ‖x‖ ≤ 2 * R + 1 := by
      have := closedBall_subset_normLe x₀ R hx₀ hx; simp only [Set.mem_setOf_eq] at this
      linarith
    have hx2 : ‖x‖ ≤ 2 * R + 2 := by linarith
    have hgrow := (nlConst_spec E R hR t htIcc x x hx2 hx2).1
    change ‖E.NL t x‖ ≤ (nlConst E R + 1) * (2 * R + 2)
    calc ‖E.NL t x‖
        ≤ nlConst E R * (1 + ‖x‖) := hgrow
      _ ≤ (nlConst E R + 1) * (2 * R + 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hx1 (nlConst_nonneg E R),
            nlConst_nonneg E R, hR, norm_nonneg x]
  · -- (iv) Interval-length condition `L · max (tmax - t₀) (t₀ - t₀) ≤ (R+1) - 0`.
    change (nlConst E R + 1) * (2 * R + 2) *
        max (min T (t₀ + localTime E R) - t₀) (t₀ - t₀) ≤ (R + 1) - 0
    rw [sub_self, sub_zero]
    have htmax_nonneg : 0 ≤ min T (t₀ + localTime E R) - t₀ := by
      have hle : t₀ ≤ min T (t₀ + localTime E R) :=
        le_min ht₀.2 (by linarith [localTime_nonneg E R hTnn])
      linarith
    rw [max_eq_left htmax_nonneg]
    have hle : min T (t₀ + localTime E R) - t₀ ≤ localTime E R := by
      have := min_le_right T (t₀ + localTime E R); linarith
    calc (nlConst E R + 1) * (2 * R + 2) * (min T (t₀ + localTime E R) - t₀)
        ≤ (nlConst E R + 1) * (2 * R + 2) * localTime E R :=
          mul_le_mul_of_nonneg_left hle
            (mul_nonneg (by linarith [nlConst_nonneg E R]) (by linarith))
      _ ≤ R + 1 := picard_mul_max_le E R hR

/-! ## Existence of an `IsSolutionOn` solution -/

/-- **Existence** of a solution of `∂ₜw = NL_ε t w` with `w t₀ = x₀`.

Feeds the Picard–Lindelöf core into Mathlib's
`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`, which needs
`[NormedSpace ℝ (Xast d M)]` (free from the carrier's `InnerProductSpace ℂ` via
`NormedSpace.complexToReal`) and `[CompleteSpace (Xast d M)]` (slice 1). It returns `α`
with `α t₀ = x₀` and the within-`Icc` derivative law.

Since the core fixes `tmin := t₀` and `tmax := min T (t₀ + localTime E R)`, that
conclusion is *definitionally* `AbstractODE.IsSolutionOn E.NL α t₀ (min T (t₀ + localTime E R))`;
the subtype coercion `↑(⟨t₀, _⟩ : Icc t₀ _) = t₀` is `rfl`, so the initial-value clause
transports without conversion. -/
theorem regularizedVP_solution_exists
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) T)
    (x₀ : Xast d M) (hx₀ : ‖x₀‖ ≤ R) :
    ∃ w : ℝ → Xast d M, w t₀ = x₀ ∧
      AbstractODE.IsSolutionOn E.NL w t₀ (min T (t₀ + localTime E R)) := by
  obtain ⟨α, hα0, hα⟩ :=
    (regularizedVP_isPicardLindelof E R hR t₀ ht₀ x₀ hx₀).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, hα⟩

/-! ## Right-derivative helper, and a-priori confinement (the crux) -/

/-- **The one-sided (`Ici`) right-derivative form.**

From a solution on `[a,b]` (the `Icc`-form within-derivative of `IsSolutionOn`), at any
interior-left point `t ∈ [a,b)` the curve has the one-sided right derivative
`HasDerivWithinAt w (NL_ε t (w t)) (Ici t) t` -- the form Mathlib's
`ODE_solution_unique_of_mem_Icc_right` consumes.

Restrict the `Icc a b` derivative to `Icc t b`, then use `𝓝[Icc t b] t = 𝓝[Ici t] t`,
valid because `Icc t b = Ici t ∩ Iic b` and `Iic b ∈ 𝓝 t` for `t < b`. -/
theorem isSolutionOn_hasDerivWithinAt_Ici
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    {w : ℝ → Xast d M} {a b : ℝ}
    (hw : AbstractODE.IsSolutionOn E.NL w a b)
    {t : ℝ} (ht : t ∈ Set.Ico a b) :
    HasDerivWithinAt w (E.NL t (w t)) (Set.Ici t) t := by
  have htIcc : t ∈ Set.Icc a b := ⟨ht.1, le_of_lt ht.2⟩
  have hmono : HasDerivWithinAt w (E.NL t (w t)) (Set.Icc t b) t :=
    (hw t htIcc).mono (Set.Icc_subset_Icc_left ht.1)
  rw [← Set.Ici_inter_Iic] at hmono
  exact (hasDerivWithinAt_inter (Iic_mem_nhds ht.2)).mp hmono

set_option maxHeartbeats 1600000 in
-- The first-exit bootstrap is the longest single proof in the stage: a `sSup` over a
-- good-prefix set, a `ContinuousWithinAt.closure_le` limit argument, a mean-value
-- inequality on the carrier, and four `nlinarith`/`linarith` closures, all over
-- `Lp`-instance norms. Inherited from the source at the same limit.
/-- **A-priori confinement of *any* solution** (the crux).

For **any** `w` with `w t₀ = x₀` (`‖x₀‖ ≤ R`) solving `∂ₜw = NL_ε t w` on `[t₀,b]` with
`b ≤ min T (t₀ + localTime E R)` and `t₀ ∈ [0,T]`, every value stays in the confinement
slab: `‖w t‖ ≤ 2R+1` on `[t₀,b]`.

Proving it for *any* solution rather than only the constructed one is what makes the
uniqueness clause unconstrained -- no a-priori bound is assumed on the competitor.

**First-exit bootstrap.** Let `c := sSup` of the good prefix
`{u ∈ [t₀,b] | ‖w ·‖ ≤ 2R+1 on [t₀,u]}`. The bound holds on the closed `[t₀,c]` (below
`c` by sup approximation; at `c` by continuity, via `ContinuousWithinAt.closure_le` over
`Ico t₀ c`). On `[t₀,c]` the field is bounded by `C := (nlConst+1)(2R+2)`, so the
mean-value bound gives `‖w c - x₀‖ ≤ C(c - t₀)`. If `c < b` then `c - t₀ < localTime`, so
`C(c-t₀) < C·localTime ≤ R+1` **strictly**, forcing `‖w c‖ < 2R+1`; continuity then
extends the good prefix strictly past `c`, contradicting `c = sSup`. Hence `c = b`. -/
theorem regularizedVP_solution_confined
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) T)
    (x₀ : Xast d M) (hx₀ : ‖x₀‖ ≤ R)
    {w : ℝ → Xast d M} {b : ℝ}
    (hw0 : w t₀ = x₀)
    (hw : AbstractODE.IsSolutionOn E.NL w t₀ b)
    (hb : b ≤ min T (t₀ + localTime E R)) :
    ∀ t ∈ Set.Icc t₀ b, ‖w t‖ ≤ 2 * R + 1 := by
  set C : ℝ := (nlConst E R + 1) * (2 * R + 2) with hC
  have hCpos : 0 < C := by
    rw [hC]; exact mul_pos (by linarith [nlConst_nonneg E R]) (by linarith)
  have hb_le_T : b ≤ T := le_trans hb (min_le_left _ _)
  have hb_le : b ≤ t₀ + localTime E R := le_trans hb (min_le_right _ _)
  by_cases hbt : t₀ ≤ b
  · -- field bound along confined points
    have hfield : ∀ τ ∈ Set.Icc t₀ b, ‖w τ‖ ≤ 2 * R + 1 →
        ‖E.NL τ (w τ)‖ ≤ C := by
      intro τ hτ hτb
      have hτT : τ ∈ Set.Icc (0 : ℝ) T := ⟨le_trans ht₀.1 hτ.1, le_trans hτ.2 hb_le_T⟩
      have hτ2 : ‖w τ‖ ≤ 2 * R + 2 := by linarith
      have hgrow := (nlConst_spec E R hR τ hτT (w τ) (w τ) hτ2 hτ2).1
      rw [hC]
      calc ‖E.NL τ (w τ)‖ ≤ nlConst E R * (1 + ‖w τ‖) := hgrow
        _ ≤ (nlConst E R + 1) * (2 * R + 2) := by
            nlinarith [nlConst_nonneg E R, hτb, hR,
              mul_nonneg (nlConst_nonneg E R)
                (by linarith [hτb] : (0 : ℝ) ≤ 2 * R + 1 - ‖w τ‖)]
    -- mean-value integral bound on `[t₀, c]`
    have hmvt : ∀ c, t₀ ≤ c → c ≤ b →
        (∀ τ ∈ Set.Icc t₀ c, ‖w τ‖ ≤ 2 * R + 1) → ‖w c - x₀‖ ≤ C * (c - t₀) := by
      intro c hc1 hc2 hbound
      have hsub : Set.Icc t₀ c ⊆ Set.Icc t₀ b := Set.Icc_subset_Icc_right hc2
      have hderiv : ∀ τ ∈ Set.Icc t₀ c,
          HasDerivWithinAt w (E.NL τ (w τ)) (Set.Icc t₀ c) τ :=
        fun τ hτ => (hw τ (hsub hτ)).mono hsub
      have hboundC : ∀ τ ∈ Set.Icc t₀ c, ‖E.NL τ (w τ)‖ ≤ C :=
        fun τ hτ => hfield τ (hsub hτ) (hbound τ hτ)
      have hmvt0 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hderiv hboundC (convex_Icc t₀ c)
        (Set.left_mem_Icc.mpr hc1) (Set.right_mem_Icc.mpr hc1)
      rw [hw0] at hmvt0
      rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ c - t₀)] at hmvt0
    -- the good-prefix set and its supremum
    set goodSet : Set ℝ :=
      {u : ℝ | u ∈ Set.Icc t₀ b ∧ ∀ τ ∈ Set.Icc t₀ u, ‖w τ‖ ≤ 2 * R + 1} with hgs
    have ht₀_mem : t₀ ∈ goodSet := by
      rw [hgs, Set.mem_setOf_eq]
      refine ⟨⟨le_refl _, hbt⟩, ?_⟩
      intro τ hτ
      have hτ0 : τ = t₀ := le_antisymm hτ.2 hτ.1
      rw [hτ0, hw0]; linarith
    have hbdd : BddAbove goodSet := by
      refine ⟨b, ?_⟩
      intro x hx
      rw [hgs, Set.mem_setOf_eq] at hx
      exact hx.1.2
    have hne : goodSet.Nonempty := ⟨t₀, ht₀_mem⟩
    set c : ℝ := sSup goodSet with hc_def
    have hc1 : t₀ ≤ c := le_csSup hbdd ht₀_mem
    have hc2 : c ≤ b := by
      apply csSup_le hne
      intro x hx
      rw [hgs, Set.mem_setOf_eq] at hx
      exact hx.1.2
    -- the bound holds on the closed interval `[t₀, c]`
    have hboundc : ∀ τ ∈ Set.Icc t₀ c, ‖w τ‖ ≤ 2 * R + 1 := by
      intro τ hτ
      rcases lt_or_eq_of_le hτ.2 with hτc | hτc
      · obtain ⟨e, he_mem, he_gt⟩ := exists_lt_of_lt_csSup hne hτc
        rw [hgs, Set.mem_setOf_eq] at he_mem
        exact he_mem.2 τ ⟨hτ.1, le_of_lt he_gt⟩
      · subst hτc
        rcases eq_or_lt_of_le hc1 with hc0 | hc0
        · rw [← hc0, hw0]; linarith
        · have hbleft : ∀ ρ ∈ Set.Ico t₀ c, ‖w ρ‖ ≤ 2 * R + 1 := by
            intro ρ hρ
            obtain ⟨e, he_mem, he_gt⟩ := exists_lt_of_lt_csSup hne hρ.2
            rw [hgs, Set.mem_setOf_eq] at he_mem
            exact he_mem.2 ρ ⟨hρ.1, le_of_lt he_gt⟩
          have hxcl : c ∈ closure (Set.Ico t₀ c) := by
            rw [closure_Ico (ne_of_lt hc0)]; exact Set.right_mem_Icc.mpr (le_of_lt hc0)
          have hcont : ContinuousWithinAt (fun t => ‖w t‖) (Set.Ico t₀ c) c :=
            (((hw c ⟨hc1, hc2⟩).continuousWithinAt).norm).mono
              (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right hc2))
          exact ContinuousWithinAt.closure_le hxcl hcont continuousWithinAt_const hbleft
    -- `c = b`
    have hcb : c = b := by
      by_contra hcb
      have hlt : c < b := lt_of_le_of_ne hc2 hcb
      have hwc : ‖w c - x₀‖ ≤ C * (c - t₀) := hmvt c hc1 hc2 hboundc
      have hslack : C * (c - t₀) < R + 1 := by
        have h1 : c - t₀ < localTime E R := by
          have : c < t₀ + localTime E R := lt_of_lt_of_le hlt hb_le
          linarith
        have h2 : C * (c - t₀) < C * localTime E R := by
          nlinarith [mul_pos hCpos (by linarith : (0 : ℝ) < localTime E R - (c - t₀))]
        have h3 : C * localTime E R ≤ R + 1 := by rw [hC]; exact picard_mul_max_le E R hR
        linarith
      have hnormc : ‖w c‖ < 2 * R + 1 := by
        have htri : ‖w c‖ - ‖x₀‖ ≤ ‖w c - x₀‖ := norm_sub_norm_le (w c) x₀
        linarith
      -- continuity extends the good prefix strictly past `c`
      have htend : Filter.Tendsto (fun t => ‖w t‖)
          (𝓝[Set.Icc t₀ b] c) (𝓝 (‖w c‖)) :=
        ((hw c ⟨hc1, hc2⟩).continuousWithinAt).norm
      have hev2 : ∀ᶠ y in 𝓝 (‖w c‖), y < 2 * R + 1 := Iio_mem_nhds hnormc
      have hmem : ∀ᶠ t in 𝓝[Set.Icc t₀ b] c, ‖w t‖ < 2 * R + 1 := htend.eventually hev2
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
      set c' : ℝ := min b (c + δ / 2) with hc'
      have hc'_gt : c < c' := lt_min hlt (by linarith)
      have hc'_le_b : c' ≤ b := min_le_left _ _
      have hc'_mem : c' ∈ goodSet := by
        rw [hgs, Set.mem_setOf_eq]
        refine ⟨⟨le_trans hc1 (le_of_lt hc'_gt), hc'_le_b⟩, ?_⟩
        intro τ hτ
        by_cases hτc : τ ≤ c
        · exact hboundc τ ⟨hτ.1, hτc⟩
        · have hτc' : c < τ := not_le.mp hτc
          have hball : τ ∈ Metric.ball c δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith : (0 : ℝ) < τ - c)]
            have hτub : τ ≤ c' := hτ.2
            have hc'ub : c' ≤ c + δ / 2 := min_le_right _ _
            linarith
          have hτIcc : τ ∈ Set.Icc t₀ b := ⟨hτ.1, le_trans hτ.2 hc'_le_b⟩
          have hlt' : ‖w τ‖ < 2 * R + 1 := hsub ⟨hball, hτIcc⟩
          linarith
      have hle : c' ≤ c := le_csSup hbdd hc'_mem
      linarith
    intro t ht
    exact hboundc t (by rw [hcb]; exact ht)
  · -- empty interval `[t₀, b]`
    intro t ht
    exact absurd (le_trans ht.1 ht.2) hbt

/-! ## Unconstrained local uniqueness -/

set_option maxHeartbeats 800000 in
-- Eight `ODE_solution_unique_of_mem_Icc_right` side goals, each carrying an
-- `NNReal`-valued Lipschitz constant and `Metric.closedBall` membership on the
-- `Lp`-normed carrier. Inherited from the source.
/-- **Unconstrained local uniqueness.**

Any two solutions on `[t₀, min T (t₀ + localTime E R)]` sharing the initial value `x₀`
(with `‖x₀‖ ≤ R`) agree on the whole interval.

A direct application of Mathlib's `ODE_solution_unique_of_mem_Icc_right` with the fixed
Lipschitz set `closedBall 0 (2R+2)`, constant `K := nlConst E R`, and endpoints `t₀` and
`min T (t₀ + localTime E R)`. Membership in the Lipschitz ball comes from the confinement
bound `‖·‖ ≤ 2R+1 ≤ 2R+2` -- the strict slack keeps both solutions inside the ball over
the whole interval, so no clopen globalization is needed. -/
theorem regularizedVP_solution_unique
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) T)
    (x₀ : Xast d M) (hx₀ : ‖x₀‖ ≤ R)
    {w w' : ℝ → Xast d M}
    (hw0 : w t₀ = x₀)
    (hw : AbstractODE.IsSolutionOn E.NL w t₀ (min T (t₀ + localTime E R)))
    (hw'0 : w' t₀ = x₀)
    (hw' : AbstractODE.IsSolutionOn E.NL w' t₀ (min T (t₀ + localTime E R))) :
    Set.EqOn w w' (Set.Icc t₀ (min T (t₀ + localTime E R))) := by
  set b : ℝ := min T (t₀ + localTime E R) with hb_def
  have hb_le_T : b ≤ T := hb_def ▸ min_le_left _ _
  -- a-priori confinement of both solutions
  have hconf_w : ∀ t ∈ Set.Icc t₀ b, ‖w t‖ ≤ 2 * R + 1 :=
    regularizedVP_solution_confined E R hR t₀ ht₀ x₀ hx₀ hw0 hw hb_def.le
  have hconf_w' : ∀ t ∈ Set.Icc t₀ b, ‖w' t‖ ≤ 2 * R + 1 :=
    regularizedVP_solution_confined E R hR t₀ ht₀ x₀ hx₀ hw'0 hw' hb_def.le
  refine ODE_solution_unique_of_mem_Icc_right
    (v := E.NL) (K := ⟨nlConst E R, nlConst_nonneg E R⟩)
    (s := fun _ => Metric.closedBall (0 : Xast d M) (2 * R + 2))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- (hv) Lipschitz on `closedBall 0 (2R+2)`.
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) T :=
      ⟨le_trans ht₀.1 ht.1, le_trans (le_of_lt ht.2) hb_le_T⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    simp only [dist_eq_norm]
    change ‖E.NL t x - E.NL t y‖ ≤ nlConst E R * ‖x - y‖
    exact (nlConst_spec E R hR t htIcc x y hx hy).2
  · -- (hf) `ContinuousOn w`.
    exact fun t ht => (hw t ht).continuousWithinAt
  · -- (hf') one-sided derivative of `w`.
    exact fun t ht => isSolutionOn_hasDerivWithinAt_Ici E hw ht
  · -- (hfs) `w t ∈ closedBall 0 (2R+2)`.
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    have := hconf_w t ⟨ht.1, le_of_lt ht.2⟩
    linarith
  · -- (hg) `ContinuousOn w'`.
    exact fun t ht => (hw' t ht).continuousWithinAt
  · -- (hg') one-sided derivative of `w'`.
    exact fun t ht => isSolutionOn_hasDerivWithinAt_Ici E hw' ht
  · -- (hgs) `w' t ∈ closedBall 0 (2R+2)`.
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    have := hconf_w' t ⟨ht.1, le_of_lt ht.2⟩
    linarith
  · -- (ha) shared initial value.
    exact hw0.trans hw'0.symm

/-! ## The `(∗)` uniform-local-existence deliverable -/

/-- **Uniform local existence `(∗)`** for `NL_ε`: the predicate
`AbstractODE.UniformLocalExistence E.NL T`, which the continuation criterion consumes.

For every radius `R > 0` the single local time `δ := localTime E R` -- a function of `R`
**alone**, base-point and datum independent -- works for every base point `t₀ ∈ [0,T]`
and every datum `u₀` with `‖u₀‖ ≤ R`. Positivity of `δ` needs `0 < T`, supplied by `hT`
(the bundle carries no horizon-positivity field, and the continuation theorem already has
`0 < T` in scope). Existence is `regularizedVP_solution_exists`, whose horizon
`min T (t₀ + δ)` is definitionally the required one; uniqueness is the full unconstrained
`EqOn` of `regularizedVP_solution_unique`.

Although the continuation theorem uses only the existence half, this deliverable supplies
the whole predicate including uniqueness. -/
theorem regularizedVP_uniformLocalExistence
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (hT : 0 < T) :
    AbstractODE.UniformLocalExistence E.NL T := by
  intro R hR
  refine ⟨localTime E R, localTime_pos E R hT, ?_⟩
  intro t₀ ht₀ u₀ hu₀
  obtain ⟨w, hw0, hw⟩ := regularizedVP_solution_exists E R hR t₀ ht₀ u₀ hu₀
  exact ⟨w, ⟨hw0, hw⟩, fun w' hw'0 hw' =>
    regularizedVP_solution_unique E R hR t₀ ht₀ u₀ hu₀ hw0 hw hw'0 hw'⟩

/-! ## The named `C¹` local-solution surface -/

set_option maxHeartbeats 1600000 in
-- The `C¹` upgrade goes through `contDiffOn_succ_iff_derivWithin`, which forces
-- elaboration of `derivWithin` at the `Lp`-normed carrier and a `WithTop ℕ∞` cast, on top
-- of the existence and uniqueness instantiations. Inherited from the source.
/-- **The named local-solution surface** (L6, `prop:P00B-local-existence`).

For any datum `f_in` with `‖f_in‖ ≤ R`, the regularized ODE has a local `C¹` solution `f`
on `[0,τ]` with `f 0 = f_in`, unique among all solutions on `[0,τ]` with that datum, where

    τ := min T (localTime E (max R 1))

is a function of `R` alone. Using `R' := max R 1` keeps the radius strictly positive (the
existence and uniqueness lemmas need `R' > 0`) while still dominating `‖f_in‖ ≤ R ≤ R'`.

The uniqueness clause is rendered as an explicit `EqOn`-on-`Icc` rather than a literal
`∃!` over `ℝ → Xast`: the latter is *unprovable*, since solutions may take arbitrary junk
values off `[0,τ]`. This matches how `(∗)` states it.

The genuinely new content is the `C¹` upgrade of Mathlib's within-`Icc`
`HasDerivWithinAt` solution: via `contDiffOn_succ_iff_derivWithin` (the interval has
`UniqueDiffOn` since `0 < τ`), differentiability is the `IsSolutionOn` derivative itself,
and continuity of `derivWithin f (Icc 0 τ) = NL_ε ∘ (id, f)` comes from L5's joint
continuity composed with the continuous curve `t ↦ (t, f t)`. -/
theorem regularizedVP_localSolution
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (hT : 0 < T) (f_in : Xast d M) (R : ℝ) (hR : ‖f_in‖ ≤ R) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧
      ∃ f : ℝ → Xast d M, ContDiffOn ℝ 1 f (Set.Icc 0 τ) ∧ f 0 = f_in ∧
        AbstractODE.IsSolutionOn E.NL f 0 τ ∧
        (∀ g : ℝ → Xast d M, g 0 = f_in →
          AbstractODE.IsSolutionOn E.NL g 0 τ → Set.EqOn f g (Set.Icc 0 τ)) := by
  -- enlarge the radius to `R' := max R 1 > 0` (still dominates `‖f_in‖`)
  set R' : ℝ := max R 1 with hR'def
  have hR'pos : 0 < R' := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hfin : ‖f_in‖ ≤ R' := le_trans hR (le_max_left R 1)
  have h0T : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_refl 0, hT.le⟩
  have hτpos : 0 < min T (localTime E R') := lt_min hT (localTime_pos E R' hT)
  -- existence at base point `t₀ = 0`
  obtain ⟨w, hw0, hw0sol⟩ := regularizedVP_solution_exists E R' hR'pos 0 h0T f_in hfin
  -- the `0 + localTime` horizon is the exposed `min T (localTime E R')`
  have hwsol : AbstractODE.IsSolutionOn E.NL w 0 (min T (localTime E R')) := by
    rw [← zero_add (localTime E R')]; exact hw0sol
  refine ⟨min T (localTime E R'), hτpos, min_le_left _ _, w, ?_, hw0, hwsol, ?_⟩
  · -- C¹ upgrade
    have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (min T (localTime E R'))) :=
      uniqueDiffOn_Icc hτpos
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
      contDiffOn_succ_iff_derivWithin huniq]
    refine ⟨fun t ht => (hwsol t ht).differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    -- `derivWithin w (Icc 0 τ) = fun t => NL_ε t (w t)` on the interval
    have hderiv_eq :
        Set.EqOn (derivWithin w (Set.Icc (0 : ℝ) (min T (localTime E R'))))
          (fun t => E.NL t (w t)) (Set.Icc 0 (min T (localTime E R'))) :=
      fun t ht => (hwsol t ht).derivWithin (huniq t ht)
    refine ContinuousOn.congr ?_ hderiv_eq
    -- continuity of `t ↦ NL_ε t (w t)` via L5 joint continuity ∘ the continuous curve
    have hcont : Continuous (Function.uncurry E.NL) :=
      (regularizedNL_locallyLipschitz E (2 * R' + 2) (by linarith)).2
    have hwcont : ContinuousOn w (Set.Icc 0 (min T (localTime E R'))) :=
      fun t ht => (hwsol t ht).continuousWithinAt
    have hcurve : ContinuousOn (fun t => (t, w t))
        (Set.Icc 0 (min T (localTime E R'))) :=
      continuousOn_id.prodMk hwcont
    exact hcont.comp_continuousOn hcurve
  · -- uniqueness, transporting the `0 + localTime` horizon
    intro g hg0 hgsol
    have hgsol' : AbstractODE.IsSolutionOn E.NL g 0 (min T ((0 : ℝ) + localTime E R')) := by
      rw [zero_add]; exact hgsol
    have heq :=
      regularizedVP_solution_unique E R' hR'pos 0 h0T f_in hfin hw0 hw0sol hg0 hgsol'
    rwa [zero_add] at heq

end RegularizedVP
