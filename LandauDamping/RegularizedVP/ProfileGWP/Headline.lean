import LandauDamping.RegularizedVP.ProfileGWP.Surfaces

/-!
# P00 -- the maximal-solution packaging and the GWP headline

The capstone of Stage 7: `regularizedVP_gwp_headline`, the unique global
`C¹([0,T); X_*)` solution of the regularized profile Vlasov–Poisson equation
`∂ₜ f_ε = NL_ε(t, f_ε)`, `f_ε 0 = f_in`.

Two pieces of genuine content precede it:

* `regularizedVP_overlap_uniqueness` -- the `[0,T]`-capped overlap-uniqueness clause the
  abstract maximal-solution constructor needs. It mirrors slice 4's uniqueness proof but
  replaces the `localTime` confinement bound with a **compactness** bound: on the compact
  overlap each continuous solution is bounded, giving a common radius, after which the
  Lipschitz ball argument closes it. The horizon cap `b, b' ≤ T` is not decoration -- the
  bundle's Lipschitz data lives only on `[0,T]`, and the cap is exactly what the abstract
  constructor's own glued candidate assumes.
* `mr2_maximalSolution` -- the maximal clause of MR2, which slice 4 could not state
  (there was no `IsMaximalSolution` yet). It feeds `AbstractODE.exists_isMaximalSolution`
  its two inputs: uniform local existence `(∗)` and the overlap uniqueness above. No
  `CompleteSpace` hypothesis is needed for this step.

## What the headline says, and what it is conditional on

For horizon `T > 0` and any datum `f_in ∈ X_*` there is `f : ℝ → X_*` which starts at the
datum, is a **maximal solution reaching the horizon** (`IsMaximalSolution E.NL T f T`, so
the maximal existence interval is all of `[0,T)`), obeys the verbatim MR4 finite-interval
`X_*` bound, and is **unique** among maximal solutions with that datum.

It is **bundle-conditional on `E`**, deliberately and visibly. Unconditionality needs an
instantiation of `ImportedRegularizedEstimates`, which needs the P03 → `X_*` Gevrey-product
bridge that the source itself defers to a separate packet. Stage 7 never instantiates the
bundle, and nothing here pretends otherwise.

The `L²` ceiling is the second hypothesis, `hL2ceil`: every maximal solution started at
`f_in` admits a finite physical-`L²` ceiling on its existence interval. Slice 5 discharged
the ceiling for the *two-sided differentiable* case (L10); a maximal solution is only
differentiable within `[0,Tmax)`, so that discharge does not reach here. Closing it needs a
within-derivative energy identity in `AnalysisBase` -- registered as `DEC-8`, not left
implicit. In an instantiation the ceiling is supplied by `mr4_L2_ceiling`.

## Provenance

Ported from `PDE/Kinetic/RegularizedVP/RegularizedProfileGWP.lean` (the `M009.e`, `M009.f`
and `M010` assembly) at TestProject tag `phase4-reference` (`d806e17`). Statements and
proofs verbatim modulo the `physRep` substitution.
-/

open MeasureTheory
open Geometry
open scoped NNReal Topology

namespace RegularizedVP

variable {d M m N : ℕ} {ε s r T : ℝ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] {vDecayClass : Prop}

/-- **`[0,T]`-capped overlap uniqueness.**

Any two solutions of `∂ₜ· = NL_ε t ·` started at the same value on existence intervals
`[0,b]`, `[0,b']` with `b, b' ≤ T` agree on the overlap `[0, min b b']`. This is the
`hUniq` clause `AbstractODE.exists_isMaximalSolution` consumes.

The horizon cap matches the cap built into the abstract constructor's glued candidate, and
it is exactly the restriction the bundle can supply: its Lipschitz and growth data
(`nlConst_spec`, from L5) live only on `t ∈ [0,T]`.

The proof mirrors slice 4's `regularizedVP_solution_unique` but replaces the `localTime`
confinement sup-bound with a **compactness** sup-bound: on the compact overlap each
continuous solution is bounded, which folds into a common radius `R₀ ≥ 0`; with the
Lipschitz radius `R' := 2R₀+2` both solutions stay inside `closedBall 0 (2R'+2)`, and
`ODE_solution_unique_of_mem_Icc_right` closes it. No analytic content beyond the bundle's
L5/L6 data is used. -/
theorem regularizedVP_overlap_uniqueness
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) :
    ∀ (b b' : ℝ) (v w : ℝ → Xast d M), b ≤ T → b' ≤ T → v 0 = w 0 →
      AbstractODE.IsSolutionOn E.NL v 0 b →
      AbstractODE.IsSolutionOn E.NL w 0 b' →
      Set.EqOn v w (Set.Icc 0 (min b b')) := by
  intro b b' v w hbT hb'T h0 hv hw
  rcases le_or_gt (min b b') 0 with hL0 | hL0
  · -- Degenerate overlap: `Icc 0 (min b b') ⊆ {0}`, where the data agree.
    intro t ht
    have ht0 : t = 0 := le_antisymm (le_trans ht.2 hL0) ht.1
    rw [ht0]; exact h0
  · -- Genuine overlap `0 < L := min b b'`. Restrict both solutions to `[0,L]`.
    set L : ℝ := min b b' with hLdef
    have hvL : AbstractODE.IsSolutionOn E.NL v 0 L := hv.mono le_rfl (min_le_left b b')
    have hwL : AbstractODE.IsSolutionOn E.NL w 0 L := hw.mono le_rfl (min_le_right b b')
    have hLT : L ≤ T := le_trans (min_le_left b b') hbT
    have hcontv : ContinuousOn v (Set.Icc 0 L) := fun t ht => (hvL t ht).continuousWithinAt
    have hcontw : ContinuousOn w (Set.Icc 0 L) := fun t ht => (hwL t ht).continuousWithinAt
    -- Compactness sup-bounds on `[0,L]`, folded into a single radius `R₀ ≥ 0`.
    obtain ⟨Rv, hRv⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontv
    obtain ⟨Rw, hRw⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontw
    set R₀ : ℝ := max (max Rv Rw) 0 with hR₀def
    have hR₀0 : 0 ≤ R₀ := le_max_right _ _
    have hR₀v : ∀ t ∈ Set.Icc (0 : ℝ) L, ‖v t‖ ≤ R₀ := fun t ht =>
      le_trans (hRv t ht) (le_trans (le_max_left Rv Rw) (le_max_left _ _))
    have hR₀w : ∀ t ∈ Set.Icc (0 : ℝ) L, ‖w t‖ ≤ R₀ := fun t ht =>
      le_trans (hRw t ht) (le_trans (le_max_right Rv Rw) (le_max_left _ _))
    -- Lipschitz radius `R' := 2R₀+2 > 0` (slice 4's convention).
    set R' : ℝ := 2 * R₀ + 2 with hR'def
    have hR'pos : 0 < R' := by rw [hR'def]; linarith
    have hball : ∀ x : Xast d M, ‖x‖ ≤ R₀ → ‖x‖ ≤ 2 * R' + 2 := fun x hx => by
      rw [hR'def]; linarith
    refine ODE_solution_unique_of_mem_Icc_right
      (v := E.NL) (K := ⟨nlConst E R', nlConst_nonneg E R'⟩)
      (s := fun _ => Metric.closedBall (0 : Xast d M) (2 * R' + 2))
      ?_ hcontv ?_ ?_ hcontw ?_ ?_ h0
    · -- (hv) Lipschitz on the ball, from `nlConst_spec` on `[0,T] ⊇ [0,L]`.
      intro t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1, le_trans (le_of_lt ht.2) hLT⟩
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hx hy
      simp only [dist_eq_norm]
      change ‖E.NL t x - E.NL t y‖ ≤ nlConst E R' * ‖x - y‖
      exact (nlConst_spec E R' hR'pos t htIcc x y hx hy).2
    · -- (hf') one-sided derivative of `v`.
      exact fun t ht => isSolutionOn_hasDerivWithinAt_Ici E hvL ht
    · -- (hfs) `v t ∈ closedBall 0 (2R'+2)`.
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hball _ (hR₀v t ⟨ht.1, le_of_lt ht.2⟩)
    · -- (hg') one-sided derivative of `w`.
      exact fun t ht => isSolutionOn_hasDerivWithinAt_Ici E hwL ht
    · -- (hgs) `w t ∈ closedBall 0 (2R'+2)`.
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hball _ (hR₀w t ⟨ht.1, le_of_lt ht.2⟩)

/-- **MR2 -- maximal-solution existence** (the clause slice 4 deferred).

For any datum `f_in` there is `f : ℝ → X_*` and a maximal time `Tmax` with `f 0 = f_in` and
`IsMaximalSolution E.NL T f Tmax`: `f` solves the ODE on `[0,Tmax)`, starts at the datum,
and admits no strict forward extension agreeing with it there. The `C¹` regularity on
`[0,Tmax)` is carried by the predicate itself.

`AbstractODE.exists_isMaximalSolution` fed its two regularized-VP inputs: uniform local
existence `(∗)` from slice 4, and the `[0,T]`-capped overlap uniqueness above. -/
theorem mr2_maximalSolution
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (hT : 0 < T) (f_in : Xast d M) :
    ∃ (f : ℝ → Xast d M) (Tmax : ℝ), f 0 = f_in ∧
      AbstractODE.IsMaximalSolution E.NL T f Tmax :=
  AbstractODE.exists_isMaximalSolution hT (regularizedVP_uniformLocalExistence E hT)
    (regularizedVP_overlap_uniqueness E) f_in

/-- **The P00 headline: a unique global `C¹([0,T); X_*)` solution.**

For the regularized profile Vlasov–Poisson equation `∂ₜ f_ε = NL_ε(t, f_ε)` over the bundle
`E`, with horizon `T > 0` and any datum `f_in ∈ X_*`, there is `f : ℝ → X_*` which

* starts at the datum, `f 0 = f_in`;
* is a **maximal solution reaching the horizon** (`IsMaximalSolution E.NL T f T`, i.e.
  `T_ε^max = T`), so the maximal existence interval is all of `[0,T)` -- the finite-horizon
  realization of the source's idealized `[0,∞)`;
* obeys the verbatim MR4 finite-interval bound
  `‖f t‖_{X_*} ≤ (‖f_in‖_{X_*} + C)·exp(C·(1 + ‖f_in‖_{L²}))` on `[0,T)`;
* is **unique**: any maximal solution started at the same datum agrees with `f` on `[0,T)`.

**Pure assembly** of three landed surfaces, with no analytic content re-derived:
`mr2_maximalSolution` supplies the maximal solution; `mr4_continuation_global` turns the
`L²` ceiling into globality plus the verbatim bound; `regularizedVP_overlap_uniqueness`
forces two maximal solutions with the same datum to coincide.

**Conditionality, stated where a reader will see it.** Bundle-conditional on `E`; full
unconditionality needs the P03 → `X_*` Gevrey-product bridge, which the source defers to a
separate packet. And the `L²` ceiling is the hypothesis `hL2ceil` -- see the module
docstring and `DEC-8` for exactly why slice 5's discharge does not reach it. -/
theorem regularizedVP_gwp_headline
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (hT : 0 < T) (f_in : Xast d M)
    (hL2ceil : ∀ (f : ℝ → Xast d M) (Tmax : ℝ), f 0 = f_in →
        AbstractODE.IsMaximalSolution E.NL T f Tmax →
        ∃ Kceil ≥ 0, ∀ t ∈ Set.Ico (0 : ℝ) Tmax, ‖E.physRep (f t)‖ ≤ Kceil) :
    ∃ f : ℝ → Xast d M,
      f 0 = f_in ∧
      AbstractODE.IsMaximalSolution E.NL T f T ∧
      (∃ C ≥ 0, ∀ t ∈ Set.Ico (0 : ℝ) T,
        ‖f t‖ ≤ (‖f_in‖ + C) * Real.exp (C * (1 + ‖E.physRep f_in‖))) ∧
      (∀ (g : ℝ → Xast d M) (Tmax' : ℝ), g 0 = f_in →
        AbstractODE.IsMaximalSolution E.NL T g Tmax' →
        Set.EqOn g f (Set.Ico (0 : ℝ) T)) := by
  -- Maximal-solution existence.
  obtain ⟨f, Tmax, hf0, hmax⟩ := mr2_maximalSolution E hT f_in
  -- Globality via the a-priori bound, fed the `L²` ceiling for `f`.
  obtain ⟨Kceil, hKceil, hceil⟩ := hL2ceil f Tmax hf0 hmax
  obtain ⟨hTmaxT, C, hC, hbound⟩ :=
    mr4_continuation_global E hT f_in hmax hf0 Kceil hKceil hceil
  rw [hTmaxT] at hmax hbound
  refine ⟨f, hf0, hmax, ⟨C, hC, hbound⟩, ?_⟩
  -- Uniqueness among maximal solutions sharing the datum.
  intro g Tmax' hg0 hgmax
  -- `g` is global too, hence a solution on every `[0,b]` with `b < T`.
  obtain ⟨Kg, hKg, hceilg⟩ := hL2ceil g Tmax' hg0 hgmax
  obtain ⟨hTmaxg, _⟩ := mr4_continuation_global E hT f_in hgmax hg0 Kg hKg hceilg
  rw [hTmaxg] at hgmax
  intro t ht
  -- Pick an interior horizon `t < b < T`; both solve on `[0,b]`.
  set b : ℝ := (t + T) / 2 with hb_def
  have htb : t < b := by rw [hb_def]; linarith [ht.2]
  have hbT : b < T := by rw [hb_def]; linarith [ht.2]
  have hg_b : AbstractODE.IsSolutionOn E.NL g 0 b := hgmax.isSolutionOn hbT
  have hf_b : AbstractODE.IsSolutionOn E.NL f 0 b := hmax.isSolutionOn hbT
  have heq : Set.EqOn g f (Set.Icc 0 (min b b)) :=
    regularizedVP_overlap_uniqueness E b b g f (le_of_lt hbT) (le_of_lt hbT)
      (hg0.trans hf0.symm) hg_b hf_b
  have htmem : t ∈ Set.Icc (0 : ℝ) (min b b) := by
    rw [min_self]; exact ⟨ht.1, le_of_lt htb⟩
  exact heq htmem

end RegularizedVP
