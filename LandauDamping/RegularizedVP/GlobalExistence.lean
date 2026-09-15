import LandauDamping.RegularizedVP.LocalExistence
import LandauDamping.RegularizedVP.EnergyEstimates

/-!
# L11 / L12 -- the continuation criterion and global existence

`lem:P00B-continuation-abstract` specialized to `NL_ε` (L11), and
`prop:P00B-global` / `eq:P00B-global-bound` (L12) -- the P00 payoff:
global-in-forward-time existence with an explicit exponential a-priori `X_*` bound.

## L11 is a single application

`regularizedVP_continuationCriterion` specializes `AnalysisBase`'s
`AbstractODE.banachContinuationOfBounded` at `X = Xast d M`, `F = NL_ε`. Its three
structural hypotheses come straight from the layers below:

* continuity and the per-radius Lipschitz + linear-growth bound are the two conjuncts
  of L5, with only the conjunction order swapped to match the abstract theorem's
  signature;
* the uniform-local-existence property `(∗)` is slice 4's
  `regularizedVP_uniformLocalExistence`, whose witness `δ_R` is a function of the
  radius **alone** -- exactly the quantifier order the abstract predicate demands, and
  the reason slice 4 was careful to keep `localTime` base-point independent.

The maximal-solution datum and the a-priori bound are the abstract theorem's inputs
verbatim.

## L12, and the one seam that stays

`regularizedVP_globalOfAprioriBound` runs a right-Dini Grönwall on `1 + ‖f t‖_{X_*}`
(the affine shift is what produces the `−1` and the `1 + ‖f_in‖_{X_*}` of
`eq:P00B-global-bound`), fed by L10's unrestricted bilinear `X_*` bound with the `L²`
ceiling absorbed into `C = xastNLConst E · (1 + Kceil)`. The resulting bound is
independent of `T' < Tmax`, so it gives a finite a-priori bound on the whole existence
interval, which discharges L11 and forces `Tmax = T`.

**`hL2ceil` is still a hypothesis here, and that is not the same seam slice 5 closed.**
Slice 5 discharged the `L²` ceiling for L10, where the solution is assumed *two-sided*
differentiable (`HasDerivAt`). A maximal solution is only differentiable *within*
`[0, Tmax)`, so `regularizedVP_L2_gronwall_of_solution` does not apply to it: the energy
identity it routes through (`AbstractODE.normSq_hasDerivAt`) takes a `HasDerivAt`.
Closing this one needs a within-derivative version of the energy identity in
`AnalysisBase`, which is a cross-repo edit and out of this stage's scope. Registered as
`DEC-8` rather than left implicit.

No regularity seam is threaded beyond that: the solution data comes entirely from
`hmax`, and the one-sided right derivative is read off it through
`isSolutionOn_hasDerivWithinAt_Ici`.

## Provenance

Ported from `PDE/Kinetic/RegularizedVP/GlobalExistence.lean` at TestProject tag
`phase4-reference` (`d806e17`). Statements and proofs verbatim modulo the `physRep`
substitution (`Q1-C`).
-/

open MeasureTheory
open scoped NNReal Topology

namespace RegularizedVP

variable {d M m N : ℕ} {ε s r T : ℝ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] {vDecayClass : Prop}

/-- **L11 -- the continuation criterion** (`lem:P00B-continuation-abstract` specialized,
`eq:P00B-bounded-before-Tmax`, `eq:P00B-blowup-alternative`).

For the bundle `E` and horizon `0 < T`, any maximal solution `f` of `∂ₜf = NL_ε t f` on
`[0, Tmax)` whose `X_*`-norm stays bounded there reaches the horizon: `Tmax = T`.
Contrapositively, a maximal solution that stops short must blow up in `X_*`.

`AbstractODE.banachContinuationOfBounded` specialized at `X = Xast d M`, `F = E.NL`,
with continuity and the Lipschitz/growth data from L5 and `(∗)` from slice 4. -/
theorem regularizedVP_continuationCriterion
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (hT : 0 < T)
    {f : ℝ → Xast d M} {Tmax : ℝ}
    (hmax : AbstractODE.IsMaximalSolution E.NL T f Tmax)
    (hbd : ∃ R : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) Tmax, ‖f t‖ ≤ R) :
    Tmax = T := by
  -- L5 joint continuity, weakened to the `ContinuousOn` shape the abstract theorem wants.
  have hcont : Continuous (Function.uncurry E.NL) :=
    (regularizedNL_locallyLipschitz E 1 one_pos).2
  have hFcont : ContinuousOn (Function.uncurry E.NL) (Set.Icc 0 T ×ˢ Set.univ) :=
    hcont.continuousOn
  -- L5 per-radius Lipschitz + linear growth, conjunction order swapped to match `hLip`.
  have hLip : ∀ ρ : ℝ, 0 < ρ → ∃ L : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x w : Xast d M,
      ‖x‖ ≤ ρ → ‖w‖ ≤ ρ →
        ‖E.NL t x - E.NL t w‖ ≤ L * ‖x - w‖ ∧ ‖E.NL t x‖ ≤ L * (1 + ‖x‖) := by
    intro ρ hρ
    obtain ⟨L, _hL0, hL⟩ := (regularizedNL_locallyLipschitz E ρ hρ).1
    exact ⟨L, fun t ht x w hx hw => ⟨(hL t ht x w hx hw).2, (hL t ht x w hx hw).1⟩⟩
  -- `(∗)`, with `δ_R` a function of `R` alone.
  have hStar : AbstractODE.UniformLocalExistence E.NL T :=
    regularizedVP_uniformLocalExistence E hT
  exact AbstractODE.banachContinuationOfBounded hT hFcont hLip hStar hmax hbd

set_option maxHeartbeats 1200000 in
-- The Grönwall passage runs on `1 + ‖f ·‖` with `‖·‖` an `Lp`-instance norm on
-- `Xast d M`, and instantiates `le_gronwallBound_of_liminf_deriv_right_le` with five
-- explicit named arguments. Inherited from the source at the same limit.
/-- **L12 -- global existence and the finite-interval `X_*` bound**
(`prop:P00B-global`, `eq:P00B-global-bound`) -- the P00 payoff.

For the bundle `E`, horizon `0 < T`, datum `f_in`, a maximal solution `f` with
`f 0 = f_in`, and an `L²` ceiling `‖physRep (f t)‖ ≤ Kceil` on `[0, Tmax)`:

* the maximal solution reaches the horizon, `Tmax = T` (global in forward time);
* with `C = xastNLConst E · (1 + Kceil) ≥ 0`,
  `‖f t‖_{X_*} ≤ (1 + ‖f_in‖_{X_*})·exp(C·T) − 1` on `[0, Tmax)`.

The finite-interval bound comes first and is proved *independently of* `T' < Tmax`, which
is what makes it usable as the a-priori bound L11 needs; globality is then one
application of `regularizedVP_continuationCriterion`. Since `T` is arbitrary, the
solution is global in forward time. -/
theorem regularizedVP_globalOfAprioriBound
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (hT : 0 < T) (f_in : Xast d M)
    {f : ℝ → Xast d M} {Tmax : ℝ}
    (hmax : AbstractODE.IsMaximalSolution E.NL T f Tmax)
    (hf0 : f 0 = f_in)
    (Kceil : ℝ) (hKceil : 0 ≤ Kceil)
    (hL2ceil : ∀ t ∈ Set.Ico (0 : ℝ) Tmax, ‖E.physRep (f t)‖ ≤ Kceil) :
    Tmax = T ∧ ∃ C ≥ 0, ∀ t ∈ Set.Ico (0 : ℝ) Tmax,
      ‖f t‖ ≤ (1 + ‖f_in‖) * Real.exp (C * T) - 1 := by
  -- The linearized Grönwall constant, with the `L²` ceiling absorbed.
  set C : ℝ := xastNLConst E * (1 + Kceil) with hC
  have hC0 : 0 ≤ C := by
    rw [hC]; exact mul_nonneg (xastNLConst_nonneg E) (by linarith)
  -- The finite-interval bound on `1 + ‖f t‖`, independent of `T' < Tmax`.
  have key : ∀ t ∈ Set.Ico (0 : ℝ) Tmax,
      1 + ‖f t‖ ≤ (1 + ‖f_in‖) * Real.exp (C * t) := by
    intro t ht
    -- A closed sub-interval `[0, b]` with `t < b < Tmax` carrying the solution data.
    set b : ℝ := (t + Tmax) / 2 with hb_def
    have htb : t < b := by rw [hb_def]; linarith [ht.2]
    have hbTmax : b < Tmax := by rw [hb_def]; linarith [ht.2]
    have hsol : AbstractODE.IsSolutionOn E.NL f 0 b := hmax.isSolutionOn hbTmax
    have hfcont : ContinuousOn f (Set.Icc 0 b) :=
      fun τ hτ => (hsol τ hτ).continuousWithinAt
    have hcont : ContinuousOn (fun τ => 1 + ‖f τ‖) (Set.Icc 0 t) :=
      (continuousOn_const.add hfcont.norm).mono
        (Set.Icc_subset_Icc_right (le_of_lt htb))
    -- The right-Dini slope bound on `[0, t)`, from L10's bound plus the ceiling.
    have hf' : ∀ x ∈ Set.Ico (0 : ℝ) t, ∀ c : ℝ,
        C * (1 + ‖f x‖) < c →
        ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * ((1 + ‖f z‖) - (1 + ‖f x‖)) < c := by
      intro x hx c hc
      have hxb : x ∈ Set.Ico (0 : ℝ) b := ⟨hx.1, lt_trans hx.2 htb⟩
      have hxIco : x ∈ Set.Ico (0 : ℝ) Tmax := ⟨hx.1, lt_trans hx.2 ht.2⟩
      have hxIccT : x ∈ Set.Icc (0 : ℝ) T :=
        ⟨hx.1, le_trans (le_of_lt hxIco.2) hmax.le⟩
      have hIci : HasDerivWithinAt f (E.NL x (f x)) (Set.Ici x) x :=
        isSolutionOn_hasDerivWithinAt_Ici E hsol hxb
      have hnle : ‖NLeps E.toRegularizedOperators x (f x)‖ ≤ C * (1 + ‖f x‖) := by
        calc ‖NLeps E.toRegularizedOperators x (f x)‖
            ≤ xastNLConst E * (1 + ‖E.physRep (f x)‖) * (1 + ‖f x‖) :=
              NLeps_Xast_norm_le E (f x) x hxIccT
          _ ≤ xastNLConst E * (1 + Kceil) * (1 + ‖f x‖) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine mul_le_mul_of_nonneg_left ?_ (xastNLConst_nonneg E)
              linarith [hL2ceil x hxIco]
          _ = C * (1 + ‖f x‖) := by rw [hC]
      have hnorm : ‖E.NL x (f x)‖ < c := lt_of_le_of_lt hnle hc
      have hfreq := hIci.liminf_right_slope_norm_le hnorm
      refine hfreq.mono (fun z hz => ?_)
      have heq : (1 + ‖f z‖) - (1 + ‖f x‖) = ‖f z‖ - ‖f x‖ := by ring
      rw [heq]; exact hz
    have hbnd : ∀ x ∈ Set.Ico (0 : ℝ) t,
        C * (1 + ‖f x‖) ≤ C * (1 + ‖f x‖) + 0 := fun x _ => by linarith
    -- One-sided scalar Grönwall on `[0, t]`, read off at the right endpoint.
    have hgron := le_gronwallBound_of_liminf_deriv_right_le
      (f := fun τ : ℝ => 1 + ‖f τ‖) (f' := fun x : ℝ => C * (1 + ‖f x‖))
      (δ := 1 + ‖f 0‖) (K := C) (ε := (0 : ℝ)) (a := (0 : ℝ)) (b := t)
      hcont hf' (le_refl (1 + ‖f 0‖)) hbnd t (Set.right_mem_Icc.mpr ht.1)
    rw [sub_zero, gronwallBound_ε0, hf0] at hgron
    exact hgron
  -- The existence interval is uniformly norm-bounded -- feed L11.
  have hbd : ∃ R : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) Tmax, ‖f t‖ ≤ R := by
    refine ⟨(1 + ‖f_in‖) * Real.exp (C * Tmax), fun t ht => ?_⟩
    have hk := key t ht
    have hmono : Real.exp (C * t) ≤ Real.exp (C * Tmax) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt ht.2) hC0)
    have hstep : (1 + ‖f_in‖) * Real.exp (C * t)
        ≤ (1 + ‖f_in‖) * Real.exp (C * Tmax) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    linarith [hk, hstep]
  -- L11 ⟹ `Tmax = T`.
  have hTmaxeq : Tmax = T := regularizedVP_continuationCriterion E hT hmax hbd
  refine ⟨hTmaxeq, C, hC0, fun t ht => ?_⟩
  have hk := key t ht
  have htT : t ≤ T := le_trans (le_of_lt ht.2) hmax.le
  have hmono : Real.exp (C * t) ≤ Real.exp (C * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hC0)
  have hstep : (1 + ‖f_in‖) * Real.exp (C * t)
      ≤ (1 + ‖f_in‖) * Real.exp (C * T) :=
    mul_le_mul_of_nonneg_left hmono (by positivity)
  linarith [hk, hstep]

end RegularizedVP
