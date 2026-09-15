import LandauDamping.RegularizedVP.EnergyEstimates
import LandauDamping.RegularizedVP.LocalExistence

/-!
# The `L²` ceiling: for a vanishing transport term, and for the quadratic one

The input `regularizedVP_gwp_headline` takes as its hypothesis `hL2ceil`. This module
supplies it twice: once for every bundle whose transport term `L₂` vanishes identically
(`hL2ceil_of_L2_zero`, `P16a`), and once for **any** bundle, given the skew bridge at every
interior time (`hL2ceil_of_skewBridge`, `P16b` items 35–36, which is `DEC-8`).

## Two routes, and why they are different

When `L₂ = 0` **no energy identity is needed at all**: `NL_ε = L₁`, and `physRep_L1_norm_le`
already bounds `‖physRep (L₁(t,g))‖` by `gronwallConst E · ‖physRep g‖`. So the physical state
satisfies a scalar differential inequality directly, and Mathlib's **one-sided** Grönwall
(`norm_le_gronwallBound_of_norm_deriv_right_le`) applies as stated: it asks for
`HasDerivWithinAt _ _ (Set.Ici x) x` on `Ico a b`, which is exactly what a solution on
`Icc 0 b` provides through `isSolutionOn_hasDerivWithinAt_Ici`.

For the **quadratic** equation `L₂ ≠ 0` and `‖physRep (L₂(t, f t))‖` is *not* bounded by
`C‖physRep (f t)‖` — the transport term is controlled only after the skew cancellation of
`lem:P00B-skew-cancellation`, which is a statement about the *inner product* and not about
the norm. So the route must go **through** the energy identity: differentiate `‖physRep f‖²`,
split the real part along `NL_ε = L₁ + L₂`, kill the `L₂` half by `skew_re_zero`, and bound
the `L₁` half by Cauchy–Schwarz. That is the `L9` argument of `EnergyEstimates.lean`.

## What `DEC-8` was, and why it is closed here

`DEC-8` recorded that this second route was unavailable, because a *maximal* solution is only
differentiable **within** `[0,Tmax)` while `AbstractODE.normSq_hasDerivAt` — the energy
identity `L9` consumes — is two-sided. `P16b` item 35 adds
`AnalysisBase.AbstractODE.normSq_hasDerivWithinAt`, the one-sided analogue (the same proof
with `HasDerivWithinAt.inner` and `HasFDerivWithinAt.comp_hasDerivWithinAt`), and
`regularizedVP_L2_gronwall_within` below is `L9` re-run against it. The register entry's own
diagnosis was exact and its priced route is what was taken.

The register entry understated one thing, and that is recorded on this page rather than
silently: `hL2ceil` for the quadratic equation needs the skew bridge *as data*, at every
interior time, and constructing that datum for the concrete bundle is a separate and larger
obligation (`MATH-P16-seps-smooth-lift`). What closes here is the **derivation** of the
ceiling from the bridge; the bridge itself is a hypothesis of `hL2ceil_of_skewBridge`.

## Neither route needs a horizon-exhaustion limit

For `t ∈ Ico 0 Tmax` pick any `b` with `t < b < Tmax`; the solution exists on `Icc 0 b`,
Grönwall applies there, and the resulting bound `exp (gronwallConst E · t) · ‖physRep (f 0)‖`
is already uniform in `t` because `t < Tmax ≤ T`. No `b ↑ Tmax` step appears. This is why
`regularizedVP_L2_gronwall_within` states its bound with the **named** constant
`gronwallConst E` rather than an existentially quantified `C`: a per-`b` existential would
produce a possibly `b`-dependent constant and the ceiling would not assemble.
-/

open MeasureTheory
open scoped Topology

namespace RegularizedVP

variable {d M m N : ℕ} {ε s r T : ℝ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] {vDecayClass : Prop}

/-- The physical state of a solution has a **right** derivative `physRep (NL_ε(t, f t))` at every
interior time, obtained by composing the solution's one-sided derivative with the continuous
linear `physRep`. -/
theorem physRep_hasDerivWithinAt_Ici
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    {f : ℝ → Xast d M} {a b : ℝ} (hf : AbstractODE.IsSolutionOn E.NL f a b)
    {t : ℝ} (ht : t ∈ Set.Ico a b) :
    HasDerivWithinAt (fun τ => E.physRep (f τ)) (E.physRep (E.NL t (f t))) (Set.Ici t) t := by
  have hderiv : HasDerivWithinAt f (E.NL t (f t)) (Set.Ici t) t :=
    isSolutionOn_hasDerivWithinAt_Ici E hf ht
  have hL : HasFDerivAt (fun x : Xast d M => E.physRep x)
      ((E.physRep : Xast d M →L[ℂ] H_phys d).restrictScalars ℝ) (f t) :=
    ((E.physRep : Xast d M →L[ℂ] H_phys d).restrictScalars ℝ).hasFDerivAt
  have h := hL.comp_hasDerivWithinAt t hderiv
  simpa only [ContinuousLinearMap.coe_restrictScalars'] using h

/-- **The `L²` ceiling for a vanishing transport term.**

If `L₂ ≡ 0` then every maximal solution's physical state obeys
`‖physRep (f t)‖ ≤ ‖physRep (f 0)‖ · exp (gronwallConst E · T)` on all of `[0, Tmax)`.

`gronwallConst E = C^P C^F ‖∇_v f⁰‖` is the same constant the two-sided `L²` Grönwall of
`regularizedVP_L2_gronwall` produces; the point of this lemma is that at `L₂ = 0` it is reached
with **one-sided** derivatives only, so it applies to a maximal solution. -/
theorem physRep_ceiling_of_L2_zero
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (hL2 : ∀ (t : ℝ) (g : Xast d M), L2 E.toRegularizedOperators t g = 0)
    (f : ℝ → Xast d M) (Tmax : ℝ)
    (hmax : AbstractODE.IsMaximalSolution E.NL T f Tmax) :
    ∀ t ∈ Set.Ico (0 : ℝ) Tmax,
      ‖E.physRep (f t)‖ ≤ ‖E.physRep (f 0)‖ * Real.exp (gronwallConst E * T) := by
  obtain ⟨_hTmax0, hTmaxT, hsol, _⟩ := hmax
  intro t ht
  -- An interior horizon `t < b < Tmax`, on which the solution genuinely exists.
  set b : ℝ := (t + Tmax) / 2 with hbdef
  have htb : t < b := by rw [hbdef]; linarith [ht.2]
  have hbTmax : b < Tmax := by rw [hbdef]; linarith [ht.2]
  have hsolb : AbstractODE.IsSolutionOn E.NL f 0 b := hsol b hbTmax
  -- The physical state, its continuity and its right derivative on `[0,b]`.
  have hcont : ContinuousOn (fun τ => E.physRep (f τ)) (Set.Icc 0 b) := fun τ hτ =>
    (E.physRep.continuous.continuousAt).comp_continuousWithinAt (hsolb τ hτ).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) b,
      HasDerivWithinAt (fun τ => E.physRep (f τ)) (E.physRep (E.NL x (f x))) (Set.Ici x) x :=
    fun x hx => physRep_hasDerivWithinAt_Ici E hsolb hx
  -- The differential inequality: `NL_ε = L₁` here, and `physRep_L1_norm_le` bounds it.
  have hbound : ∀ x ∈ Set.Ico (0 : ℝ) b,
      ‖E.physRep (E.NL x (f x))‖ ≤ gronwallConst E * ‖E.physRep (f x)‖ + 0 := by
    intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) T :=
      ⟨hx.1, le_trans (le_of_lt (lt_of_lt_of_le hx.2 hbTmax.le)) hTmaxT⟩
    have hNL : E.NL x (f x) = L1 E.toRegularizedOperators x (f x) := by
      rw [ImportedRegularizedEstimates.NL_eq_L1_add_L2, hL2, add_zero]
    rw [hNL, add_zero]
    exact physRep_L1_norm_le E (f x) x hxIcc
  -- Mathlib's one-sided Grönwall, at `ε = 0`.
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv
    (le_refl ‖E.physRep (f 0)‖) hbound t ⟨ht.1, htb.le⟩
  rw [sub_zero, gronwallBound_ε0] at hG
  refine hG.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (le_trans (le_of_lt (lt_of_lt_of_le htb hbTmax.le)) hTmaxT) (gronwallConst_nonneg E)

/-! ## `P16b` items 35-36 -- the ceiling for the quadratic equation (`DEC-8`)

The same `b`-interior trick, but through the energy identity rather than around it. -/

/-- The physical state of a solution has a **right** derivative at every interior time, split
along `NL_ε = L₁ + L₂`.

This is the shape `L9`'s energy step consumes: `physRep_hasDerivWithinAt_Ici` gives the
derivative as `physRep (NL_ε …)`, and `map_add` distributes the linear recovery over the
`D7` split so that the `L₂` summand can be isolated and killed by `skew_re_zero`. -/
theorem physRep_hasDerivWithinAt_Ici_split
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    {f : ℝ → Xast d M} {a b : ℝ} (hf : AbstractODE.IsSolutionOn E.NL f a b)
    {t : ℝ} (ht : t ∈ Set.Ico a b) :
    HasDerivWithinAt (fun τ => E.physRep (f τ))
      (E.physRep (L1 E.toRegularizedOperators t (f t))
        + E.physRep (L2 E.toRegularizedOperators t (f t))) (Set.Ici t) t := by
  have h := physRep_hasDerivWithinAt_Ici E hf ht
  rwa [ImportedRegularizedEstimates.NL_eq_L1_add_L2, map_add] at h

set_option maxHeartbeats 1200000 in
-- The same raise, for the same reason, as `regularizedVP_L2_gronwall` in `EnergyEstimates.lean`:
-- the proof carries `Lp`-instance norms on `Xast d M` and `H_phys d` simultaneously through a
-- `set`-heavy Grönwall passage and unfolds `gronwallBound` on top of that. Every other
-- declaration in this module is fine at the default 200000.
/-- **`L9` one-sided** (`prop:P00B-L2-bound`, `eq:P00B-L2-differential`,
`eq:P00B-L2-gronwall`) -- **`DEC-8`'s missing half**.

For a solution on `[0,b] ⊆ [0,T]` which is only differentiable *within* the interval, and
with the skew bridge at every `t ∈ [0,b)`, the physical `L²` norm obeys
`‖physRep (f t)‖ ≤ exp(C·t)·‖physRep (f 0)‖` on `[0,b]`, with `C = gronwallConst E`.

This is `regularizedVP_L2_gronwall`'s proof with `HasDerivAt` replaced throughout by
`HasDerivWithinAt … (Set.Ici t)`: the energy identity is
`AbstractODE.normSq_hasDerivWithinAt` (`P16b` item 35), the continuity of the squared energy
comes from the solution's own within-differentiability on `Icc 0 b`, and the right-Dini
Grönwall `le_gronwallBound_of_liminf_deriv_right_le` already only ever wanted right slopes --
`HasDerivWithinAt.liminf_right_slope_le` feeds it directly.

Two deviations from `regularizedVP_L2_gronwall`, both forced and both strengthenings:

* the constant is the **named** `gronwallConst E` rather than an existential `∃ C ≥ 0`, which
  is what lets the per-`b` applications below assemble into one `Tmax`-uniform ceiling;
* the interval is `[0,b]` with `b ≤ T` rather than `T' ∈ Icc 0 T`, and the solution is
  hypothesized as `IsSolutionOn` rather than as a bare family of one-sided derivatives.
  The latter is **not** cosmetic: right-differentiability at every point of an interval does
  *not* imply continuity there (an indicator of a half-line is right-differentiable
  everywhere), so `ContinuousOn` -- which the Grönwall lemma requires -- has to come from
  somewhere, and `IsSolutionOn`'s two-sided-within derivative is where it comes from. -/
theorem regularizedVP_L2_gronwall_within {P : ℝ}
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (f : ℝ → Xast d M) {b : ℝ} (hb : b ≤ T)
    (hsol : AbstractODE.IsSolutionOn E.NL f 0 b)
    (hbridge : ∀ t ∈ Set.Ico (0 : ℝ) b, L2SkewBridgeData P E f t) :
    ∀ t ∈ Set.Icc (0 : ℝ) b,
      ‖E.physRep (f t)‖ ≤ Real.exp (gronwallConst E * t) * ‖E.physRep (f 0)‖ := by
  classical
  set C := gronwallConst E with hCdef
  have hC0 : 0 ≤ C := gronwallConst_nonneg E
  set g : ℝ → H_phys d := fun τ => E.physRep (f τ) with hg
  set h : ℝ → ℝ := fun τ => ‖g τ‖ ^ 2 with hh
  set hder : ℝ → ℝ := fun t => 2 * RCLike.re (inner ℂ (g t)
    (E.physRep (L1 E.toRegularizedOperators t (f t))
      + E.physRep (L2 E.toRegularizedOperators t (f t)))) with hderdef
  -- The one-sided energy identity on `[0,b)`.
  have hHasDeriv : ∀ t ∈ Set.Ico (0 : ℝ) b,
      HasDerivWithinAt h (hder t) (Set.Ici t) t := by
    intro t ht
    exact AbstractODE.normSq_hasDerivWithinAt (𝕜 := ℂ)
      (physRep_hasDerivWithinAt_Ici_split E hsol ht)
  -- Continuity of the squared energy on `[0,b]`, from the solution's own regularity.
  have hcontg : ContinuousOn g (Set.Icc (0 : ℝ) b) := fun τ hτ =>
    (E.physRep.continuous.continuousAt).comp_continuousWithinAt (hsol τ hτ).continuousWithinAt
  have hcont : ContinuousOn h (Set.Icc (0 : ℝ) b) := by
    rw [hh]; exact hcontg.norm.pow 2
  -- The differential inequality `hder t ≤ (2C)·h t` on `[0,b)`.
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) b, hder t ≤ (2 * C) * h t + 0 := by
    intro t ht
    have htIccT : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1, le_trans ht.2.le hb⟩
    set p1 := E.physRep (L1 E.toRegularizedOperators t (f t)) with hp1
    set p2 := E.physRep (L2 E.toRegularizedOperators t (f t)) with hp2
    have hsplit : RCLike.re (inner ℂ (g t) (p1 + p2))
        = RCLike.re (inner ℂ (g t) p1) + RCLike.re (inner ℂ (g t) p2) := by
      rw [inner_add_right, map_add]
    -- The `L₂` real part vanishes (L8, through the bridge).
    have hz : RCLike.re (inner ℂ (g t) p2) = 0 := skew_re_zero E f t (hbridge t ht)
    have hcs : RCLike.re (inner ℂ (g t) p1) ≤ ‖g t‖ * ‖p1‖ :=
      re_inner_le_norm (𝕜 := ℂ) (g t) p1
    have hL1 : ‖p1‖ ≤ C * ‖g t‖ := physRep_L1_norm_le E (f t) t htIccT
    have hquad : RCLike.re (inner ℂ (g t) p1) ≤ C * h t := by
      have hstep : ‖g t‖ * ‖p1‖ ≤ ‖g t‖ * (C * ‖g t‖) :=
        mul_le_mul_of_nonneg_left hL1 (norm_nonneg _)
      have hcollapse : ‖g t‖ * (C * ‖g t‖) = C * h t := by rw [hh]; ring
      linarith [le_trans hcs (hcollapse ▸ hstep)]
    have hre_le : RCLike.re (inner ℂ (g t) (p1 + p2)) ≤ C * h t := by
      rw [hsplit, hz, add_zero]; exact hquad
    have hstep2 : hder t ≤ 2 * (C * h t) := by
      rw [hderdef]
      exact mul_le_mul_of_nonneg_left hre_le (by norm_num)
    have h2 : 2 * (C * h t) = (2 * C) * h t := by ring
    rw [add_zero]; rw [h2] at hstep2; exact hstep2
  -- Scalar right-Dini Grönwall on the squared energy.
  have hgron : ∀ t ∈ Set.Icc (0 : ℝ) b,
      h t ≤ gronwallBound (h 0) (2 * C) 0 (t - 0) := by
    refine le_gronwallBound_of_liminf_deriv_right_le hcont ?_ (le_refl _) hbound
    intro x hx _q hq
    exact (hHasDeriv x hx).liminf_right_slope_le hq
  -- `√·` the squared-energy bound back to the norm.
  intro t ht
  have hgt : h t ≤ h 0 * Real.exp ((2 * C) * t) := by
    have := hgron t ht
    rwa [sub_zero, gronwallBound_ε0] at this
  have hsq : ‖g t‖ ^ 2 ≤ (‖g 0‖ * Real.exp (C * t)) ^ 2 := by
    have hexp : Real.exp ((2 * C) * t) = (Real.exp (C * t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    calc ‖g t‖ ^ 2 = h t := rfl
      _ ≤ h 0 * Real.exp ((2 * C) * t) := hgt
      _ = ‖g 0‖ ^ 2 * (Real.exp (C * t)) ^ 2 := by rw [hh, hexp]
      _ = (‖g 0‖ * Real.exp (C * t)) ^ 2 := by ring
  have hgtnorm : ‖g t‖ ≤ ‖g 0‖ * Real.exp (C * t) := by
    have hbnn : 0 ≤ ‖g 0‖ * Real.exp (C * t) := by positivity
    have e1 : ‖g t‖ = Real.sqrt (‖g t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    have e2 : ‖g 0‖ * Real.exp (C * t) = Real.sqrt ((‖g 0‖ * Real.exp (C * t)) ^ 2) :=
      (Real.sqrt_sq hbnn).symm
    rw [e1, e2]; exact Real.sqrt_le_sqrt hsq
  calc ‖g t‖ ≤ ‖g 0‖ * Real.exp (C * t) := hgtnorm
    _ = Real.exp (C * t) * ‖g 0‖ := by ring

/-- **The `L²` ceiling for the quadratic equation.**

Every maximal solution carrying the skew bridge at each interior time obeys
`‖physRep (f t)‖ ≤ exp(gronwallConst E · T) · ‖physRep (f 0)‖` on all of `[0,Tmax)`.

The `b`-interior trick of `physRep_ceiling_of_L2_zero`, applied to
`regularizedVP_L2_gronwall_within`: for `t ∈ [0,Tmax)` pick `t < b < Tmax`, where the maximal
solution genuinely is a solution on `[0,b]`, and enlarge `exp(C·t)` to `exp(C·T)` using
`t < Tmax ≤ T`. No horizon-exhaustion limit. -/
theorem physRep_ceiling_of_skewBridge {P : ℝ}
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (f : ℝ → Xast d M) (Tmax : ℝ)
    (hmax : AbstractODE.IsMaximalSolution E.NL T f Tmax)
    (hbridge : ∀ t ∈ Set.Ico (0 : ℝ) Tmax, L2SkewBridgeData P E f t) :
    ∀ t ∈ Set.Ico (0 : ℝ) Tmax,
      ‖E.physRep (f t)‖ ≤ Real.exp (gronwallConst E * T) * ‖E.physRep (f 0)‖ := by
  obtain ⟨_hTmax0, hTmaxT, hsol, _⟩ := hmax
  intro t ht
  set b : ℝ := (t + Tmax) / 2 with hbdef
  have htb : t < b := by rw [hbdef]; linarith [ht.2]
  have hbTmax : b < Tmax := by rw [hbdef]; linarith [ht.2]
  have hbT : b ≤ T := le_trans hbTmax.le hTmaxT
  have hbr : ∀ x ∈ Set.Ico (0 : ℝ) b, L2SkewBridgeData P E f x :=
    fun x hx => hbridge x ⟨hx.1, lt_trans hx.2 hbTmax⟩
  have hmain := regularizedVP_L2_gronwall_within E f hbT (hsol b hbTmax) hbr t ⟨ht.1, htb.le⟩
  refine hmain.trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (le_trans htb.le hbT) (gronwallConst_nonneg E)

/-- **`DEC-8`, discharged.** The `hL2ceil` hypothesis of `regularizedVP_gwp_headline` for a
bundle with a *genuine* transport term, given the skew bridge at every interior time of every
maximal solution started at the datum.

This is the shape the headline consumes, so a quadratic instantiation now needs exactly one
thing that `P16a` did not: the bridge datum. Everything downstream of it -- the energy
identity, the one-sided Grönwall, the horizon bookkeeping -- is proved. -/
theorem hL2ceil_of_skewBridge {P : ℝ}
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (f_in : Xast d M)
    (hbridge : ∀ (f : ℝ → Xast d M) (Tmax : ℝ), f 0 = f_in →
      AbstractODE.IsMaximalSolution E.NL T f Tmax →
      ∀ t ∈ Set.Ico (0 : ℝ) Tmax, L2SkewBridgeData P E f t) :
    ∀ (f : ℝ → Xast d M) (Tmax : ℝ), f 0 = f_in →
      AbstractODE.IsMaximalSolution E.NL T f Tmax →
      ∃ Kceil ≥ 0, ∀ t ∈ Set.Ico (0 : ℝ) Tmax, ‖E.physRep (f t)‖ ≤ Kceil := by
  intro f Tmax hf0 hmax
  refine ⟨Real.exp (gronwallConst E * T) * ‖E.physRep (f 0)‖, by positivity, ?_⟩
  exact physRep_ceiling_of_skewBridge E f Tmax hmax (hbridge f Tmax hf0 hmax)

/-- The `hL2ceil` hypothesis of `regularizedVP_gwp_headline`, discharged for every bundle whose
transport term vanishes. This is the shape the headline consumes. -/
theorem hL2ceil_of_L2_zero
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (hL2 : ∀ (t : ℝ) (g : Xast d M), L2 E.toRegularizedOperators t g = 0)
    (f_in : Xast d M) :
    ∀ (f : ℝ → Xast d M) (Tmax : ℝ), f 0 = f_in →
      AbstractODE.IsMaximalSolution E.NL T f Tmax →
      ∃ Kceil ≥ 0, ∀ t ∈ Set.Ico (0 : ℝ) Tmax, ‖E.physRep (f t)‖ ≤ Kceil := by
  intro f Tmax hf0 hmax
  refine ⟨‖E.physRep (f 0)‖ * Real.exp (gronwallConst E * T), ?_, ?_⟩
  · positivity
  · exact physRep_ceiling_of_L2_zero E hL2 f Tmax hmax

end RegularizedVP
