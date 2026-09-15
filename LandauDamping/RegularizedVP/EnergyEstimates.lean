import AnalysisBase.FunctionalAnalysis.AbstractODE.HilbertEnergyIdentity
import LandauDamping.RegularizedVP.LocalLipschitz
import LandauDamping.RegularizedVP.SkewCancellation

/-!
# L9 / L10 -- the `L²` Grönwall bound and the `X_*` differential inequality

`prop:P00B-L2-bound` (L9) and `prop:P00B-Xast-differential` (L10). Also the point at
which **both** regularity hypotheses that Stage-7 sign-off decision `Q1-C` traded for are
discharged.

## What Q1-C bought, delivered here

The sign-off replaced the source's concrete `physicalOf` by a bundled continuous linear
map `physRep`, at the cost of making `lem:P00B-base-domination` `partial`. The two
returns on that trade are both in this module:

* **`physRep_hasDerivAt` discharges `hGderiv`.** The migration source threads the
  regularity bookkeeping -- that `t ↦ physicalOf (f t)` is differentiable into `L²` with
  derivative the physical image of the two field pieces -- as an explicit typed
  hypothesis, flagged in its own docstring as a seam it does not derive. Because
  `physRep` is a `→L[ℂ]`, it is now a two-line consequence:
  `HasFDerivAt.restrictScalars ℝ` reads it as an `ℝ`-Fréchet derivative,
  `comp_hasDerivAt` composes with the curve, and `map_add` splits `NL_ε = L₁ + L₂`.
  Nothing about the field is used -- only that the recovery is linear and bounded, which
  is precisely the content the source's bare function silently assumed.
* **`regularizedVP_Xast_diffineq_linear_of_solution` discharges `hL2ceil`.** The `L²`
  ceiling needed to linearize the `X_*` differential inequality is not an extra
  assumption at all: it is the conclusion of L9 in this same module, with
  `Kceil = exp(gronwallConst E · T') · ‖physRep (f 0)‖`.

The gated versions (`regularizedVP_L2_gronwall`, `regularizedVP_Xast_diffineq_linear`)
are kept, since they are the faithful transcriptions of the source's statements; the
discharged versions sit next to them, and it is the discharged ones that later slices
should consume.

## What is genuinely proved in L9, and what stays a gate

* the energy identity `½ d/dt ‖g t‖² = re ⟪g t, ∂ₜ g t⟫` via
  `AbstractODE.normSq_hasDerivAt`, applied to `g t := physRep (f t)`;
* the nonlinear transport term contributes `0` -- this genuinely invokes L8
  (`l2_skew_cancellation`) through the carrier-aligned bridge `L2SkewBridgeData`, whose
  two intertwining equations are what make the physical skew form equal to
  `S_ε(𝓕·𝒟ₜ S_ε(physRep f))`;
* the remaining `L₁` term is bounded by Cauchy–Schwarz plus A1, A4 and base domination;
* the **right-Dini Grönwall** passage on the *squared* energy via
  `le_gronwallBound_of_liminf_deriv_right_le`, then `√·` back to the norm. Working with
  the squared norm is what dissolves the "Dini at zeros" subtlety: the right derivative
  of `‖·‖²` is bounded by `2C‖·‖²`, and the derivative of `‖·‖` is never formed.

`L2SkewBridgeData` remains a gate: its `hf_rep`/`hL2_eq` intertwining equations, and the
four L8 gates it carries, are what a full discharge of the skew cancellation would have
to supply.

## L10 needs no skew cancellation

The `X_*` bound `NLeps_Xast_norm_le` is the L5 estimate algebra *without* the ball-`R`
downgrade, and crucially A1 keeps the **physical** norm on the right, so the `L₂` term is
`‖f‖_{L²}·‖f‖_{X_*}`-bilinear rather than `‖f‖²_{X_*}`-quadratic -- exactly the
Grönwall-closable form. The "Dini divide" is `HasDerivWithinAt.liminf_right_slope_norm_le`
directly, so neither an `X_*` energy identity nor an inner-product seam is needed.

## Provenance

Ported from `PDE/Kinetic/RegularizedVP/EnergyEstimates.lean` at TestProject tag
`phase4-reference` (`d806e17`). Statements and proofs verbatim modulo the `physRep`
substitution; the three declarations that discharge `hGderiv` and `hL2ceil` are **new**,
not in the source.
-/

open MeasureTheory Geometry
open scoped ComplexConjugate Topology

noncomputable section

namespace RegularizedVP

variable {d M m N : ℕ} {ε s r T : ℝ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {vDecayClass : Prop}

/-! ## The `hGderiv` discharge -/

/-- **The regularity bookkeeping the source assumes** (`Q1-C`, first half).

If `f` solves the regularized ODE at `t`, then the physical state `τ ↦ physRep (f τ)` is
differentiable at `t` with derivative the sum of the physical images of the two field
pieces -- which is exactly the `hGderiv` hypothesis of `regularizedVP_L2_gronwall`.

Three steps, and no analysis: `physRep` is a `ℂ`-continuous-linear map, so
`HasFDerivAt.restrictScalars ℝ` makes it an `ℝ`-Fréchet derivative of itself (this is
where `instIsScalarTowerXast` / `instIsScalarTowerHphys` are needed);
`HasFDerivAt.comp_hasDerivAt` composes it with the real-time curve; and `map_add` splits
the velocity along `NL_ε = L₁ + L₂`.

The migration source cannot state this, let alone prove it: its `physicalOf` is an
unbundled function, so "the physical state is differentiable because the recovery is
linear and bounded" is not expressible about it. That is the whole content of the `Q1-C`
trade, and this is where it is collected. -/
theorem physRep_hasDerivAt
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (f : ℝ → Xast d M) {t : ℝ}
    (hderiv : HasDerivAt f (NLeps E.toRegularizedOperators t (f t)) t) :
    HasDerivAt (fun τ => E.physRep (f τ))
      (E.physRep (L1 E.toRegularizedOperators t (f t))
        + E.physRep (L2 E.toRegularizedOperators t (f t))) t := by
  have hL : HasFDerivAt (fun x : Xast d M => E.physRep x)
      ((E.physRep : Xast d M →L[ℂ] H_phys d).restrictScalars ℝ) (f t) :=
    ((E.physRep : Xast d M →L[ℂ] H_phys d).restrictScalars ℝ).hasFDerivAt
  have h := hL.comp_hasDerivAt t hderiv
  simp only [ContinuousLinearMap.coe_restrictScalars'] at h
  rwa [NLeps_eq_L1_add_L2, map_add] at h

/-! ## The L8 → L9 bridge -/

/-- **L8 → L9 bridge data.**

The carrier-aligned intertwining seam. For a fixed time `t` it supplies the smooth
`z`-periodic lift `u` of the physical state `physRep (f t)`, the smooth divergence-free
real field `𝓕 = F`, the descent map, all the L8 admissibility data, and the two
intertwining equations:

* `hf_rep` : `descend u = S_ε (physRep (f t))` -- the lift descends to the smoothed
  physical state;
* `hL2_eq` : `physRep (L₂ t (f t)) = S_ε (descend (𝓕·𝒟ₜ u))` -- the physical image of the
  `X_*`-valued transport term is the descended-lift skew form L8 concludes about.

With this data `l2_skew_cancellation` (using the bundle's `S_ε` self-adjointness) yields
`re ⟪physRep f, physRep L₂⟫ = 0`. The box ↔ torus / lift ↔ `Lp(ZV)` identification is
carried by `htransport`, never fabricated.

**The period `P` is a parameter (`P16b` item 34), and the three period-carrying gates are
stated at that same `P`.** The structure was written at `P = 1`, the unit-cell convention
this layer was ported at, while the underlying `SkewCancellation` layer has been
`P`-parameterized since the `MATH-P08-drift-period-cover` work. That mismatch made the
structure *unsatisfiable at any concrete lift arising in this development*: decision `D4`
pins the character normalization `fourierMode k x = (2π)^{-d/2} e^{ik·x}`, so every lift
that factors through `Internal.TorusBox.boxToTorus` is `2π`-periodic
(`Nonlinear.Witness.zPeriodicLift_dtLift`) and the transport gate the descent supplies is
`Nonlinear.Witness.liftL2Transport_of_isBoxLift`, which lands at `P = 2π`. A continuous lift
periodic in both `1` and `2π` is constant in `z`, so at the hardcoded `P = 1` the only
inhabitants of this structure were `z`-constant. Carrying `P` is what keeps one bundle in one
normalization; nothing else about the structure changes, and no proof below inspects `P`. -/
structure L2SkewBridgeData (P : ℝ)
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (f : ℝ → Xast d M) (t : ℝ) where
  /-- The smooth `z`-periodic lift of the physical state. -/
  u : X d → X d → ℂ
  /-- The smooth real field `𝓕`. -/
  F : X d → X d → (Fin d → ℝ)
  /-- The descent map `(X d → X d → ℂ) → H_phys d`. -/
  descend : (X d → X d → ℂ) → H_phys d
  hu_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u)
  hu_per : ZPeriodicLift P u
  hF_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : X d × X d => F p.1 p.2)
  hdivfree : ∀ z v : X d,
    CoordSobolev.shiftedDivergence t (fun z' v' j => ((F z' v' j : ℝ) : ℂ)) z v = 0
  hdecay : VDecayFlux t F u
  hIBP : ShiftedDivIBP P t F u
  htransport : LiftL2Transport P descend u (skewIntegrand t F u)
  /-- The lift descends to the smoothed physical state (`hu_rep` of L8). -/
  hf_rep : descend u = E.SepsPhys (E.physRep (f t))
  /-- The physical image of the `X_*`-valued transport term `L₂` equals the descended-lift
  skew form. -/
  hL2_eq : E.physRep (L2 E.toRegularizedOperators t (f t))
    = E.SepsPhys (descend (skewIntegrand t F u))

/-- The physical real part of the `X_*`-valued transport term `L₂` vanishes, by applying
L8 through the bridge data. -/
theorem skew_re_zero {P : ℝ} (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (f : ℝ → Xast d M) (t : ℝ) (b : L2SkewBridgeData P E f t) :
    (inner ℂ (E.physRep (f t)) (E.physRep (L2 E.toRegularizedOperators t (f t)))).re = 0 := by
  rw [b.hL2_eq]
  exact l2_skew_cancellation P b.hu_smooth b.hu_per b.hf_rep b.hF_smooth
    E.Seps_selfAdjoint b.hdivfree b.hdecay b.hIBP b.htransport

/-! ## L9 -- the `L²` Grönwall bound -/

/-- The Grönwall constant `C_{ε,T,f⁰} = C^P · C^F · ‖∇_v f⁰‖_{X_*^{+m}}` -- the
Cauchy–Schwarz constant for the `L₁` term. Nonnegative, and not uniform in `ε`. -/
def gronwallConst (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) : ℝ :=
  E.CP * E.CF * ‖E.gradVf0‖

theorem gronwallConst_nonneg
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) :
    0 ≤ gronwallConst E :=
  mul_nonneg (mul_nonneg E.CP_nonneg E.CF_nonneg) (norm_nonneg _)

/-- Plain-real arithmetic backbone, kept off the heavy `physRep`/`Xast` atoms so the
chaining tactics stay cheap: `npl ≤ nl ≤ cp·nf·ng` and `nf ≤ cf·np` with `cp, ng ≥ 0`
give `npl ≤ cp·cf·ng·np`. -/
private theorem L1_arith {cp cf nf ng np nl npl : ℝ}
    (hdom : npl ≤ nl) (htame : nl ≤ cp * nf * ng) (hfield : nf ≤ cf * np)
    (hcp : 0 ≤ cp) (hng : 0 ≤ ng) :
    npl ≤ cp * cf * ng * np :=
  calc npl ≤ nl := hdom
    _ ≤ cp * nf * ng := htame
    _ = (cp * ng) * nf := by ring
    _ ≤ (cp * ng) * (cf * np) := mul_le_mul_of_nonneg_left hfield (mul_nonneg hcp hng)
    _ = cp * cf * ng * np := by ring

/-- The physical image of `L₁(t,f) = -𝓕_ε[f]·∇_v f⁰` is bounded by the Grönwall constant
times the physical norm, for `t ∈ [0,T]` (so that A1 applies). -/
theorem physRep_L1_norm_le
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (g : Xast d M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖E.physRep (L1 E.toRegularizedOperators t g)‖
      ≤ gronwallConst E * ‖E.physRep g‖ := by
  -- physical ≤ carrier norm (base-norm domination).
  have hdom : ‖E.physRep (L1 E.toRegularizedOperators t g)‖
      ≤ ‖L1 E.toRegularizedOperators t g‖ :=
    E.norm_physRep_le _
  -- `‖L₁‖ = ‖prodLow (Feps g t) gradVf0‖ ≤ C^P ‖Feps g t‖ ‖gradVf0‖`.
  have hL1eq : L1 E.toRegularizedOperators t g = -(E.prodLow (E.Feps g t) E.gradVf0) := rfl
  have htame : ‖L1 E.toRegularizedOperators t g‖
      ≤ E.CP * ‖E.Feps g t‖ * ‖E.gradVf0‖ := by
    rw [hL1eq, norm_neg]
    exact E.tame_product (E.Feps g t) E.gradVf0
  -- A1: `‖Feps g t‖ ≤ C^F ‖physRep g‖`.
  have hfield : ‖E.Feps g t‖ ≤ E.CF * ‖E.physRep g‖ := E.field_bound g t ht
  rw [gronwallConst]
  exact L1_arith hdom htame hfield E.CP_nonneg (norm_nonneg _)

set_option maxHeartbeats 1200000 in
-- The one declaration in the module that needs a raise (the source raised it for the whole
-- file; this repo's linter requires per-declaration scoping, and the default 200000 is in
-- fact enough for every other declaration here). The proof carries `Lp`-instance norms on
-- `Xast d M` and `H_phys d` simultaneously through a `set`-heavy Grönwall passage, and
-- unfolds `gronwallBound` on top of that.
/-- **L9 -- the `L²` Grönwall bound** (`prop:P00B-L2-bound`,
`eq:P00B-L2-differential`, `eq:P00B-L2-gronwall`).

For a `C¹`-into-`X_*` solution `f` on `[0,T'] ⊆ [0,T]`, with the regularity bridge
`hGderiv` and the skew bridge `hbridge`, the physical `L²` norm obeys
`‖f t‖_{L²} ≤ exp(C·T')·‖f 0‖_{L²}` on `[0,T']`, with
`C = gronwallConst E = C^P C^F ‖∇_v f⁰‖` (not uniform in `ε`).

`hGderiv` is stated as the source states it, so this is the faithful transcription. It is
*not* an assumption of the development: `physRep_hasDerivAt` proves it, and
`regularizedVP_L2_gronwall_of_solution` is the version with it discharged. -/
theorem regularizedVP_L2_gronwall {P : ℝ}
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (f : ℝ → Xast d M) (T' : ℝ) (hT' : T' ∈ Set.Icc (0 : ℝ) T)
    (hGderiv : ∀ t ∈ Set.Icc (0 : ℝ) T',
      HasDerivAt (fun τ => E.physRep (f τ))
        (E.physRep (L1 E.toRegularizedOperators t (f t))
          + E.physRep (L2 E.toRegularizedOperators t (f t))) t)
    (hbridge : ∀ t ∈ Set.Icc (0 : ℝ) T', L2SkewBridgeData P E f t) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) T',
      ‖E.physRep (f t)‖ ≤ Real.exp (C * T') * ‖E.physRep (f 0)‖ := by
  classical
  set C := gronwallConst E with hCdef
  have hC0 : 0 ≤ C := gronwallConst_nonneg E
  -- The physical state and the squared energy.
  set g : ℝ → H_phys d := fun τ => E.physRep (f τ) with hg
  set h : ℝ → ℝ := fun τ => ‖g τ‖ ^ 2 with hh
  obtain ⟨hT'0, hT'T⟩ := hT'
  have hsub : ∀ t ∈ Set.Icc (0 : ℝ) T', t ∈ Set.Icc (0 : ℝ) T := by
    intro t ht; exact ⟨ht.1, le_trans ht.2 hT'T⟩
  -- The energy identity gives the derivative of `h`.
  set hder : ℝ → ℝ := fun t => 2 * RCLike.re (inner ℂ (g t)
    (E.physRep (L1 E.toRegularizedOperators t (f t))
      + E.physRep (L2 E.toRegularizedOperators t (f t)))) with hderdef
  have hHasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) T', HasDerivAt h (hder t) t := by
    intro t ht
    exact AbstractODE.normSq_hasDerivAt (𝕜 := ℂ) (hGderiv t ht)
  have hcont : ContinuousOn h (Set.Icc (0 : ℝ) T') :=
    fun t ht => ((hHasDeriv t ht).continuousAt).continuousWithinAt
  -- The differential inequality `hder t ≤ (2C) · h t` on `[0,T')`.
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) T', hder t ≤ (2 * C) * h t + 0 := by
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) T' := Set.Ico_subset_Icc_self ht
    have htIccT : t ∈ Set.Icc (0 : ℝ) T := hsub t htIcc
    set p1 := E.physRep (L1 E.toRegularizedOperators t (f t)) with hp1
    set p2 := E.physRep (L2 E.toRegularizedOperators t (f t)) with hp2
    -- Split the real part across `L₁ + L₂`.
    have hsplit : RCLike.re (inner ℂ (g t) (p1 + p2))
        = RCLike.re (inner ℂ (g t) p1) + RCLike.re (inner ℂ (g t) p2) := by
      rw [inner_add_right, map_add]
    -- The `L₂` real part vanishes (L8, through the bridge).
    have hz : RCLike.re (inner ℂ (g t) p2) = 0 := skew_re_zero E f t (hbridge t htIcc)
    -- Cauchy–Schwarz on the `L₁` real part.
    have hcs : RCLike.re (inner ℂ (g t) p1) ≤ ‖g t‖ * ‖p1‖ :=
      re_inner_le_norm (𝕜 := ℂ) (g t) p1
    have hL1 : ‖p1‖ ≤ C * ‖g t‖ := physRep_L1_norm_le E (f t) t htIccT
    have hquad : RCLike.re (inner ℂ (g t) p1) ≤ C * h t := by
      have hstep : ‖g t‖ * ‖p1‖ ≤ ‖g t‖ * (C * ‖g t‖) :=
        mul_le_mul_of_nonneg_left hL1 (norm_nonneg _)
      have : ‖g t‖ * (C * ‖g t‖) = C * h t := by rw [hh]; ring
      linarith [le_trans hcs (this ▸ hstep)]
    have hre_le : RCLike.re (inner ℂ (g t) (p1 + p2)) ≤ C * h t := by
      rw [hsplit, hz, add_zero]; exact hquad
    have : hder t ≤ 2 * (C * h t) := by
      rw [hderdef]
      exact mul_le_mul_of_nonneg_left hre_le (by norm_num)
    have h2 : 2 * (C * h t) = (2 * C) * h t := by ring
    rw [add_zero]; rw [h2] at this; exact this
  -- Scalar one-sided Grönwall on the squared energy.
  have hgron : ∀ t ∈ Set.Icc (0 : ℝ) T',
      h t ≤ gronwallBound (h 0) (2 * C) 0 (t - 0) := by
    refine le_gronwallBound_of_liminf_deriv_right_le hcont ?_ (le_refl _) hbound
    intro x hx _r hr
    exact ((hHasDeriv x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt).liminf_right_slope_le hr
  -- `√·` the squared-energy bound back to the norm.
  refine ⟨C, hC0, fun t ht => ?_⟩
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
    have hb : 0 ≤ ‖g 0‖ * Real.exp (C * t) := by positivity
    have h1 : ‖g t‖ = Real.sqrt (‖g t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    have h2 : ‖g 0‖ * Real.exp (C * t) = Real.sqrt ((‖g 0‖ * Real.exp (C * t)) ^ 2) :=
      (Real.sqrt_sq hb).symm
    rw [h1, h2]; exact Real.sqrt_le_sqrt hsq
  have htT' : t ≤ T' := ht.2
  have hmono : Real.exp (C * t) ≤ Real.exp (C * T') :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT' hC0)
  calc ‖g t‖ ≤ ‖g 0‖ * Real.exp (C * t) := hgtnorm
    _ ≤ ‖g 0‖ * Real.exp (C * T') := by
        exact mul_le_mul_of_nonneg_left hmono (norm_nonneg _)
    _ = Real.exp (C * T') * ‖g 0‖ := by ring

/-- **L9 with `hGderiv` discharged** (`Q1-C`, first half).

The same conclusion as `regularizedVP_L2_gronwall`, but hypothesized only on the ODE
itself: `f` solves `∂ₜf = NL_ε(t, f t)` into `X_*`. The regularity bookkeeping is supplied
by `physRep_hasDerivAt`.

This is the version later slices should consume: the source's `hGderiv` seam is gone. -/
theorem regularizedVP_L2_gronwall_of_solution {P : ℝ}
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (f : ℝ → Xast d M) (T' : ℝ) (hT' : T' ∈ Set.Icc (0 : ℝ) T)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T',
      HasDerivAt f (NLeps E.toRegularizedOperators t (f t)) t)
    (hbridge : ∀ t ∈ Set.Icc (0 : ℝ) T', L2SkewBridgeData P E f t) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) T',
      ‖E.physRep (f t)‖ ≤ Real.exp (C * T') * ‖E.physRep (f 0)‖ :=
  regularizedVP_L2_gronwall E f T' hT'
    (fun t ht => physRep_hasDerivAt E f (hderiv t ht)) hbridge

/-! ## L10 -- the `X_*` differential inequality -/

/-- The unrestricted `X_*` bound constant
`C_{ε,T,f⁰} = C^P C^F (‖∇_v f⁰‖_{X_*^{+m}} + (C^S)²)`. The `L₁` term contributes
`C^P C^F ‖∇_v f⁰‖`, the `L₂` term `C^P C^F (C^S)²`. Not uniform in `ε`. -/
def xastNLConst (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) : ℝ :=
  E.CP * E.CF * (‖E.gradVf0‖ + E.CS ^ 2)

theorem xastNLConst_nonneg
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) :
    0 ≤ xastNLConst E :=
  mul_nonneg (mul_nonneg E.CP_nonneg E.CF_nonneg) (by positivity)

/-- Plain-real polynomial backbone, kept off the heavy `Xast`/`physRep` atoms: the sum
`cp·cf·g0·nf + cp·cf·cs²·nf·nx` is dominated by the bilinear target
`cp·cf·(g0+cs²)·(1+nf)·(1+nx)`, since the difference factors as the manifestly
nonnegative `cp·cf·(g0·(1+nx+nf·nx) + cs²·(1+nf+nx))`. -/
private theorem NL_arith {cp cf cs g0 nf nx nl : ℝ}
    (hnl : nl ≤ cp * cf * g0 * nf + cp * cf * cs ^ 2 * nf * nx)
    (hcp : 0 ≤ cp) (hcf : 0 ≤ cf) (hg0 : 0 ≤ g0) (hnf : 0 ≤ nf) (hnx : 0 ≤ nx) :
    nl ≤ cp * cf * (g0 + cs ^ 2) * (1 + nf) * (1 + nx) := by
  have hbr : (0 : ℝ) ≤ g0 * (1 + nx + nf * nx) + cs ^ 2 * (1 + nf + nx) := by
    have h1 : (0 : ℝ) ≤ 1 + nx + nf * nx := by nlinarith [mul_nonneg hnf hnx]
    have h2 : (0 : ℝ) ≤ 1 + nf + nx := by linarith
    have := mul_nonneg hg0 h1
    have := mul_nonneg (sq_nonneg cs) h2
    linarith
  have hbig : (0 : ℝ) ≤ cp * cf * (g0 * (1 + nx + nf * nx) + cs ^ 2 * (1 + nf + nx)) :=
    mul_nonneg (mul_nonneg hcp hcf) hbr
  nlinarith [hnl, hbig]

/-- **The unrestricted `X_*` bound on `NL_ε`** (the L10 core).

`‖NL_ε(t,g)‖_{X_*} ≤ xastNLConst E · (1 + ‖g‖_{L²}) · (1 + ‖g‖_{X_*})` for `t ∈ [0,T]`.

This is the L5 estimate algebra *without* the ball-`R` downgrade. `L₁` by A4 + A1; `L₂` by
D6 + A3 (twice) + A4 + A1. Crucially A1 keeps the **physical** norm `‖g‖_{L²}` on the
right, so the `L₂` term is bilinear rather than quadratic in the carrier norm -- which is
what makes the resulting differential inequality Grönwall-closable. No skew cancellation
is used or needed. -/
theorem NLeps_Xast_norm_le
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (g : Xast d M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖NLeps E.toRegularizedOperators t g‖
      ≤ xastNLConst E * (1 + ‖E.physRep g‖) * (1 + ‖g‖) := by
  have hg0_nn : 0 ≤ ‖E.gradVf0‖ := norm_nonneg _
  have hnf2_nn : 0 ≤ ‖E.physRep g‖ := norm_nonneg _
  have hnx_nn : 0 ≤ ‖g‖ := norm_nonneg _
  set nf2 := ‖E.physRep g‖ with hnf2
  set nx := ‖g‖ with hnx
  -- `L₁`: A4 ∘ A1.
  have hL1 : ‖L1 E.toRegularizedOperators t g‖ ≤ E.CP * E.CF * ‖E.gradVf0‖ * nf2 := by
    have hL1eq : L1 E.toRegularizedOperators t g = -(E.prodLow (E.Feps g t) E.gradVf0) := rfl
    rw [hL1eq, norm_neg]
    calc ‖E.prodLow (E.Feps g t) E.gradVf0‖
        ≤ E.CP * ‖E.Feps g t‖ * ‖E.gradVf0‖ := E.tame_product _ _
      _ ≤ E.CP * (E.CF * nf2) * ‖E.gradVf0‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (E.field_bound g t ht) E.CP_nonneg) (norm_nonneg _)
      _ = E.CP * E.CF * ‖E.gradVf0‖ * nf2 := by ring
  -- `L₂`: D6 ∘ A3 ∘ A4 ∘ A1, with A3 used twice.
  have hDt : ‖E.Dt t (E.Seps g)‖ ≤ E.CS * nx :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (E.smoothing_bound g t ht)
  set hpr := E.prodLow (E.Feps g t) (E.Dt t (E.Seps g)) with hpr_def
  have hh : ‖hpr‖ ≤ E.CP * (E.CF * nf2) * (E.CS * nx) := by
    rw [hpr_def]
    calc ‖E.prodLow (E.Feps g t) (E.Dt t (E.Seps g))‖
        ≤ E.CP * ‖E.Feps g t‖ * ‖E.Dt t (E.Seps g)‖ := E.tame_product _ _
      _ ≤ E.CP * (E.CF * nf2) * (E.CS * nx) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (E.field_bound g t ht) E.CP_nonneg)
            hDt (norm_nonneg _)
            (mul_nonneg E.CP_nonneg (mul_nonneg E.CF_nonneg hnf2_nn))
  have hSeps : ‖E.Seps hpr‖ ≤ E.CS * ‖hpr‖ :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (E.smoothing_bound hpr t ht)
  have hL2 : ‖L2 E.toRegularizedOperators t g‖ ≤ E.CP * E.CF * E.CS ^ 2 * nf2 * nx := by
    have hL2eq : L2 E.toRegularizedOperators t g = -(E.inclMm (E.Seps hpr)) := rfl
    rw [hL2eq, norm_neg]
    calc ‖E.inclMm (E.Seps hpr)‖
        ≤ ‖E.Seps hpr‖ := E.inclMm_norm_le _
      _ ≤ E.CS * ‖hpr‖ := hSeps
      _ ≤ E.CS * (E.CP * (E.CF * nf2) * (E.CS * nx)) := mul_le_mul_of_nonneg_left hh E.CS_nonneg
      _ = E.CP * E.CF * E.CS ^ 2 * nf2 * nx := by ring
  -- Combine and dominate by the bilinear target.
  have hsum : ‖NLeps E.toRegularizedOperators t g‖
      ≤ E.CP * E.CF * ‖E.gradVf0‖ * nf2 + E.CP * E.CF * E.CS ^ 2 * nf2 * nx := by
    calc ‖NLeps E.toRegularizedOperators t g‖
        = ‖L1 E.toRegularizedOperators t g + L2 E.toRegularizedOperators t g‖ := by
          rw [NLeps_eq_L1_add_L2]
      _ ≤ ‖L1 E.toRegularizedOperators t g‖ + ‖L2 E.toRegularizedOperators t g‖ :=
          norm_add_le _ _
      _ ≤ E.CP * E.CF * ‖E.gradVf0‖ * nf2 + E.CP * E.CF * E.CS ^ 2 * nf2 * nx :=
          add_le_add hL1 hL2
  exact NL_arith hsum E.CP_nonneg E.CF_nonneg hg0_nn hnf2_nn hnx_nn

/-- **L10 -- the bilinear `X_*` differential inequality**
(`prop:P00B-Xast-differential`, `eq:P00B-Xast-differential`).

For a `C¹`-into-`X_*` solution `f` on `[0,T'] ⊆ [0,T]`, the right (lower) Dini derivative
of `t ↦ ‖f t‖_{X_*}` is bounded by `C·(1+‖f t‖_{L²})·(1+‖f t‖_{X_*})` with
`C = xastNLConst E`, expressed in the precise slope form
`∃ᶠ z in 𝓝[>] t, (z−t)⁻¹·(‖f z‖ − ‖f t‖) < c` for every `c` above the bound.

That slope form is `HasDerivWithinAt.liminf_right_slope_norm_le` applied directly, which
is what dissolves the Dini-at-zeros subtlety: the derivative of `‖·‖` is never formed. It
is also exactly the `hf'` input `le_gronwallBound_of_liminf_deriv_right_le` wants. -/
theorem regularizedVP_Xast_diffineq
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (f : ℝ → Xast d M) (T' : ℝ) (hT' : T' ∈ Set.Icc (0 : ℝ) T)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T',
      HasDerivAt f (NLeps E.toRegularizedOperators t (f t)) t) :
    ∃ C ≥ 0, ∀ t ∈ Set.Ico (0 : ℝ) T', ∀ c : ℝ,
      C * (1 + ‖E.physRep (f t)‖) * (1 + ‖f t‖) < c →
        ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (‖f z‖ - ‖f t‖) < c := by
  obtain ⟨hT'0, hT'T⟩ := hT'
  refine ⟨xastNLConst E, xastNLConst_nonneg E, fun t ht c hc => ?_⟩
  have htIcc : t ∈ Set.Icc (0 : ℝ) T' := Set.Ico_subset_Icc_self ht
  have htIccT : t ∈ Set.Icc (0 : ℝ) T := ⟨htIcc.1, le_trans htIcc.2 hT'T⟩
  have hHD : HasDerivWithinAt f (NLeps E.toRegularizedOperators t (f t)) (Set.Ici t) t :=
    (hderiv t htIcc).hasDerivWithinAt
  have hnorm : ‖NLeps E.toRegularizedOperators t (f t)‖ < c :=
    lt_of_le_of_lt (NLeps_Xast_norm_le E (f t) t htIccT) hc
  exact hHD.liminf_right_slope_norm_le hnorm

/-- **L10 -- the linearized `X_*` differential inequality**
(`eq:P00B-Xast-linear-ode`).

Inserting a finite `L²` ceiling `‖f t‖_{L²} ≤ Kceil` linearizes the bilinear inequality:
the right Dini derivative of `t ↦ ‖f t‖_{X_*}` is bounded by `C·(1+‖f t‖_{X_*})` with
`C = xastNLConst E · (1 + Kceil)`. Grönwall-ready for the continuation argument.

`hL2ceil` is stated as the source states it. It is *not* an assumption of the
development -- see `regularizedVP_Xast_diffineq_linear_of_solution`, which supplies it
from L9. -/
theorem regularizedVP_Xast_diffineq_linear
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (f : ℝ → Xast d M) (T' : ℝ) (hT' : T' ∈ Set.Icc (0 : ℝ) T)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T',
      HasDerivAt f (NLeps E.toRegularizedOperators t (f t)) t)
    (Kceil : ℝ) (hKceil : 0 ≤ Kceil)
    (hL2ceil : ∀ t ∈ Set.Icc (0 : ℝ) T', ‖E.physRep (f t)‖ ≤ Kceil) :
    ∃ C ≥ 0, ∀ t ∈ Set.Ico (0 : ℝ) T', ∀ c : ℝ,
      C * (1 + ‖f t‖) < c →
        ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (‖f z‖ - ‖f t‖) < c := by
  obtain ⟨hT'0, hT'T⟩ := hT'
  refine ⟨xastNLConst E * (1 + Kceil),
    mul_nonneg (xastNLConst_nonneg E) (by linarith), fun t ht c hc => ?_⟩
  have htIcc : t ∈ Set.Icc (0 : ℝ) T' := Set.Ico_subset_Icc_self ht
  have htIccT : t ∈ Set.Icc (0 : ℝ) T := ⟨htIcc.1, le_trans htIcc.2 hT'T⟩
  have hHD : HasDerivWithinAt f (NLeps E.toRegularizedOperators t (f t)) (Set.Ici t) t :=
    (hderiv t htIcc).hasDerivWithinAt
  -- Bilinear bound, then dominate `1+‖f t‖_{L²} ≤ 1+Kceil`.
  have hbil : ‖NLeps E.toRegularizedOperators t (f t)‖
      ≤ xastNLConst E * (1 + ‖E.physRep (f t)‖) * (1 + ‖f t‖) :=
    NLeps_Xast_norm_le E (f t) t htIccT
  have hlin : xastNLConst E * (1 + ‖E.physRep (f t)‖) * (1 + ‖f t‖)
      ≤ xastNLConst E * (1 + Kceil) * (1 + ‖f t‖) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (xastNLConst_nonneg E)
    linarith [hL2ceil t htIcc]
  have hnorm : ‖NLeps E.toRegularizedOperators t (f t)‖ < c :=
    lt_of_le_of_lt (le_trans hbil hlin) hc
  exact hHD.liminf_right_slope_norm_le hnorm

/-- **L10 linearized, with `hL2ceil` discharged** (`Q1-C`, second half).

The `L²` ceiling is not an extra assumption: it is L9's conclusion in this same module.
Given only the ODE and the skew bridge, `regularizedVP_L2_gronwall_of_solution` supplies
`Kceil = exp(C·T')·‖physRep (f 0)‖`, and the linearized differential inequality follows.

So both hypotheses the source threads as seams -- `hGderiv` and `hL2ceil` -- are gone from
this interface, and the only remaining gates are the assumed bundle and the skew bridge.
That is the whole return on the `Q1-C` trade, and it is paid here. -/
theorem regularizedVP_Xast_diffineq_linear_of_solution {P : ℝ}
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (f : ℝ → Xast d M) (T' : ℝ) (hT' : T' ∈ Set.Icc (0 : ℝ) T)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T',
      HasDerivAt f (NLeps E.toRegularizedOperators t (f t)) t)
    (hbridge : ∀ t ∈ Set.Icc (0 : ℝ) T', L2SkewBridgeData P E f t) :
    ∃ C ≥ 0, ∀ t ∈ Set.Ico (0 : ℝ) T', ∀ c : ℝ,
      C * (1 + ‖f t‖) < c →
        ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (‖f z‖ - ‖f t‖) < c := by
  obtain ⟨K, _hK0, hK⟩ :=
    regularizedVP_L2_gronwall_of_solution E f T' hT' hderiv hbridge
  exact regularizedVP_Xast_diffineq_linear E f T' hT' hderiv
    (Real.exp (K * T') * ‖E.physRep (f 0)‖) (by positivity) hK

end RegularizedVP
