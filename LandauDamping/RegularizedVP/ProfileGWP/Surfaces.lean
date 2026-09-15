import LandauDamping.Base.FieldTrace
import LandauDamping.RegularizedVP.GlobalExistence

/-!
# P00 -- the packet-facing surfaces MR1-MR4 and AUX1-AUX3

The wrapper layer of the P00 capstone (`P00_regularized_profile_vp_gwp_pedantic`): each
of the packet's main results and auxiliary lemmas is restated under its packet-facing
name over the P00A/P00B declarations that already prove it. **No analytic content is
re-derived here** -- every declaration in this module is a binding, a restatement, or (in
one case) a pure real-arithmetic domination.

The assembly of the headline is `ProfileGWP/Headline.lean`.

## What each surface binds to

| surface | binds to |
|---|---|
| MR1 `mr1_field_WNinf_bound` | `FieldTrace.pullbackField_WNinf_bound` (Stage 5 slice 9) |
| MR1 `mr1_baseField_WNinf_bound` | `FieldTrace.field_WNinf_bound` (Stage 5 slice 8) |
| AUX3 `aux3_divfree_identity` | `FieldTrace.shiftedDiv_pullbackField_eq_zero` (Stage 5 slice 9) |
| AUX1 `aux1_smoothing_bound` | the bundle's A3 field |
| AUX2 `aux2_tame_product` | the bundle's A4 field |
| AUX2 `aux2_field_Gevrey_bound` | the bundle's A1 field |
| MR2 | L5, L6 and the Picard core (slices 3-4) |
| MR3 | L8 (slice 5) |
| MR4 | L11 / L12 and L9 (slices 5-6) |

This is where Stage 5's field-trace work is *consumed*: `pullbackField_WNinf_bound` and
`shiftedDiv_pullbackField_eq_zero` were slice 9's deliverables, and MR1/AUX3 are the only
consumers of them in the whole development.

## The `L²`-representative gap, recorded

MR1 measures its input in `mixedL2Norm a`, the `L²` norm of the mixed Fourier-coefficient
field, while the rest of the packet uses the physical recovery `‖physRep h‖`. **No lemma
in this repository identifies the two.** Doing so is the mixed Fourier–Plancherel isometry
between the coefficient side and the physical phase-space `L²` element -- genuine analytic
content, not a rename. So MR1 keeps the native coefficient norm, and the bridge is a
recorded obligation rather than a silent identification. Downstream consumers that need
MR1's bound in the carrier norm must thread it.

## Label correction (`Q4`)

`aux1_smoothing_bound` cites **`lem:P00-Smap`**. The migration source's docstring cites
`eq:P00-Seps-bd`, which exists in **no** tex in the intake corpus -- found by opening the
citation during the Stage-7 recon. `lem:P00-Smap` is the statement actually meant; it
differs from what the Lean proves in two recordable ways, both on this module's page.

## Provenance

Ported from `PDE/Kinetic/RegularizedVP/RegularizedProfileGWP.lean` (MR1-MR4 and
AUX1-AUX3 wrappers) at TestProject tag `phase4-reference` (`d806e17`). Statements verbatim
modulo the `physRep` substitution (`Q1-C`), the `latticeFreqSq` re-typing (below) and the
label correction above.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open Geometry
open CoordSobolev
open FieldTrace

namespace RegularizedVP

/-! ## MR1 -- the field `W^{N,∞}` bounds -/

/-- **MR1 -- phase-space field `W^{N,∞}` bound** (packet-facing).

For fixed `ε`, symbol `W` with decay `‖W k‖ ≤ C_W·|k|^{-(1+γW)}`, regularity index `q`
with `d < 2q`, horizon `T` and order `N`, there is `C > 0` such that for every coefficient
field `a` and every `t ∈ [0,T]`,
`sup ‖F_ε[a](t)‖_{W^{N,∞}} ≤ C · ‖a‖_{L²}`, where
`F_ε[a](t,z,v) = E_ε[a](t, z + t v)` is the phase-space pullback field.

A thin wrapper over `FieldTrace.pullbackField_WNinf_bound`; the analytic bound is not
re-derived. The `L²` representative is the coefficient norm `mixedL2Norm a` -- see the
module docstring for the recorded carrier-bridge obligation.

The quantifier order `(ε, T, N) → ∃ C → ∀ a → ∀ t` is preserved: the field/symbol data and
`q` precede the constant, and the coefficient field and time are quantified after it. -/
theorem mr1_field_WNinf_bound {d : ℕ} {ε : ℝ} (W : LatticeVec d → ℂ) {C_W γW : ℝ}
    (hε : 0 < ε) (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) (T : ℝ) (N : ℕ) :
    ∃ C > 0, ∀ (a : MixedCoeffField d d)
      (_hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
      (_ha : MixedCoeffL2 a) (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) T),
      phaseSupSobolevNorm N (pullbackField ε W a t)
        ≤ ENNReal.ofReal (C * mixedL2Norm a) :=
  FieldTrace.pullbackField_WNinf_bound W hε hC_W hγW hW q hq T N

/-- **MR1 -- base-field `W^{N,∞}` bound** (companion).

The un-pulled-back ingredient: the torus field `E_ε[a](t)` on `X d`, in `supSobolevNorm`.
Same quantifier order and `L²` representative as `mr1_field_WNinf_bound`. This is the
`N = 0` field sup-bound the velocity estimate uses. A thin wrapper over
`FieldTrace.field_WNinf_bound`. -/
theorem mr1_baseField_WNinf_bound {d : ℕ} {ε : ℝ} (W : LatticeVec d → ℂ) {C_W γW : ℝ}
    (hε : 0 < ε) (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) (T : ℝ) (N : ℕ) :
    ∃ C > 0, ∀ (a : MixedCoeffField d d)
      (_hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
      (_ha : MixedCoeffL2 a) (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) T),
      supSobolevNorm N (field ε W a t) ≤ ENNReal.ofReal (C * mixedL2Norm a) :=
  FieldTrace.field_WNinf_bound W hε hC_W hγW hW q hq T N

/-! ## AUX3 -- the divergence-free identity -/

/-- **AUX3 -- the divergence-free identity** (packet-facing).

The structural fact behind the `L²` skew cancellation: because the field functional is the
affine free-transport pullback `F_ε[a](t,z,v) = E_ε[a](t, z + t·v)` -- depending on `(z,v)`
only through `x = z + t·v` -- the shifted divergence vanishes identically:
`shiftedDivergence t (pullbackField ε W a t) z v = 0`.

The chain rule on `x = z + t·v` gives `∇_v F_ε = t (∇_x E_ε)` and `∇_z F_ε = (∇_x E_ε)`, so
`(∇_v − t∇_z)·F_ε = t(∇_x·E_ε) − t(∇_x·E_ε) = 0`.

A thin binding of `FieldTrace.shiftedDiv_pullbackField_eq_zero`, where the `C¹` regularity
of each field component is supplied internally by the field smoothness. This is the
hypothesis `hdivfree` that L8 consumes. -/
theorem aux3_divfree_identity {d : ℕ} {ε : ℝ} (W : LatticeVec d → ℂ) {C_W γW : ℝ}
    (hε : 0 < ε) (hC_W : 0 < C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) (T : ℝ) (a : MixedCoeffField d d)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
    (ha : MixedCoeffL2 a) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (z v : X d) :
    shiftedDivergence t (pullbackField ε W a t) z v = 0 :=
  FieldTrace.shiftedDiv_pullbackField_eq_zero W hε hC_W hW q hq T a hmeas ha t ht z v

/-! ## AUX1 / AUX2 -- the imported estimates, as packet-facing existentials -/

variable {d M m N : ℕ} {ε s r T : ℝ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] {vDecayClass : Prop}

/-- **AUX1 -- the smoothing / shifted-derivative bound** (packet-facing, `lem:P00-Smap`).

> for fixed `(ε, m, T)` there is `C^S ≥ 0` such that for every `h ∈ X_*` and every
> `t ∈ [0,T]`, `‖S_ε h‖_{X_*^{+m}} + ‖𝒟ₜ S_ε h‖_{X_*^{+m}} ≤ C^S · ‖h‖_{X_*}`.

A thin wrapper over the bundle's A3 field, with witness `E.CS`. **Imported, not
re-derived**: the analytic content is a multiplier–Leibniz bound on the Gevrey symbol, and
is discharged by whatever instantiation furnishes the bundle.

After `P16a` G2, `𝒟ₜ S_ε h` is `ℝ^d`-valued and `‖·‖` on it is the `Pi` sup norm
`⨆_j ‖(𝒟ₜ S_ε h)_j‖_{X_*^{+m}}`; the source's display does not fix a norm on the vector
index and `C^S` is opaque, so the readings differ by an absorbed constant.

The label is `lem:P00-Smap`, not the `eq:P00-Seps-bd` the migration source's docstring
cites -- that label exists in no tex in the intake corpus. See this module's page for the
two ways this statement differs from `lem:P00-Smap`. -/
theorem aux1_smoothing_bound
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) :
    ∃ C ≥ 0, ∀ (h : Xast d M) (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      ‖E.Seps h‖ + ‖E.Dt t (E.Seps h)‖ ≤ C * ‖h‖ :=
  ⟨E.CS, E.CS_nonneg, E.smoothing_bound⟩

/-- **AUX2 -- the Gevrey tame-product bound** (packet-facing, `lem:P00-product`).

> there is `C_* ≥ 0` (depending on `M, r_*, s_*, d`, **not** on `ε, T`) such that for every
> `φ ∈ Gev` and every `h ∈ X_*^{+m}`, `‖φ·h‖_{X_*} ≤ C_* ‖φ‖_{Gev} ‖h‖_{X_*^{+m}}`.

A thin wrapper over the bundle's A4 field, with witness `E.CP`. **Source-authorized
externalization to P03, not reproved inline**: a fully unconditional instantiation needs
the P03 Gevrey-product-rule → `X_*` bridge, which the source itself defers to a separate
packet. Until that lands, this surface is bundle-conditional.

After `P16a` G2 the second factor is `ℝ^d`-valued and the product is the dot product in the
vector index, as in `eq:reg-profile`; `‖b‖` is the `Pi` sup norm, so `C_*` absorbs the factor
`d` from the contraction. -/
theorem aux2_tame_product
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) :
    ∃ C ≥ 0, ∀ (a : W) (b : Fin d → Xast d (M + m)),
      ‖E.prodLow a b‖ ≤ C * ‖a‖ * ‖b‖ :=
  ⟨E.CP, E.CP_nonneg, E.tame_product⟩

/-- **AUX2 -- the field Gevrey-norm bound** (packet-facing, last claim of
`lem:P00-product`).

> for fixed `(ε, T)` there is `C' ≥ 0` such that for every `f ∈ X_*` and every `t ∈ [0,T]`,
> `‖𝓕_ε[f](t)‖_{Gev} ≤ C' · ‖f‖_{L²}`.

A thin wrapper over the bundle's A1 field. In this bundle the field codomain `W` **is** the
Gevrey carrier, so the field's Gevrey norm is exactly `‖E.Feps f t‖`, and the `L²`
representative is `‖E.physRep f‖`. Constants are per-lemma and are **not** unified with
MR1's. -/
theorem aux2_field_Gevrey_bound
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) :
    ∃ C ≥ 0, ∀ (f : Xast d M) (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      ‖E.Feps f t‖ ≤ C * ‖E.physRep f‖ :=
  ⟨E.CF, E.CF_nonneg, E.field_bound⟩

/-! ## MR2 -- the local theory -/

/-- **MR2 -- local Lipschitz / linear growth of `NL_ε`** (packet-facing).

`NL_ε(t,·) : X_* → X_*` is jointly continuous and, on every ball, locally Lipschitz and of
linear growth, uniformly on `[0,T]`. A restatement of L5; the quantifier order
`(ε,T) → ∀ R > 0 → ∃ L → ∀ t → ∀ f g` is preserved verbatim.

**Affine-in-`R` refinement, recorded not re-exposed.** The witness is `L = C·(1+R)` with
`C = C^P C^F (‖∇_v f⁰‖ + 2(C^S)²)` independent of `R`, which realizes the packet's affine
form `L = C^{(1)} + C^{(2)}·R` with `C^{(1)} = C^{(2)} = C`. The surface keeps the
existential-`L` form. -/
theorem mr2_NL_locallyLipschitz
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) :
    Continuous (Function.uncurry E.NL) ∧
      ∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ f g : Xast d M,
        ‖f‖ ≤ R → ‖g‖ ≤ R →
          ‖E.NL t f‖ ≤ L * (1 + ‖f‖) ∧ ‖E.NL t f - E.NL t g‖ ≤ L * ‖f - g‖ :=
  ⟨(regularizedNL_locallyLipschitz E 1 one_pos).2,
    fun R hR => (regularizedNL_locallyLipschitz E R hR).1⟩

/-- **MR2 -- the Picard–Lindelöf data** (packet-facing engine binding).

From any base point `t₀ ∈ [0,T]` and datum `x₀` with `‖x₀‖ ≤ R`, `NL_ε` satisfies Mathlib's
`IsPicardLindelof` hypotheses on `[t₀, min T (t₀ + localTime E R)]`. A re-export of slice
4's core, bound here to honour the packet's reuse map. -/
theorem mr2_isPicardLindelof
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
      (K := ⟨nlConst E R, nlConst_nonneg E R⟩) :=
  regularizedVP_isPicardLindelof E R hR t₀ ht₀ x₀ hx₀

/-- **MR2 -- the unique `C¹` local solution** (packet-facing).

For any datum `f_in` with `‖f_in‖ ≤ R`, the regularized profile ODE has a local `C¹`
solution on `[0,τ]` with `0 < τ ≤ T`, unique among solutions on `[0,τ]` sharing the datum.
A restatement of slice 4's `regularizedVP_localSolution`. The **maximal**-solution clause
of MR2 is `ProfileGWP/Headline.lean`'s `mr2_maximalSolution`. -/
theorem mr2_localSolution
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (hT : 0 < T) (f_in : Xast d M) (R : ℝ) (hR : ‖f_in‖ ≤ R) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧
      ∃ f : ℝ → Xast d M, ContDiffOn ℝ 1 f (Set.Icc 0 τ) ∧ f 0 = f_in ∧
        AbstractODE.IsSolutionOn E.NL f 0 τ ∧
        (∀ g : ℝ → Xast d M, g 0 = f_in →
          AbstractODE.IsSolutionOn E.NL g 0 τ → Set.EqOn f g (Set.Icc 0 τ)) :=
  regularizedVP_localSolution E hT f_in R hR

/-- **MR2 -- uniform local existence `(∗)`** (packet-facing). A restatement of slice 4's
deliverable; the local-theory input the maximal-solution packaging consumes. -/
theorem mr2_uniformLocalExistence
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (hT : 0 < T) :
    AbstractODE.UniformLocalExistence E.NL T :=
  regularizedVP_uniformLocalExistence E hT

/-! ## MR3 -- the `L²` skew-cancellation identity -/

set_option linter.unusedVariables false in
/-- **MR3 -- the `L²` skew-cancellation identity** (packet-facing).

The MR3 source statement is the `L²` energy balance along a solution,
`½ d/dt ‖f_ε‖²_{L²} = −Re ⟨f_ε, F_ε[f_ε]·∇_v f⁰⟩_{L²}`: the quadratic nonlinearity
contributes **exactly zero**, so the `L²` growth is driven solely by the linear forcing.

The analytic core -- the only non-bookkeeping content -- is the skew cancellation itself,
which is slice 5's `l2_skew_cancellation`, re-exported here verbatim under the packet name.
The `½ d/dt ‖·‖²` differentiation and the split of `NL_ε` live in `EnergyEstimates.lean`;
no ODE calculus is re-derived here.

Faithfulness to the source's hypotheses: the **reality of `F_ε`** is carried by the type
`F : X d → X d → (Fin d → ℝ)` (values in `ℝ^d`, not `ℂ^d`), which keeps the stated and
proved identity aligned; `S_ε` self-adjointness is `hSadj`; the divergence-free identity is
`hdivfree` (supplied in practice by `aux3_divfree_identity`); and the `𝒟ₜ`-IBP boundary
vanishing is carried by the explicit gates `hu_per`, `hdecay` and `hIBP`. The
lift ↔ `Lp(ZV)` transport is `htransport`, exactly as in L8 -- no identification is
fabricated. Three of those hypotheses are formally unused for the reason recorded on the
`SkewCancellation` page.

**The period is a parameter (`P16b` item 34), matching `L2SkewBridgeData`.** This surface was
stated at `P = 1`, the unit-cell convention `H_phys d` was ported at; but decision `D4` pins the
character normalization, so every lift arising in this development is `2π`-periodic and the
transport gate the concrete descent supplies (`Nonlinear.Witness.liftL2Transport_of_isBoxLift`)
lands at `P = 2π`. Hardcoding `1` therefore made the surface satisfiable only at `z`-constant
lifts. `P` is inert in the proof, exactly as in the underlying `l2_skew_cancellation`. -/
theorem mr3_l2_skew_cancellation {d : ℕ} {t : ℝ}
    {Seps : H_phys d → H_phys d}
    {f : H_phys d}
    {descendToHphys : (X d → X d → ℂ) → H_phys d}
    {u : X d → X d → ℂ} {F : X d → X d → (Fin d → ℝ)} (P : ℝ)
    (hu_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u))
    (hu_per : ZPeriodicLift P u)
    (hu_rep : descendToHphys u = Seps f)
    (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : X d × X d => F p.1 p.2))
    (hSadj : ∀ a b : H_phys d, inner ℂ (Seps a) b = inner ℂ a (Seps b))
    (hdivfree : ∀ z v : X d,
      shiftedDivergence t (fun z' v' j => ((F z' v' j : ℝ) : ℂ)) z v = 0)
    (hdecay : VDecayFlux t F u)
    (hIBP : ShiftedDivIBP P t F u)
    (htransport : LiftL2Transport P descendToHphys u (skewIntegrand t F u)) :
    (inner ℂ f (Seps (descendToHphys (skewIntegrand t F u)))).re = 0 :=
  l2_skew_cancellation P hu_smooth hu_per hu_rep hF_smooth hSadj hdivfree hdecay hIBP htransport

/-! ## MR4 -- continuation, the `L²` ceiling, and the finite-interval bound -/

/-- **MR4 -- the continuation criterion / blow-up alternative** (packet-facing).

A maximal solution whose `X_*`-norm stays bounded on its existence interval reaches the
horizon. A re-export of `regularizedVP_continuationCriterion`. -/
theorem mr4_continuationCriterion
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (hT : 0 < T)
    {f : ℝ → Xast d M} {Tmax : ℝ}
    (hmax : AbstractODE.IsMaximalSolution E.NL T f Tmax)
    (hbd : ∃ R : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) Tmax, ‖f t‖ ≤ R) :
    Tmax = T :=
  regularizedVP_continuationCriterion E hT hmax hbd

/-- **MR4 -- the MR3-driven `L²` ceiling feed** (packet-facing).

The MR3 → MR4 bridge: the `L²` Grönwall bound supplying the ceiling
`Kceil = exp(C·T')·‖f 0‖_{L²}` that the global a-priori bound consumes.

Bound to the **discharged** version `regularizedVP_L2_gronwall_of_solution`, so this
surface is hypothesized on the ODE alone plus the skew bridge -- the source's `hGderiv`
regularity seam does not appear. -/
theorem mr4_L2_ceiling {P : ℝ}
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (f : ℝ → Xast d M) (T' : ℝ) (hT' : T' ∈ Set.Icc (0 : ℝ) T)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T',
      HasDerivAt f (NLeps E.toRegularizedOperators t (f t)) t)
    (hbridge : ∀ t ∈ Set.Icc (0 : ℝ) T', L2SkewBridgeData P E f t) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) T',
      ‖E.physRep (f t)‖ ≤ Real.exp (C * T') * ‖E.physRep (f 0)‖ :=
  regularizedVP_L2_gronwall_of_solution E f T' hT' hderiv hbridge

/-- **MR4 -- global existence with the sharp (`+0`) finite-interval bound** (companion).

The sharper variant actually proved by the homogeneous right-Dini Grönwall on
`1 + ‖f‖_{X_*}`: globality plus
`‖f t‖_{X_*} ≤ (1 + ‖f_in‖_{X_*})·exp(C·T) − 1`, with **no** additive constant inside the
base factor. A re-export of `regularizedVP_globalOfAprioriBound`. -/
theorem mr4_continuation_global_sharp
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (hT : 0 < T) (f_in : Xast d M)
    {f : ℝ → Xast d M} {Tmax : ℝ}
    (hmax : AbstractODE.IsMaximalSolution E.NL T f Tmax)
    (hf0 : f 0 = f_in)
    (Kceil : ℝ) (hKceil : 0 ≤ Kceil)
    (hL2ceil : ∀ t ∈ Set.Ico (0 : ℝ) Tmax, ‖E.physRep (f t)‖ ≤ Kceil) :
    Tmax = T ∧ ∃ C ≥ 0, ∀ t ∈ Set.Ico (0 : ℝ) Tmax,
      ‖f t‖ ≤ (1 + ‖f_in‖) * Real.exp (C * T) - 1 :=
  regularizedVP_globalOfAprioriBound E hT f_in hmax hf0 Kceil hKceil hL2ceil

/-- **MR4 -- continuation and the finite-interval bound, in the source's verbatim additive
form** (packet-facing).

Globality together with
`‖f t‖_{X_*} ≤ (‖f_in‖_{X_*} + C)·exp(C·(1 + ‖f_in‖_{L²}))` on `[0,Tmax)`, which is how
the source displays the bound.

Obtained from the sharper `mr4_continuation_global_sharp` by **pure real-arithmetic
domination**: take `C := max (C₀·T) 1`; then `‖f_in‖ + C ≥ 1 + ‖f_in‖` and
`C·(1 + ‖f_in‖_{L²}) ≥ C ≥ C₀·T`, and dropping the `−1` gives the additive form. No
estimate is re-proved, and the two surfaces are both exposed so the headline can consume
whichever it needs. -/
theorem mr4_continuation_global
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (hT : 0 < T) (f_in : Xast d M)
    {f : ℝ → Xast d M} {Tmax : ℝ}
    (hmax : AbstractODE.IsMaximalSolution E.NL T f Tmax)
    (hf0 : f 0 = f_in)
    (Kceil : ℝ) (hKceil : 0 ≤ Kceil)
    (hL2ceil : ∀ t ∈ Set.Ico (0 : ℝ) Tmax, ‖E.physRep (f t)‖ ≤ Kceil) :
    Tmax = T ∧ ∃ C ≥ 0, ∀ t ∈ Set.Ico (0 : ℝ) Tmax,
      ‖f t‖ ≤ (‖f_in‖ + C) * Real.exp (C * (1 + ‖E.physRep f_in‖)) := by
  obtain ⟨hTmax, C₀, hC₀, hbound⟩ :=
    regularizedVP_globalOfAprioriBound E hT f_in hmax hf0 Kceil hKceil hL2ceil
  set ℓ : ℝ := ‖E.physRep f_in‖ with hℓ
  set C : ℝ := max (C₀ * T) 1 with hCdef
  have hC1 : (1 : ℝ) ≤ C := by rw [hCdef]; exact le_max_right _ _
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have hCT : C₀ * T ≤ C := by rw [hCdef]; exact le_max_left _ _
  have hℓ0 : 0 ≤ ℓ := norm_nonneg _
  refine ⟨hTmax, C, hC0, fun t ht => ?_⟩
  -- Factor-wise domination of the sharper homogeneous bound by the verbatim form.
  have hfac1 : 1 + ‖f_in‖ ≤ ‖f_in‖ + C := by linarith
  have hCle : C ≤ C * (1 + ℓ) := by
    have hexp : C * (1 + ℓ) = C + C * ℓ := by ring
    rw [hexp]; linarith [mul_nonneg hC0 hℓ0]
  have hfac2 : Real.exp (C₀ * T) ≤ Real.exp (C * (1 + ℓ)) :=
    Real.exp_le_exp.mpr (le_trans hCT hCle)
  have hprod : (1 + ‖f_in‖) * Real.exp (C₀ * T)
      ≤ (‖f_in‖ + C) * Real.exp (C * (1 + ℓ)) :=
    mul_le_mul hfac1 hfac2 (Real.exp_nonneg _) (by linarith [norm_nonneg f_in])
  calc ‖f t‖ ≤ (1 + ‖f_in‖) * Real.exp (C₀ * T) - 1 := hbound t ht
    _ ≤ (1 + ‖f_in‖) * Real.exp (C₀ * T) := by linarith
    _ ≤ (‖f_in‖ + C) * Real.exp (C * (1 + ℓ)) := hprod

end RegularizedVP
