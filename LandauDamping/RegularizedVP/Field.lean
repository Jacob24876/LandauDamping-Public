import LandauDamping.RegularizedVP.CarrierBridge

/-!
# The regularized vector field `NL_ε`, and the imported-estimate bundle

The D7 vector field `NL_ε(t,f) = -𝓕_ε[f](t)·∇_v f⁰ - S_ε(𝓕_ε[f](t)·𝒟ₜ S_ε f)` and the
imported assumption bundle `ass:P00B-imported-estimates` (A1-A4, `S_ε`
self-adjointness, the `H-1` `v`-decay class, the equilibrium regularity).

## What is *imported*, not proved here

The smoothing operator `S_ε`, the regularized field map `𝓕_ε[f](t)`, and all of
A1-A4 are **inputs**, produced by the companion P00A/P03/P04 packets and consumed
here as typed hypotheses -- never reproved or strengthened. In particular the
`W^{N,∞}_{z,v}` field bound A1 is the abstract interface realized concretely by this
repo's `FieldTrace.pullbackField_WNinf_bound` (Stage 5 slice 9), referenced by name
rather than instantiated: instantiating the bundle needs the P03 → `X_*` Gevrey-product
bridge and is frontier work by the source's own reckoning, so every Stage-7 headline
stays bundle-conditional.

`ass:P00B-imported-estimates` is therefore `partial` and will remain so: the whole
A1-A4 bundle is hypothesis. That is the source's own design (its `Q-LA-6` resolution
packages the imports as a typed structure precisely so that they are visibly
assumed), not a shortcut taken here.

## The physical recovery is a field (`Q1-C`)

The source's bundle feeds A1/A2 the *physical* `L²` norm through the concrete
`BoxTorusMixedL2Iso.physicalOf d M r s hr hs ·`, a bare function built from a mixed
Fourier multiplier calculus. Stage 7 replaces it with two fields,

    physRep           : Xast d M →L[ℂ] H_phys d
    physRep_dominated : ∀ h, ‖physRep h‖ ≤ ‖Aalpha d M 0 h‖

which is Stage-7 sign-off decision **`Q1-C`**. The `→L[ℂ]` is the point: it is
*stronger* than the source's bare function, and it is what lets `hGderiv` and
`hL2ceil` be discharged in slices 5 and 6 instead of assumed. The cost is that
`lem:P00B-base-domination` becomes `partial` -- the migration assumes what the source
proves -- recorded on the `CarrierBridge` page. Building the recovery is Stage 7.5,
register entry `DEC-7`.

`hr`/`hs` are **kept** even though nothing in Stage 7 consumes them. They record the
admissible Gevrey range `0 < r`, `s ∈ (0,1]` that the recovery must be built for at
Stage 7.5, so dropping them would lose the information that `physRep` is not an
arbitrary contraction but the recovery at a specific `(r,s)`. Keeping them makes the
bundle strictly harder to instantiate, so no theorem is weakened by the choice.

## Norm conventions

* `W^{N,∞}_{z,v}` -- modeled abstractly as a normed `ℂ`-vector space `W`; only its norm
  is used (A1/A2/A4). `N` is carried for provenance.
* `X_*` -- the carrier `Xast d M`; its norm is the D5 sum `∑_{α∈𝒜} ‖A_α h‖²_{L²}`.
* `X_*^{+m}` -- the **same** carrier with the larger budget, `Xast d (M + m)`; the D6
  embedding `‖·‖_{X_*} ≤ ‖·‖_{X_*^{+m}}` is the field `inclMm_norm_le`.
* `inner ℂ` is conjugate-linear in the **first** slot, matching the source.

## Type bookkeeping for `NL_ε` (forced by A3/A4)

`S_ε : X_* → X_*^{+m}` raises the budget (A3); `𝒟ₜ : X_*^{+m} → (ℝ^d-indexed) X_*^{+m}`;
the tame product `W → (Fin d → X_*^{+m}) → X_*` contracts the vector index and lands one
budget lower (A4); `∇_v f⁰ ∈ (Fin d → X_*^{+m})`; and the outer `S_ε` of the `X_*` product
is re-included by `inclMm`. So `NL_ε` is genuinely `X_*`-valued, suitable for the D8 Cauchy
problem `∂ₜ f = NL_ε(t,f)`.

## The `Fin d` vector index (`P16a` gate G2, register `DEC-P16-vector-index`)

In the source, `∇_v f⁰` and `𝒟ₜ S_ε f_ε` are **`ℝ^d`-valued** and `𝓕_ε·(·)` of
`eq:reg-profile` is a **dot product**. Until `P16a` this development typed `Dt`,
`prodLow`'s second slot and `gradVf0` as scalars, so no concrete `prodLow` could realize
`∑_j 𝓕_j ∂_{v_j} f⁰` and the composition was unchecked in exactly the place the source's
geometry lives. The three fields now carry the index; `L1`, `L2` and `NLeps` are unchanged
*as terms*, because both slots moved in lockstep.

`Fin d → Xast d (M + m)` takes its `NormedAddCommGroup`/`NormedSpace ℂ` from `Pi`, hence
the **sup** norm. So A3's `‖𝒟ₜ S_ε h‖` reads `⨆_j ‖(𝒟ₜ S_ε h)_j‖` and A4's `C^P` absorbs
the resulting factor `d` relative to an `ℓ²`-in-`j` reading. Both constants are opaque and
non-uniform in `ε` already, so no estimate is weakened; the module page records it.

## B3 is stated on `NL_ε`, not on `𝓕_ε` (`P16a` gate 2, register `MATH-P16-feps-continuity`)

The third field the real objects could not satisfy, repaired the same way as G1 and G2. The
`W^{N,∞}_{z,v}` norm is a supremum over **all** `(z,v)`, and the field functional is a pullback
along the characteristic shift, so its `t`-difference has sup norm equal to the field's
*oscillation* no matter how small the time step -- see `NL_jointContinuous`'s docstring for the
one-line bijection that proves it. The source never claims the `𝓕_ε` form;
`prop:P00B-local-lipschitz` claims continuity of `NL_ε` into `X_*`, an integral norm. The bundle
now carries exactly that.

## `𝒟ₜ`'s boundedness (`P16a` gate G1, register `DEC-P16-dt-bounded`)

The B4 enrichment used to assert `gradV, gradZ : X_*^{+m} →L[ℂ] X_*^{+m}` with
`Dt t h = gradV h − t·gradZ h` for **every** `h`. That is **unsatisfiable by the real
operators**: `∇_v` and `∇_z` are unbounded on a weighted `L²`, so no term of this bundle
could have carried the honest `𝒟ₜ` and the only instances were `Dt := 0` ones. What *is*
bounded is the **composite** `𝒟ₜ ∘ S_ε` — which is precisely why A3 bundles the two halves
jointly. The enrichment therefore carries `gradVSeps`, `gradZSeps` and `Dt_Seps_affine`,
and that composite form is the only one L5 ever uses.

## Provenance

Ported from `PDE/Kinetic/RegularizedVP/RegularizedField.lean` at TestProject tag
`phase4-reference` (`d806e17`). Verbatim apart from the `physRep` substitution above and
the two `P16a` repairs G1/G2 just described.
-/

open MeasureTheory

namespace RegularizedVP

/-! ## D7 -- imported operator data -/

/-- **Imported operator data for the regularized field `NL_ε`** (D7).

Bundles the *imported* (P00A/P03/P04) operators needed to *define* `NL_ε`:

* `Feps f t` -- the regularized field `𝓕_ε[f](t) ∈ W^{N,∞}_{z,v}` (here `W`);
* `Seps` -- the smoothing operator `S_ε : X_* → X_*^{+m}` (budget-raising, A3);
* `inclMm` -- the budget inclusion `X_*^{+m} ↪ X_*` (the D6 embedding);
* `Dt t` -- the shifted gradient `𝒟ₜ = ∇_v - t∇_z` on `X_*^{+m}`, `ℝ^d`-valued;
* `prodLow` -- the tame product `W → (Fin d → X_*^{+m}) → X_*`, contracting the vector
  index (one budget lower, A4);
* `gradVf0` -- the equilibrium datum `∇_v f⁰ ∈ (Fin d → X_*^{+m})`.

This is pure *data*: it carries no proof obligations, so `NL_ε` does not depend on any
estimate. The estimates live in `ImportedRegularizedEstimates`, which `extends` this. -/
structure RegularizedOperators (d M m : ℕ) (W : Type*)
    [NormedAddCommGroup W] [NormedSpace ℂ W] where
  /-- `𝓕_ε[f](t)` -- the imported regularized field, valued in `W = W^{N,∞}_{z,v}`. -/
  Feps : Xast d M → ℝ → W
  /-- `S_ε : X_* → X_*^{+m}` -- the imported budget-raising smoothing operator (A3). -/
  Seps : Xast d M → Xast d (M + m)
  /-- `X_*^{+m} ↪ X_*` -- the budget inclusion (D6 embedding `‖·‖_{X_*} ≤ ‖·‖_{X_*^{+m}}`). -/
  inclMm : Xast d (M + m) → Xast d M
  /-- `𝒟ₜ = ∇_v - t∇_z` -- the time-dependent shifted gradient on `X_*^{+m}`.
  **`ℝ^d`-valued** (`P16a` G2): the source's `𝒟ₜ S_ε f_ε` is a vector field, and the field
  contraction `𝓕_ε·(𝒟ₜ S_ε f_ε)` of `eq:reg-profile` is a dot product. -/
  Dt : ℝ → Xast d (M + m) → (Fin d → Xast d (M + m))
  /-- `W → (Fin d → X_*^{+m}) → X_*` -- the imported tame product, contracting the vector
  index and landing one budget lower (A4). -/
  prodLow : W → (Fin d → Xast d (M + m)) → Xast d M
  /-- `∇_v f⁰ ∈ (Fin d → X_*^{+m})` -- the equilibrium velocity-gradient datum, `ℝ^d`-valued
  (`P16a` G2). -/
  gradVf0 : Fin d → Xast d (M + m)

variable {d M m N : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **D7 `L₁`.** `L₁(t,f) = -𝓕_ε[f](t)·∇_v f⁰`. -/
noncomputable def L1 (O : RegularizedOperators d M m W) (t : ℝ) (f : Xast d M) : Xast d M :=
  -O.prodLow (O.Feps f t) O.gradVf0

/-- **D7 `L₂`.** `L₂(t,f) = -S_ε(𝓕_ε[f](t)·𝒟ₜ S_ε f)`, re-included into `X_*`. -/
noncomputable def L2 (O : RegularizedOperators d M m W) (t : ℝ) (f : Xast d M) : Xast d M :=
  -O.inclMm (O.Seps (O.prodLow (O.Feps f t) (O.Dt t (O.Seps f))))

/-- **D7 -- the regularized vector field `NL_ε(t,f) = L₁(t,f) + L₂(t,f)`**
(`eq:P00B-NL-def`).

`NL_ε(t,f) = -𝓕_ε[f](t)·∇_v f⁰ - S_ε(𝓕_ε[f](t)·𝒟ₜ S_ε f)`, an `X_*`-valued field
for the D8 Cauchy problem `∂ₜ f = NL_ε(t,f)` (`eq:P00B-ODE`). -/
noncomputable def NLeps (O : RegularizedOperators d M m W) (t : ℝ) (f : Xast d M) : Xast d M :=
  L1 O t f + L2 O t f

/-- **D7 split.** `NL_ε = L₁ + L₂` (definitional). -/
theorem NLeps_eq_L1_add_L2 (O : RegularizedOperators d M m W) (t : ℝ) (f : Xast d M) :
    NLeps O t f = L1 O t f + L2 O t f := rfl

/-! ## `ass:P00B-imported-estimates` -- the typed estimate bundle (A1-A4 + L8 inputs) -/

/-- **Imported assumption bundle** (`ass:P00B-imported-estimates`).

For a *fixed* `ε > 0`, `T < ∞`, budget `M`, Gevrey parameters `s ∈ (0,1]`, `r > 0`,
field-regularity order `N`, smoothing budget `m`, and field space `W = W^{N,∞}_{z,v}`,
this bundles the imported operators (via `extends RegularizedOperators`) together with
the estimates A1-A4, the physical recovery, `S_ε` self-adjointness on `L²`, the
equilibrium regularity, and (through the parameter `vDecayClass`) the `H-1` `v`-decay
class.

**All fields are hypotheses, never proof obligations**; the constants `CF`, `CS`, `CP`
are opaque and may depend on every indicated subscript but are **not uniform in `ε`**
(the bundle is stated for a fixed `ε`). The physical `L²` norm fed to A1/A2 is
`physRep ·`, the bundled recovery of `Q1-C`. -/
structure ImportedRegularizedEstimates (d M m N : ℕ) (ε s r T : ℝ)
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
    (vDecayClass : Prop)
    extends RegularizedOperators d M m W where
  /-- Gevrey regularity `r > 0`. Unused in Stage 7; carried so that the admissible range
  for the Stage-7.5 recovery (`DEC-7`) is on the record. -/
  hr : 0 < r
  /-- Gevrey order `s ∈ (0,1]`. Unused in Stage 7; see `hr`. -/
  hs : s ∈ Set.Ioc (0 : ℝ) 1
  /-- **(`Q1-C`) The physical recovery** `m(D)⁻¹`, as a **continuous linear** map
  `X_* → L²_{z,v}`. The source builds this concretely
  (`BoxTorusMixedL2Iso.physicalOf`, an unbundled function); Stage 7 assumes it and
  Stage 7.5 builds it (`DEC-7`). Bundling it as a CLM is what gives every downstream
  consumer its linearity and continuity for free. -/
  physRep : Xast d M →L[ℂ] H_phys d
  /-- **(`Q1-C`) Left base-norm domination** `‖physRep h‖ ≤ ‖A₀h‖`: the left inequality
  of `eq:P00B-base-domination`, which the source *proves* from `m ≥ 1` and Plancherel.
  Assumed here; see the module docstring and the `CarrierBridge` page. -/
  physRep_dominated : ∀ h : Xast d M, ‖physRep h‖ ≤ ‖Aalpha d M 0 h‖
  /-- Field constant `C^F_{ε,N,T}` (A1/A2); opaque, not uniform in `ε`. -/
  CF : ℝ
  /-- Smoothing constant `C^S_{ε,m,T}` (A3); opaque, not uniform in `ε`. -/
  CS : ℝ
  /-- Tame-product constant `C^P` (A4); opaque. -/
  CP : ℝ
  CF_nonneg : 0 ≤ CF
  CS_nonneg : 0 ≤ CS
  CP_nonneg : 0 ≤ CP
  /-- **(A1) Field bound.** `sup_{[0,T]} ‖𝓕_ε[f](t)‖_{W^{N,∞}} ≤ C^F ‖f‖_{L²}`, with
  `‖f‖_{L²} = ‖physRep f‖` the physical representative. (Realized in this repo by
  `FieldTrace.pullbackField_WNinf_bound`; imported, not reproved.) -/
  field_bound : ∀ (f : Xast d M) (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
    ‖Feps f t‖ ≤ CF * ‖physRep f‖
  /-- **(A2) Field difference bound.**
  `sup_{[0,T]} ‖𝓕_ε[f](t) - 𝓕_ε[g](t)‖_{W^{N,∞}} ≤ C^F ‖f - g‖_{L²}`. -/
  field_diff_bound : ∀ (f g : Xast d M) (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
    ‖Feps f t - Feps g t‖ ≤ CF * ‖physRep (f - g)‖
  /-- **(A3) Smoothing by `S_ε`.**
  `‖S_ε h‖_{X_*^{+m}} + ‖𝒟ₜ S_ε h‖_{X_*^{+m}} ≤ C^S ‖h‖_{X_*}`, uniformly in `t ∈ [0,T]`.

  After `P16a` G2 the second summand is the **`Pi` sup norm** `⨆_j ‖(𝒟ₜ S_ε h)_j‖_{X_*^{+m}}`
  of the `ℝ^d`-valued `𝒟ₜ S_ε h`; the source's display does not fix a norm on the vector
  index, and `C^S` is opaque, so the two readings differ by an absorbed constant. -/
  smoothing_bound : ∀ (h : Xast d M) (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
    ‖Seps h‖ + ‖Dt t (Seps h)‖ ≤ CS * ‖h‖
  /-- **(A4) Tame product.** `‖a·b‖_{X_*} ≤ C^P ‖a‖_{W^{N,∞}} ‖b‖_{X_*^{+m}}` for
  `a ∈ W = W^{N,∞}_{z,v}` (finitely many bounded derivatives) and `b ∈ (Fin d → X_*^{+m})`,
  the product being the dot product in the vector index (`P16a` G2). `‖b‖` is the `Pi` sup
  norm, so `C^P` absorbs the factor `d` from the contraction. -/
  tame_product : ∀ (a : W) (b : Fin d → Xast d (M + m)),
    ‖prodLow a b‖ ≤ CP * ‖a‖ * ‖b‖
  /-- **Budget embedding (D6).** `inclMm` is norm-nonincreasing: `‖h‖_{X_*} ≤ ‖h‖_{X_*^{+m}}`. -/
  inclMm_norm_le : ∀ (h : Xast d (M + m)), ‖inclMm h‖ ≤ ‖h‖
  /- ### Operator-structure enrichment B1-B4 (ADDITIVE)

  The bare operators of `RegularizedOperators` carry only the norm bounds A1-A4, which
  suffice to *define* `NL_ε` and to prove the L5 growth bound -- but **not** the
  Lipschitz or joint-continuity clauses. The following fields add the missing
  algebraic/topological structure **additively**: every norm-bound field above is
  unchanged, no constant is introduced, `ε`-non-uniformity is unchanged. Each enriched
  map is tied to its bare counterpart by a definitional `_eq`/`_affine` field, so the
  `NL_ε` definition (which consumes only `RegularizedOperators`) is untouched. -/
  /-- **(B1)** the tame product `a·b` realized as a bounded **bilinear** map
  `W → X_*^{+m} → X_*` (continuous-`ℂ`-linear in each slot). A4 (`tame_product`) is its
  operator bound; bilinearity yields the slot-wise *difference* bounds L5 needs. -/
  prodLowL : W →L[ℂ] ((Fin d → Xast d (M + m)) →L[ℂ] Xast d M)
  /-- `prodLow` is exactly the bounded bilinear map `prodLowL`. -/
  prodLow_eq : ∀ (a : W) (b : Fin d → Xast d (M + m)), prodLow a b = prodLowL a b
  /-- **(B2)** `S_ε : X_* → X_*^{+m}` realized as a bounded **linear** map. -/
  SepsL : Xast d M →L[ℂ] Xast d (M + m)
  /-- `Seps` is exactly the bounded linear map `SepsL`. -/
  Seps_eq : ∀ h : Xast d M, Seps h = SepsL h
  /-- **(B2)** the budget inclusion `ι_m : X_*^{+m} → X_*` (D6) as a bounded **linear** map. -/
  inclMmL : Xast d (M + m) →L[ℂ] Xast d M
  /-- `inclMm` is exactly the bounded linear map `inclMmL`. -/
  inclMm_eq : ∀ h : Xast d (M + m), inclMm h = inclMmL h
  /-- **(B4′)** `∇_v ∘ S_ε` as a bounded linear map `X_* → (Fin d → X_*^{+m})`.

  The **composite** is what is bounded. `∇_v` itself is unbounded on a weighted `L²`, so no
  term of this bundle can carry it, and the earlier `gradV : X_*^{+m} →L[ℂ] X_*^{+m}` was
  unsatisfiable by the real operator (`P16a` G1, register `DEC-P16-dt-bounded`). This is also
  why A3 bundles `‖S_ε h‖` and `‖𝒟ₜ S_ε h‖` jointly rather than separately. -/
  gradVSeps : Xast d M →L[ℂ] (Fin d → Xast d (M + m))
  /-- **(B4′)** `∇_z ∘ S_ε`, likewise. -/
  gradZSeps : Xast d M →L[ℂ] (Fin d → Xast d (M + m))
  /-- **(B2 + B4′)** `𝒟ₜ ∘ S_ε = ∇_v S_ε − t ∇_z S_ε`: linear in the datum through the two
  composite CLMs, and affine -- hence continuous -- in `t`. The real `t` acts through
  `(↑t : ℂ)`. **This is the only form L5 ever uses**: both consumer sites in
  `LocalLipschitz.lean` (the slot-2 difference of `L2_diff_norm_le_Xast`, and the joint
  continuity of `(t,f) ↦ Dt t (Seps f)`) go through `Dt` only at an argument of the form
  `Seps h`. -/
  Dt_Seps_affine : ∀ (t : ℝ) (h : Xast d M),
    Dt t (Seps h) = gradVSeps h - (t : ℂ) • gradZSeps h
  /-- **(B3′) Joint continuity of the vector field**, `Continuous (uncurry NL_ε)` --
  which is `prop:P00B-local-lipschitz`'s "Moreover `(t,f) ↦ NL_ε(t,f)` is continuous from
  `[0,T] × X_*` to `X_*`" clause, verbatim.

  Stated on `NL_ε` and **not** on `𝓕_ε`, because the `𝓕_ε` form is false. `P16a` gate 2
  (register `MATH-P16-feps-continuity`): the earlier enrichment asserted
  `Feps_continuous : ∀ f, Continuous (fun t => Feps f t)` and
  `Feps_jointContinuous : Continuous (uncurry Feps)`, both in the norm of `W`. At the honest
  field space -- `W^{N,∞}_{z,v}`, whose norm is a supremum over **all** `(z,v)` -- **no
  non-constant field satisfies either.** With `𝓕_ε[f](t)(z,v) = E(z+tv)`, fixing `t` and taking
  `h ≠ 0`, the map `(z,v) ↦ (z+tv, hv)` is a *bijection* of `ℝ^d × ℝ^d`, so already at `N = 0`

      ‖𝓕_ε[f](t+h) − 𝓕_ε[f](t)‖ = sup_{w,u} |E(w) − E(w+u)| = osc(E),

  independently of `h`: the difference is bounded *below* by the field's oscillation, so
  `t ↦ Feps f t` is nowhere continuous unless `Ŵ(k)ρ̂_ε(t,k) = 0` for all `k ≠ 0`. The only
  bundle satisfying the old fields was the degenerate `Feps := 0` one.

  `X_*` is an **integral** norm, where the same pointwise convergence gives continuity by
  dominated convergence -- which is why the source states the clause here and not on `𝓕_ε`.
  L5's `NLeps_jointContinuous` is now this field rather than a theorem; nothing else in the
  chain used the `𝓕_ε` form. -/
  NL_jointContinuous : Continuous (Function.uncurry (NLeps toRegularizedOperators))
  /-- The imported physical smoothing operator `S_ε` acting on `L²_{z,v} = H_phys d`
  (the carrier of the self-adjointness / L8 argument). -/
  SepsPhys : H_phys d → H_phys d
  /-- **`S_ε` self-adjointness on `L²`** (used in L8):
  `⟪S_ε u, v⟫ = ⟪u, S_ε v⟫`, `ℂ` inner product conjugate-linear in the first slot. -/
  Seps_selfAdjoint : ∀ u v : H_phys d,
    inner ℂ (SepsPhys u) v = inner ℂ u (SepsPhys v)
  /-- **(`H-1`) `v`-decay flux class** -- kept as an *explicit typed hypothesis*: a proof
  of the opaque decay proposition `vDecayClass`, consumed by L8, never derived. -/
  vDecay : vDecayClass
  /-- **Equilibrium regularity in `L²_v`.** `∇_v f⁰` realized as an `ℝ^d`-indexed family of
  `L²_{z,v}` elements. (Its `X_*^{+m}` membership is the carried
  `gradVf0 : Fin d → Xast d (M+m)` itself.)

  Carries the `Fin d` index for the same reason `gradVf0` does (`P16a` G2): the source's
  `∇_v f⁰` is `ℝ^d`-valued. Nothing in Stage 7 consumes this field, so re-typing it weakens
  no theorem; it makes the bundle strictly harder to instantiate. -/
  gradVf0_L2 : Fin d → H_phys d

/-- The `NL_ε` field attached to an estimate bundle (the operator part of `E`). -/
noncomputable def ImportedRegularizedEstimates.NL
    {ε s r T : ℝ} {vDecayClass : Prop}
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (t : ℝ) (f : Xast d M) : Xast d M :=
  NLeps E.toRegularizedOperators t f

/-- The bundle's `NL_ε` is `L₁ + L₂` (D7 split). -/
theorem ImportedRegularizedEstimates.NL_eq_L1_add_L2
    {ε s r T : ℝ} {vDecayClass : Prop}
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (t : ℝ) (f : Xast d M) :
    E.NL t f = L1 E.toRegularizedOperators t f + L2 E.toRegularizedOperators t f := rfl

/-- **L1 over the bundle** (`lem:P00B-base-domination`): the `CarrierBridge` statement
instantiated at the bundle's own recovery fields. This is the shape the Stage-7 sign-off
recorded for `Q1-C`. -/
theorem ImportedRegularizedEstimates.base_norm_domination
    {ε s r T : ℝ} {vDecayClass : Prop}
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) (h : Xast d M) :
    (‖E.physRep h‖ ≤ ‖Aalpha d M 0 h‖ ∧ ‖Aalpha d M 0 h‖ ≤ ‖h‖) ∧
      (‖h‖ = 0 → h = 0) :=
  ⟨⟨E.physRep_dominated h, norm_Aalpha_le d M (zero_mem_Aindex d M) h⟩,
    fun hz => norm_eq_zero.mp hz⟩

/-- The bundle's recovery is a contraction: `‖physRep h‖ ≤ ‖h‖`. The collapsed form of
`base_norm_domination`, and the one every A1/A2 bridge in `LocalLipschitz` uses. -/
theorem ImportedRegularizedEstimates.norm_physRep_le
    {ε s r T : ℝ} {vDecayClass : Prop}
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) (h : Xast d M) :
    ‖E.physRep h‖ ≤ ‖h‖ :=
  RegularizedVP.norm_physRep_le d M E.physRep E.physRep_dominated h

/-- The bundle's recovery has operator norm at most `1` -- the final clause of
`lem:P00B-base-domination`, statable because `Q1-C` bundles the recovery as a CLM. -/
theorem ImportedRegularizedEstimates.opNorm_physRep_le_one
    {ε s r T : ℝ} {vDecayClass : Prop}
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) :
    ‖E.physRep‖ ≤ 1 :=
  RegularizedVP.opNorm_physRep_le_one d M E.physRep E.physRep_dominated

end RegularizedVP
