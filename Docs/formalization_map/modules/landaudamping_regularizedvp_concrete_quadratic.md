---
module_path: LandauDamping/RegularizedVP/Concrete/Quadratic.lean
import_path: LandauDamping.RegularizedVP.Concrete.Quadratic
namespace: RegularizedVP
dependency_layer: Kinetic
status: partial
source: p00b-xast-continuation
alignment:
  - label: ass:P00B-imported-estimates
    declaration: quadraticBundle
    status: partial
    divergence: >
      A **term** of the assumption bundle with a genuine, injective `S_ε`, so `NL_ε` is
      the full `eq:reg-profile` right-hand side rather than its linear part. Three
      narrowings. (i) Budget `M = 0`, inherited from `Concrete/Smoothing.lean`: at
      `M ≥ 1` the carrier's polynomial velocity weight makes A3 depend on a
      velocity-fibre bridge absent from both repositories and from Mathlib
      (`MATH-P16-smoothing-xast`). At `M = 0` the weight is `P_0 ≡ 1`, so `X_*` is the
      unweighted `L²(𝕋^d × ℝ^d)` and the source's `def:P00-Xast`, which takes
      `M ≫ d`, is not instantiated at its intended parameters. (ii) `physRep` is the
      plain inclusion `A₀ : L²(P_M·μ) ↪ L²(μ)`, which at `M = 0` is an isometric
      identification, **not** the inverse Gevrey multiplier `m(D)⁻¹` the source builds;
      the Gevrey parameters `r`, `s` are carried by the bundle and are then genuinely
      unused. This is forced rather than convenient — with a nontrivial-multiplier
      `physRep` the landed `L2SkewBridgeData` asks for `m(D)⁻¹` to commute with
      multiplication by the field, which is false — see *Narrowing 2* below, `DEC-7`
      (reopened) and `MATH-P16-seps-smooth-lift`. (iii) The `v`-decay class is
      a parameter rather than instantiated at a proved proposition; `P16a` could
      instantiate it only because `S_ε = 0` there, and `Concrete/IBP.lean` shows it is
      not a necessary input for the integration by parts anyway.
  - label: eq:P00B-ODE
    declaration: quadraticOperators
    status: partial
    divergence: >
      The `D7` operator data for `∂ₜ f = NL_ε(t,f)` with every field a genuine object:
      `Seps` is the honest `S_ε`, `Dt` the honest shifted gradient on its range,
      `Feps` the honest field functional, `prodLow` the honest tame product. Budget
      `M = m = 0` as above. `Dt` is `∇_v − t∇_z` **only on the range of `S_ε`** and `0`
      off it — which is where the whole development evaluates it (`RegularizedVP/
      Field.lean`'s `Dt_Seps_affine` docstring), but is narrower than a shifted
      gradient defined on all of `X_*`; the honest operator is unbounded there
      (`DEC-P16-dt-bounded`).
  - label: eq:P00-continuation
    declaration: regularizedVP_quadratic_gwp
    source: p00-reg-vp-gwp
    status: partial
    divergence: >
      The P00 GWP headline for the **quadratic** equation — existence, maximality
      reaching the horizon, the finite-interval bound and uniqueness — at budget
      `M = 0` and the inclusion `physRep` above, and **conditional on the skew-bridge
      datum** `L2SkewBridgeData (2π)` at every interior time. Everything else in the
      chain is unconditional: the `L²` ceiling is derived from the bridge
      (`hL2ceil_of_skewBridge`, `DEC-8` closed) and the ODE theory is Stage 7's,
      unchanged. `Concrete/SkewBridge.lean` reduces that datum further, to the analytic
      inputs it genuinely rests on (`regularizedVP_quadratic_gwp_of_lift`); what stays
      open is `MATH-P16-seps-smooth-lift`. The additive form
      of the bound is the one `mr4_continuation_global` derives, not the source's
      `sup_{0≤t≤T}` display.
tags:
  - regularized-vp
  - imported-estimates
  - quadratic-term
  - smoothing-operator
  - shifted-gradient
  - gwp-headline
  - landau-damping
---

# The quadratic instance at budget `M = 0`

`P16a` landed `linearizedBundle`, a term of `ass:P00B-imported-estimates` with `S_ε := 0`, hence
with only the **linear** part of `eq:reg-profile` as its vector field. This module lands the
`S_ε ≠ 0` companion, and with it the GWP headline for the full equation, conditional on one datum.

## Main definitions

- `dtZero` — the bundle's `Dt` field: `𝒟ₜ` on the range of `S_ε`, `0` off it.
- `quadraticOperators` — the `D7` operator record, every field a genuine object.
- `quadraticBundle` — **the term of `ass:P00B-imported-estimates` with `S_ε ≠ 0`.**

## Main theorems

- `norm_Aalpha_zero_eq` — at `M = 0` the graph operator `A₀` is norm-preserving. This is what makes
  an isometric `physRep` compatible with `physRep_dominated`; the inequality is strict at every
  `M ≥ 1`.
- `norm_physicalOf_zero`, `physicalOf_zero_two_sided` — both inequalities of
  `eq:P00B-base-domination` collapse to equalities at this budget: the recovery of
  `Concrete/Recovery.lean` **is** `A₀`, and `A₀` is norm-preserving here.
- `physicalOf_zero_eq_xastZeroIso` — the recovery is the `M = 0` carrier ↔ physical
  identification, which is what transports `Concrete/Smoothing.lean`'s intertwining lemmas (all
  stated through `xastZeroIso`) to the bundle's `physRep`.
- `physicalOf_zero_SepsXast` — `A₀ ∘ S_ε = S_ε^{phys} ∘ A₀`. This is the only fact about the
  recovery that the skew bridge needs, and it is an identity.
- `Lp_two_ext_of_coeFn` — an `Lp` class is determined by its a.e. representative, over an arbitrary
  measure space (the general form of `Carrier/Graph.lean`'s `Lp_ext_of_coeFn`).
- `sepsDilSymbol_ne_zero`, `SepsPhysCLM_injective`, `SepsXast_injective`, `SepsXast_eq_zero_iff` —
  **`S_ε` is injective**, because the Gaussian symbol never vanishes.
- `dtZero_SepsXast`, `srcRealizes_dtZero`, `DtSepsXast_eq_sub` — `Dt` on the range of `S_ε` is
  `𝒟ₜ S_ε`, and its components realize the source-normalized symbols `i(η_j − t k_j)`. The second
  is the honesty certificate for `dtZero`: without it the definition would only be a name.
- `quadraticOperators_L1`, `quadraticOperators_L2` — the two summands unfolded. Contrast
  `P16a`'s `linearizedOperators_L2_eq_zero`.
- `quadraticOperators_NL_jointContinuous` — **B3′** for this instance.
- `quadraticBundle_Feps_apply`, `quadraticBundle_Seps_apply`, `quadraticBundle_physRep_apply` —
  three `rfl` lemmas pinning the bundle to the honest objects.
- `quadraticBundle_Seps_ne_zero`, `quadraticBundle_Seps_singleMode_ne_zero` — **`S_ε` is
  injective**, hence very far from `P16a`'s zero operator.
- `quadraticBundle_L2_ne_zero_of_prod_ne` — the reduction of `L₂ ≠ 0` to the concrete product.
- `regularizedVP_quadratic_gwp` — **the headline**.

## Narrowing 1: budget `M = 0`

`Concrete/Smoothing.lean` builds `S_ε` only at `M = 0`, and `MATH-P16-smoothing-xast` records why:
at `M ≥ 1` the content of A3 is `‖v^α S_ε x‖ ≲ ∑_{β≤α}‖v^β x‖`, and both routes to it need a
velocity-fibre bridge that is absent from both repositories *and* from Mathlib. At `M = 0` the
weight is trivial, the carrier **is** the unweighted mixed `L²`, and `S_ε` is a bounded Fourier
multiplier there.

## Narrowing 2: the physical recovery is the inclusion, not `m(D)⁻¹`

This is a finding about the landed interface, not a convenience, and it is the reason gate `G3`
was reverted from branch (P-B) to branch (P-A) on 2026-08-21. `L2SkewBridgeData` asks for

    descend u = S_ε (physRep (f t))                                        (hf_rep)
    physRep (L₂(t, f t)) = S_ε (descend (𝓕 · 𝒟ₜ u))                        (hL2_eq)

while `L₂(t, f t) = −S_ε(𝓕 · 𝒟ₜ S_ε (f t))` is built from the **carrier** element and `hf_rep`
pins `u` to the lift of `S_ε (physRep (f t))`. Being a Fourier multiplier, `m(D)⁻¹` commutes with
`S_ε` and with `𝒟ₜ` — but **not** with multiplication by the field `𝓕`, a function of `(z,v)`. The
two sides differ by the commutator `[m(D)⁻¹, 𝓕·]`. No choice of `F` repairs it (`F` is pinned
smooth, real and shifted-divergence-free), and routing the freedom through `descend` moves the same
obstruction into `htransport`, which — `hdivfree` making the lift integral vanish — then demands
`re ⟪S_ε m(D)⁻¹ f, m(D)⁻¹(𝓕 · 𝒟ₜ S_ε f)⟫ = 0`, not the skew cancellation.

`P16a`'s bundle inhabits the structure only because `S_ε = 0` makes both equations `0 = 0`, which
is why the mismatch was never exercised. The structure is coherent at an **isometric** `physRep`,
and at `M = 0` the plain inclusion is one (`norm_physicalOf_zero`,
`physicalOf_zero_eq_xastZeroIso`). The cost — the Gevrey recovery being **absent** from this
development, rather than merely trivial — is real, is recorded as `DEC-7` (reopened), and is why
this module does not claim the source's `X_*` at its intended parameters. It costs nothing this
repository proves elsewhere: the project's Gevrey-regularity propagation lives entirely in
`Gevrey/**`, which never mentions `Xast` or `physRep`.

## Non-vacuity: what is proved, and what is deliberately not claimed

`run_acceleration.md` §7's failure mode is a bundle every field of which is discharged and which
says nothing. Two facts are proved here:

- **`S_ε` is injective** (`quadraticBundle_Seps_ne_zero`), discharged at `P16a`'s landed
  single-mode carrier witness (`quadraticBundle_Seps_singleMode_ne_zero`). This is the sharp
  contrast with `linearizedBundle`, whose `Seps = 0` annihilates everything — and it is the precise
  sense in which this bundle solves the *quadratic* equation.
- **`L₂ ≠ 0` reduces to the concrete product** (`quadraticBundle_L2_ne_zero_of_prod_ne`), the
  analogue of `linearizedBundle_NL_ne_zero_of_prod_ne`.

`Feps ≠ 0` is proved one module downstream, in `Concrete/QuadraticNondegeneracy.lean`: with a
single `physRep` shared by both bundles, `Concrete/SingleMode.lean`'s witness chain applies
verbatim and the transfer is a wrapper. That closes half of `MATH-P16-quadratic-nondegeneracy`.

**`NL_ε ≠ 0` is still not claimed**, and it is genuinely harder here: `NL_ε = L₁ + L₂ ≠ 0` needs
more than either summand being nonzero, since cancellation between them is not excluded and
nothing in the development rules it out. `P16a` had no such issue because `L₂` vanished
identically there. That half of the entry stays open, deliberately unpriced.

## Downstream users

- `Concrete/QuadraticNondegeneracy.lean` — `Feps ≠ 0` at this bundle.
- `Concrete/SkewBridge.lean` — the skew-bridge datum for this bundle, and the headline over the
  analytic inputs.
- `P16c` (the `GlobalData`/`ScatteringData` wiring) is the intended consumer of the headline.

## Compatibility notes

- Repeats `Concrete/Smoothing.lean`'s `attribute [-instance] SetLike.GradeZero.inst*` erasure.
  Attribute removal is not exported, so a module working at literal budget `M = 0` has to redo it;
  without it every `SMul ℂ`/`Module ℂ`/`Norm`/`ZeroHomClass` synthesis on `↥(Xast d 0)` opens a
  ~100-candidate `SetLike ?σ _` search and exceeds `synthInstance.maxHeartbeats`. Raising the
  budget also works, at roughly ten seconds per declaration.
- `quadraticOperators_NL_jointContinuous` keeps `L₁ + L₂` unexpanded in its recombination step.
  `L₂`'s codomain is `X_*` while the inner `S_ε` lands in `X_*^{+0}`; the two are `rfl`-equal but a
  bare `+` between them does not elaborate. That is blueprint risk `R5`, and it is why no proof
  here transports along `Nat.add_zero`.
- `CS` is the existential witness of `norm_DtSepsXast_le` rather than the explicit
  `smoothingConst d ε T`, matching the `linearizedCF` idiom. The witness *is* `smoothingConst`;
  the bundle carries it opaquely, as the source's `C^S` is opaque.
- Reuses `linearizedCF` and its two bound lemmas unchanged: they are stated over an arbitrary
  `physRep`, so the inclusion needs no new field estimate.
- **Signature change at the `G3` reversal (2026-08-21).** `physRepZero` and its four lemmas
  (`physRepZero_apply`, `norm_physRepZero`, `physRepZero_dominated`, `physRepZero_two_sided`) are
  gone: with `physicalOf` reverted to the plain inclusion there is no second recovery to define,
  and the bundle's `physRep` is `physicalOf d 0`, like the linearized bundle's. `xastZeroIso`
  itself stays — `Concrete/Smoothing.lean` builds `S_ε` through it — and
  `physicalOf_zero_eq_xastZeroIso` is the bridge between the two spellings.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `MATH-P16-seps-smooth-lift` — the skew-bridge datum — is the one hypothesis of the headline.
  Its *second* obstruction (the non-commutation of *Narrowing 2*) is resolved by the `G3`
  reversal, and `Concrete/SkewBridge.lean` builds the datum from the analytic inputs; what remains
  is the smooth-lift difficulty the entry was originally about.
- `MATH-P16-smoothing-xast` — the general-`M` smoothing bound, hence a general-`M` bundle.
- `MATH-P16-quadratic-nondegeneracy` — narrowed: `Feps ≠ 0` is closed in
  `Concrete/QuadraticNondegeneracy.lean`; `NL_ε ≠ 0` stays open.
