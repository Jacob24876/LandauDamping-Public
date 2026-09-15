---
module_path: LandauDamping/RegularizedVP/Field.lean
import_path: LandauDamping.RegularizedVP.Field
namespace: RegularizedVP
dependency_layer: Kinetic
status: partial
source: p00b-xast-continuation
alignment:
  - label: eq:P00B-NL-def
    declaration: NLeps
    status: proved
    divergence: >
      Transcribes the display, with the budget bookkeeping made explicit: the
      source writes `S_ε(𝓕_ε[f](t)·𝒟ₜ S_ε f)` as if it were `X_*`-valued, whereas
      `S_ε : X_* → X_*^{+m}` raises the budget, so the Lean inserts the D6
      inclusion `inclMm` to land back in `X_*`. The two agree wherever the source's
      expression type-checks; the inclusion is norm-nonincreasing
      (`inclMm_norm_le`), so no estimate changes.
  - label: ass:P00B-imported-estimates
    declaration: ImportedRegularizedEstimates
    status: partial
    divergence: >
      The entire A1-A4 bundle is a hypothesis and is never discharged in Stage 7:
      instantiating it needs the P03 → `X_*` Gevrey-product bridge, which is
      frontier work by the source's own reckoning. This matches the source's
      design (its Assumption is explicitly "imported ... treated as hypotheses
      here, not reproved"), so the `partial` records a genuine gap in the
      development rather than a divergence from the paper. Three structural
      differences beyond that. The bundle carries the physical recovery as the
      fields `physRep` / `physRep_dominated` (`Q1-C`), which the source's
      Assumption does not mention at all -- it is content the migration adds as
      hypothesis where the migration source proves it. It also carries the
      additive operator-structure enrichment B1-B4′ (the tame product as a bounded
      bilinear map, `S_ε`/`ι_m` as CLMs, the **composites** `∇_v S_ε`/`∇_z S_ε` as
      CLMs with `𝒟ₜ ∘ S_ε` affine in `t`, joint continuity of `𝓕_ε`), which the
      paper leaves implicit and which the
      Lipschitz and continuity clauses of L5 genuinely need; no norm-bound field is
      weakened and no constant is added by them. And `W^{N,∞}_{z,v}` is modeled as
      an abstract normed `ℂ`-space `W` rather than as a concrete Sobolev space,
      since only its norm is ever used.
      Two further differences introduced by `P16a`'s repairs G1 and G2, both
      recorded in the module docstring and in the register
      (`DEC-P16-dt-bounded`, `DEC-P16-vector-index`). (G1) The earlier enrichment
      asserted `∇_v`, `∇_z` as bounded operators on `X_*^{+m}`, which is
      **unsatisfiable** -- they are unbounded on a weighted `L²`, so no term of the
      bundle could carry the honest `𝒟ₜ` and the only instances were `Dt := 0`
      ones. Only the composite `𝒟ₜ ∘ S_ε` is bounded, which is why A3 bundles its
      two halves jointly, so the fields are now `gradVSeps`, `gradZSeps` and
      `Dt_Seps_affine`. (G2) `Dt`, `prodLow`'s second slot and `gradVf0` now carry
      the `Fin d` vector index the source has and this development had erased: in
      the source `∇_v f⁰` and `𝒟ₜ S_ε f_ε` are `ℝ^d`-valued and the field
      contraction of `eq:reg-profile` is a dot product, so without the index no
      concrete `prodLow` could realize `∑_j 𝓕_j ∂_{v_j} f⁰`. `Fin d → Xast` takes
      the `Pi` **sup** norm, so A3's `‖𝒟ₜ S_ε h‖` reads `⨆_j ‖·‖` and A4's `‖b‖`
      likewise; the source's displays fix no norm on the vector index and `C^S`,
      `C^P` are opaque and non-uniform in `ε`, so no estimate is weakened.
  - label: def:P00-field
    source: p00-reg-vp-gwp
    status: not-formalized
    divergence: >
      P00's definition of the regularized density and field -- the `v`-average of
      `J_ε f_ε` read along the characteristic shift, whose Fourier coefficients are
      the trace `ρ̂_ε(t,k) = Ĵ_ε f_ε,k(t,kt)`, and the field built from it through
      `Ŵ`. **Not constructed here.** Stage 7 carries the field as the opaque datum
      `RegularizedOperators.Feps : Xast d M → ℝ → W`, with only its bounds (A1/A2)
      and joint continuity assumed; nothing in the stage forms the trace, the
      average, or the potential convolution. The construction and the trace identity
      are P02/Stage-6 content, deferred under `DEC-1`, so this label becomes
      claimable only when that stage runs. The quantitative consequence P00 draws
      from the definition, `lem:P00-field-bound`, *is* claimed -- on the
      `ProfileGWP/Surfaces` page, as a wrapper over the assumed bound. Added at the
      stage close, when a label sweep against the packet found it unclaimed.
  - label: ass:P00-potential
    source: p00-reg-vp-gwp
    status: not-formalized
    divergence: >
      P00's standing assumption on the interaction potential
      (`|Ŵ(k)| ≤ C_W|k|^{-1-γ_W}`) and on the equilibrium `f⁰` (smooth, Gevrey-`s_*`,
      all needed velocity moments). **Nowhere stated in Lean**, and deliberately so:
      it is upstream of the bundle. The potential enters Stage 7 only through the
      imported field `Feps`, whose bounds A1/A2 are hypotheses of
      `ImportedRegularizedEstimates`, and the equilibrium only through the datum
      `gradVf0 : Fin d → Xast d (M+m)` plus `gradVf0_L2`. So every consequence the
      assumption has for this stage is already carried as a hypothesis, and stating
      the decay estimate itself would add a hypothesis no declaration consumes.
      Added at the stage close, when a label sweep against the packet found it the
      one *planned* row (blueprint §4 lists the two assumption labels) with no entry.
      It becomes formalizable content only when the bundle is instantiated, which is
      frontier work.
tags:
  - regularized-vp
  - vector-field
  - imported-estimates
  - hypothesis-bundle
  - tame-product
  - physical-recovery
  - landau-damping
---

# The regularized vector field `NL_ε`, and the imported-estimate bundle

D7 (`eq:P00B-NL-def`) and `ass:P00B-imported-estimates`. First half of Stage 7 slice 3.

## Main definitions

- `RegularizedOperators` — the **operator data** needed to *define* `NL_ε`: the field
  `Feps`, the smoothing `Seps : X_* → X_*^{+m}`, the budget inclusion `inclMm`, the
  shifted gradient `Dt` (`ℝ^d`-valued), the tame product `prodLow` (contracting the vector
  index), and the equilibrium datum `gradVf0 : Fin d → Xast d (M+m)`.
  Pure data, no proof obligations — so `NL_ε` depends on no estimate. The three
  vector-indexed typings are `P16a`'s repair G2; `L1`, `L2` and `NLeps` are unchanged **as
  terms**, because both slots of the product moved in lockstep.
- `L1`, `L2` — the two halves `L₁(t,f) = -𝓕_ε[f](t)·∇_v f⁰` and
  `L₂(t,f) = -ι_m(S_ε(𝓕_ε[f](t)·𝒟ₜ S_ε f))`.
- `NLeps` — **the regularized vector field** (`eq:P00B-NL-def`), `L₁ + L₂`.
- `ImportedRegularizedEstimates` — **the assumption bundle**
  (`ass:P00B-imported-estimates`), extending `RegularizedOperators` with the constants
  `CF`/`CS`/`CP` and their nonnegativity, A1-A4 (`field_bound`, `field_diff_bound`,
  `smoothing_bound`, `tame_product`), the D6 embedding `inclMm_norm_le`, the physical
  recovery `physRep`/`physRep_dominated` (`Q1-C`), the B1-B4′ enrichment (`prodLowL`,
  `SepsL`, `inclMmL`, and — after `P16a` G1 — the composites `gradVSeps`, `gradZSeps` with
  `Dt_Seps_affine`), `S_ε` self-adjointness on `L²`, the `v`-decay class, and the equilibrium
  `L²` datum `gradVf0_L2 : Fin d → H_phys d`.
- `ImportedRegularizedEstimates.NL` — the bundle's own `NL_ε`.

## Main theorems

- `NLeps_eq_L1_add_L2`, `ImportedRegularizedEstimates.NL_eq_L1_add_L2` — the D7 split,
  definitional. Every later estimate goes through one of these.
- `ImportedRegularizedEstimates.base_norm_domination` — **L1 over the bundle**: the
  `CarrierBridge` statement instantiated at the bundle's own recovery fields. This is
  literally the shape the Stage-7 sign-off recorded for `Q1-C`.
- `ImportedRegularizedEstimates.norm_physRep_le` — the collapsed contraction bound
  `‖physRep h‖ ≤ ‖h‖`, which is what the A1/A2 bridges of `LocalLipschitz` consume.
- `ImportedRegularizedEstimates.opNorm_physRep_le_one` — `‖physRep‖ ≤ 1`, the final
  clause of `lem:P00B-base-domination` at bundle level.

## Mathematical role

Fixes the object the whole continuation argument is about, and fixes exactly what is
assumed about it. Everything from here to the GWP headline is stated *conditionally on a
bundle* `E`, and nothing in Stage 7 constructs one — so every Stage-7 headline is
bundle-conditional, deliberately and visibly.

## Why `status: partial` rather than `production`

The blueprint's §4 rule for this block: **do not copy `status: production` across**, because
this is where the undischarged hypotheses live. `ImportedRegularizedEstimates` is a
structure whose every field is an assumption and which Stage 7 never instantiates. The
Lean is complete and `sorry`-free, but the module's mathematical content is conditional,
and `partial` is the honest page status for that. (Slice 1 is `production`: the carrier is
constructed and assumes nothing. **Slice 2 is not** — corrected at the stage close, having
read `production` in between. `CarrierBridge`'s three theorems all take `physRep` and
`hdom` as arguments, so they are conditional in exactly this sense; the criterion applies
to it too, and its page now says so.)

## The physical recovery as a field (`Q1-C`)

The source's bundle feeds A1/A2 the physical `L²` norm through the concrete
`BoxTorusMixedL2Iso.physicalOf d M r s hr hs ·` — an unbundled function built from a mixed
Fourier multiplier calculus. Stage 7 replaces it with `physRep : Xast d M →L[ℂ] H_phys d`
plus `physRep_dominated`. The `→L[ℂ]` is the whole point of the trade: it is *stronger*
than a bare function, and it hands every downstream consumer linearity and continuity, which
is what discharges `hGderiv` (slice 5) and `hL2ceil` (slice 6). The cost is recorded on the
`CarrierBridge` page and in the `ass:P00B-imported-estimates` divergence above: the
migration assumes what the migration *source* proves. Stage 7.5 (`DEC-7`) builds it.

`hr` and `hs` are **kept** although nothing in Stage 7 uses them. They record the
admissible Gevrey range the Stage-7.5 recovery must be built for, so dropping them would
lose the information that `physRep` is the recovery at a specific `(r,s)` rather than an
arbitrary contraction. Keeping them makes the bundle strictly *harder* to instantiate, so
no theorem is weakened.

## Labels deliberately not claimed

- `eq:P00B-ODE` — the Cauchy problem `∂ₜf = NL_ε(t,f)`, `f(0) = f_{ε,in}`. Not formed
  here; it is `AbstractODE.IsSolutionOn` in `LocalExistence.lean` (slice 4), which is
  where the row is claimed.
- The four displays inside `ass:P00B-imported-estimates` (field bound, field difference,
  smoothing, tame product) carry no `\label` of their own — they are enumerate items — so
  there is nothing to cite per item. The single `ass:` row covers them.

## Downstream users

`LocalLipschitz.lean` (the rest of slice 3) and every module after it. `NLeps`,
`ImportedRegularizedEstimates` and `NL_eq_L1_add_L2` appear in every subsequent Stage-7
statement.

## Compatibility notes

- Imports `LandauDamping.RegularizedVP.CarrierBridge` only.
- **`W^{N,∞}_{z,v}` is abstract.** The field space is a bare
  `[NormedAddCommGroup W] [NormedSpace ℂ W]`; only its norm is used. So this module does
  **not** consume `LandauDamping.Base.FieldTrace`, contrary to the blueprint's
  description of slice 3 as "the first slice that consumes `Base/FieldTrace` (via A1's
  `W^{N,∞}` space)". A1's realizer `FieldTrace.pullbackField_WNinf_bound` is referenced
  in prose, as documentation of what would discharge the field, and is never applied.
  Verified from the source's own import block, which lists only the carrier and the
  physical-recovery module. The first Stage-7 module that really imports the field-trace
  layer is `SkewCancellation` (slice 5, via `FieldTrace/Defs`), and the capstone in
  slice 6 (via `FieldBound` and `PullbackField`).
- `BoxTorusMixedL2Iso.H_phys d` is `H_phys d` from `CarrierBridge`; the concrete
  `physicalOf` and the `hr`/`hs` argument positions it needed are gone (`Q1-C`).
- Otherwise a **verbatim port** of `PDE/Kinetic/RegularizedVP/RegularizedField.lean` at
  TestProject tag `phase4-reference` (`d806e17`), Mathlib `5e932f97dd` (v4.29.1). Field
  order, field names, docstrings and the two `rfl` split lemmas are unchanged.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `ass:P00B-imported-estimates` stays `partial` for the whole of Stage 7 by design. It
  is not registered as a deferral because it is not a postponed decision: the staging
  plan lists instantiating the bundle as out of scope, and the P03 → `X_*` bridge it
  needs is on the unformalized frontier.
- `DEC-7` (Stage 7.5) discharges `physRep`/`physRep_dominated`.
