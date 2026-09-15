---
module_path: LandauDamping/RegularizedVP/LocalLipschitz.lean
import_path: LandauDamping.RegularizedVP.LocalLipschitz
namespace: RegularizedVP
dependency_layer: Kinetic
status: partial
source: p00b-xast-continuation
alignment:
  - label: prop:P00B-local-lipschitz
    declaration: regularizedNL_locallyLipschitz
    status: partial
    divergence: >
      Conditional on the assumed bundle `E` (`ass:P00B-imported-estimates`), which
      Stage 7 never instantiates -- so the proposition is proved *from* A1-A4 plus
      the B1-B4 enrichment rather than from the paper's stated hypotheses alone.
      Two places where the Lean is *stronger* than the display. The continuity
      clause is proved on all of `ℝ × X_*`, where the paper claims it on
      `[0,T] × X_*`. And the constant is explicit,
      `L = C^P·C^F·(‖∇_v f⁰‖ + 2(C^S)²)·(1+R)`, where the paper only asserts a
      finite `L_{ε,T,R}` depending on `ε,T,R,M,s_*,r_*,f⁰`; the factor `2` on the
      `(C^S)²` summand is the honest cost of the `(I)+(II)` triangle split and is
      recorded rather than absorbed silently. Stated in the project's
      uniform-by-type shape `∃ L, 0 ≤ L ∧ ∀ t f g, …`, matching the paper's "there
      is a finite constant ... such that for all `t`, `f`, `g`".
  - label: eq:P00B-NL-local-bound
    declaration: NLeps_growth_bound
    status: partial
    divergence: >
      Bundle-conditional as above. The paper's opaque `L_{ε,T,R}` is instantiated to
      the explicit `C^P·C^F·(‖∇_v f⁰‖ + (C^S)²)·(1+R)`, which is a strengthening;
      the ball hypothesis `‖f‖ ≤ R` is used exactly once, to downgrade `‖f‖²` to
      `R‖f‖` in the `L₂` step.
  - label: eq:P00B-NL-local-lip
    declaration: regularizedNL_locallyLipschitz
    status: partial
    divergence: >
      Bundle-conditional as above; the Lipschitz clause of the assembly, with the
      same explicit constant. Its two halves are `L1_diff_norm_le_Xast` (no ball
      restriction needed, since `∇_v f⁰` is a fixed datum) and
      `L2_diff_norm_le_Xast` (constant `2·C^P·C^F·(C^S)²·R`).
tags:
  - regularized-vp
  - local-lipschitz
  - growth-bound
  - joint-continuity
  - tame-product
  - bundle-conditional
  - landau-damping
---

# L5 — local Lipschitz, growth and joint continuity of `NL_ε`

`prop:P00B-local-lipschitz` and its two displays. Second half of Stage 7 slice 3, and the
input the Picard–Lindelöf step of slice 4 consumes.

## Main theorems

- `Feps_norm_le_Xast` — **A1 physical→carrier bridge**: `‖𝓕_ε[f](t)‖ ≤ C^F ‖f‖_{X_*}` on
  `[0,T]`. A1 bounds the field by the *physical* norm; composing with the contraction
  `‖physRep f‖ ≤ ‖f‖` and `CF_nonneg` converts it to the carrier norm.
- `Feps_diff_norm_le_Xast` — the same for A2, at `f - g`.
- `NLeps_growth_bound` — **`eq:P00B-NL-local-bound`**:
  `‖NL_ε(t,f)‖ ≤ C^P·C^F·(‖∇_v f⁰‖ + (C^S)²)·(1+R)·(1+‖f‖)` on `[0,T] × ball_R`. `L₁` by
  A4 + the A1 bridge; `L₂` by D6 + A3 twice + A4 + the A1 bridge, then `‖f‖² ≤ R‖f‖`.
  Uses A1–A4 and D6 only — no B-enrichment.
- `L1_diff_norm_le_Xast` — Lipschitz for `L₁`, constant `C^P·C^F·‖∇_v f⁰‖`, **no ball
  restriction**: B1 collapses the difference to one bilinear evaluation at the field
  difference, then A4 and the A2 bridge.
- `L2_diff_norm_le_Xast` — Lipschitz for `L₂` on the ball, constant
  `2·C^P·C^F·(C^S)²·R`. B2 pulls the difference through the outer `ι_m ∘ S_ε`; B1 splits
  the tame product as `(I) + (II)`; slot bounds come from A4 + the two bridges + A3, with
  the slot-2 difference identified as `𝒟ₜ S_ε(f − g)` by B4′ linearity — after `P16a`'s repair
  G1 this comes from `Dt_Seps_affine` and the composite CLMs `gradVSeps`/`gradZSeps`, which is
  *shorter* than the old route because `SepsL` drops out of the composition entirely.
- `NLeps_jointContinuous` — `Continuous (uncurry NL_ε)` on all of `ℝ × X_*`, from B1–B4′:
  the field is jointly continuous by B3, the slot-2 map is continuous because the **composites**
  `∇_v S_ε`, `∇_z S_ε` are CLMs out of `X_*` and `t ↦ (↑t : ℂ)` is continuous, and the bilinear
  `prodLowL` is jointly continuous. **Its B3 input is not satisfiable by a non-constant concrete
  field** — see register entry `MATH-P16-feps-continuity` and
  `RegularizedVP/Concrete/Field.lean`. That does not affect this theorem, which is stated over an
  arbitrary bundle; it affects what can instantiate the bundle.
- `regularizedNL_locallyLipschitz` — **the L5 deliverable** (`prop:P00B-local-lipschitz`):
  growth ∧ Lipschitz on `[0,T] × ball_R` with a single witness `L`, together with joint
  continuity.

## Mathematical role

The hypothesis of Picard–Lindelöf. Slice 4 feeds `regularizedNL_locallyLipschitz` to
`IsPicardLindelof` to get local existence, and the growth clause is what the continuation
criterion of slice 6 turns into globality.

## Constants, honestly

The witness is `L := C·(1+R)` with `C := C^P·C^F·(‖∇_v f⁰‖ + 2·(C^S)²)`. The `2` is
forced by the `(I)+(II)` triangle inequality in the `L₂`-Lipschitz step, so
`L2_diff_norm_le_Xast` carries `2·C^P·C^F·(C^S)²·R` rather than the nominal
`C^P·C^F·(C^S)²·R`. Rather than hiding it, the factor is stated in that lemma and absorbed
in the assembly, where the absorption inequality is *proved* (`hCge`, `hcoef`) rather than
asserted. Because `L` is existentially quantified the theorem interface is unaffected.

Every constant is opaque and **not uniform in `ε`** — the bundle is fixed at one `ε`, and
no statement here claims otherwise. All bounds are uniform in `t ∈ [0,T]`. The quantifier
shape is the project's required `∃ L, 0 ≤ L ∧ ∀ t f g, …`, never `∀ t f g, ∃ L`.

## Where the Lean is stronger than the paper

- **Continuity domain.** The paper asserts continuity of `(t,f) ↦ NL_ε(t,f)` on
  `[0,T] × X_*`; the Lean proves it on `ℝ × X_*`. Nothing in the proof sees `T`: the
  affine `t`-dependence of `𝒟ₜ` and the joint continuity of `𝓕_ε` are global.
- **Explicit constants.** The paper's `L_{ε,T,R}` is existential; here it is a named
  expression in the bundle's constants, which is what makes the slice-6 `hL2ceil`
  discharge possible.

## Downstream users

`LocalExistence.lean` (slice 4) consumes `regularizedNL_locallyLipschitz` whole;
`EnergyEstimates.lean` (slice 5) and the capstone (slice 6) consume the growth bound and
the two bridges.

## Compatibility notes

- Imports `LandauDamping.RegularizedVP.Field` only. Like `Field.lean`, it does **not**
  touch `Base/FieldTrace`: the field space is abstract.
- **Verbatim port** of `PDE/Kinetic/RegularizedVP/LocalLipschitz.lean` at TestProject tag
  `phase4-reference` (`d806e17`), Mathlib `5e932f97dd` (v4.29.1) — statements and proof
  structure unchanged. Two mechanical differences, both from `Q1-C`: the physical norm is
  `‖E.physRep ·‖` rather than `‖BoxTorusMixedL2Iso.physicalOf d M r s E.hr E.hs ·‖`, and
  the two bridges are two lines shorter because the collapsed contraction bound
  `ImportedRegularizedEstimates.norm_physRep_le` is available where the source chains the
  two halves of `base_norm_domination` by hand.
- The source's milestone tags (`M007.a`–`M007.f`) are dropped from the section headers in
  favour of what each section proves; the declaration names are unchanged, so every
  cross-reference from the source still resolves by name.
- **Two raised `maxHeartbeats`** (1000000 and 800000), both inherited from the source and
  both now carrying the justification comment this repo's style linter requires: the
  `Lp`-instance unification on `Xast d M` / `Xast d (M+m)` is heavy, and the assembly adds
  two `nlinarith` calls over products of five opaque nonnegative reals.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- All three rows stay `partial` while the bundle is assumed; see the `Field.lean` page.
  They are not deferral-register entries, because the bundle being hypothesis is scope,
  not a postponed decision.
