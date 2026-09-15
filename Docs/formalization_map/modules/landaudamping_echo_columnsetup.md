---
module_path: LandauDamping/Echo/ColumnSetup.lean
import_path: LandauDamping.Echo.ColumnSetup
namespace: LandauDamping.Echo
dependency_layer: HarmonicAnalysis
status: production
source: p06pre-b-echo-resonance-sum
alignment:
  - label: lem:preb-subadd
    declaration: echo_col_exp_split
    status: proved
  - label: lem:pre-b-ortho
    declaration: mixedNorm_sq_affine
    status: proved
tags:
  - echo-resonance
  - schur-test
  - gevrey
  - gram-determinant
  - landau-damping
---

# Column far-tail setup and Gram geometry (M011.g, M011.b, M005.l)

Sixth submodule (in dependency order) of the ten-way split of the former
single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean` (9,020 lines, 261
declarations; **mechanical move only**, no statement or proof text altered).
Sets up the column far-tail (`[2τ,∞)`) infrastructure — the gain-**retaining**
column majorant and its `∫⁻` bridge, the off-resonant drift lower bounds, and
the Gram-determinant affine geometry with its master identity — that the
corrected resonant-column work downstream (`GainDecay`, `WindowIntegral`,
`ColumnResonant`, `ColumnWindowSplit`) builds on. There is no single named
capstone deliverable in this module; the column mass deliverable itself is
assembled later, in `WindowIntegral.lean`.

## Main definitions

- `echoColMajorantG` — the per-`(τ,ℓ,k)` **gain-retaining column majorant** of the concrete kernel, as a function of the output time `t`: `(|k|/|ℓ|) · ⟨t⟩^b · (t−τ) · exp(-(c·λ_∞)·⟨k−ℓ, kt−ℓτ⟩ˢ) · exp((λ(t)−λ(τ))·⟨k, kt⟩ˢ)`.
- `gramDet` — **Gram determinant / squared perpendicular area (M005.l).** `gramDet k ℓ = |k|²·|ℓ|² − ⟨k,ℓ⟩² = |k|²·|ℓ_⊥|²`.

## Main theorems

- `echoColMajorantG_nonneg` — the gain-retaining column majorant is nonnegative on the support `τ ≤ t`.
- `Sch_le_echoColMajorantG` — **(Gain-retaining column majorant, M011.g, human decision A.)** on the support `0 ≤ τ ≤ t` the concrete kernel is dominated by `echoColMajorantG`; unlike the superseded gain-dropped majorant (whose far-tail integral blows up `~ τ^{b+1}` at the in-tail resonance dip), the gain factor is **kept verbatim** because its `τ`-decay is what controls the blow-up.
- `kernelE_colG_setLIntegral_le_ofReal` — **(∫⁻ bridge, column far tail, gain-retaining.)** the `ℝ≥0∞ ↔ ℝ` seam for the column: the far-tail `lintegral` (in the output time `t` over `[2τ,∞)`) of the concrete kernel is bounded by `ofReal` of the ordinary integral of `echoColMajorantG`, given integrability of the majorant on the unbounded window as a hypothesis (discharged downstream, M011.j).
- `echo_col_exp_split` — **`lemma_004` for the column (exp split, G2, load-bearing).** for `0 ≤ s`, `0 ≤ β`, the Gevrey factor at the joint mixed bracket splits into the product of a `t`-independent `k`-decay factor `exp(-(β/2)|k−ℓ|ˢ)` and a `t`-decay drift factor `exp(-(β/2)|kt−ℓτ|ˢ)`.
- `echo_col_drift_reverse` — **`lemma_003` reverse-triangle drift lower bound (G1, affine speed `|k|`).** for `0 ≤ t`, `0 ≤ τ`, `t·|k| − τ·|ℓ| ≤ |kt − ℓτ|` — the change-of-variables spine of the far-tail tail integral.
- `echo_col_drift_lower_far` — **`lemma_003` far-tail drift lower bound (G1, `|k−ℓ|`-offset form).** the `drift_triangle_lower` bound re-exposed on the column far tail `2τ ≤ t`: `(t−τ)·|k| − τ·|k−ℓ| ≤ |kt − ℓτ|`.
- `resCol_drift_wing_ge` — **`lemma_003` resonant drift-wing lower bound (M005.h).** for `0 ≤ t`, `0 ≤ τ`, the drift is bounded below by the affine "wing" around the resonance dip `t₀ = τ|ℓ|/|k|`: `|k|·|t − t₀| ≤ |kt − ℓτ|`.
- `rmag_sq` — `rmag v ^ 2 = ∑ᵢ vᵢ²`, a convenience unfolding used throughout the affine geometry.
- `gramDet_nonneg` — `gramDet` is nonnegative, via the Cauchy–Schwarz inequality for finite sums.
- `gramDet_int_dichotomy` — **Integrality dichotomy (M005.l).** `gramDet` is the cast of a nonnegative integer, so it is either `0` or `≥ 1`, turning the `ℓ∥k`/`ℓ∦k` case split into a decidable `by_cases`.
- `mixedNorm_sq_affine` — **Affine master identity (M005.l, keystone).** `|k|²·|kt − ℓτ|² = (|k|²·t − τ⟨k,ℓ⟩)² + τ²·gramDet k ℓ`.
- `resCol_mixedNorm_sq_perp_floor` — **Perpendicular floor (M005.l).** dropping the affine square term in the master identity: `τ²·gramDet k ℓ ≤ |k|²·|kt − ℓτ|²`, exposing the perpendicular velocity content `τ²·|ℓ_⊥|²`.
- `resCol_parallel_reduction` — **Exact parallel reduction (M005.l).** when `gramDet k ℓ = 0` (the `ℓ∥k` case) the master identity collapses to the drift being exactly the affine wing about the minimizer `t₁ = τ⟨k,ℓ⟩/|k|²`.

## Mathematical role

Supplies the column-side geometric infrastructure the corrected resonant
column work needs: the gain-retaining majorant `echoColMajorantG` (whose gain
factor is deliberately *not* dropped, unlike the row-side small-time fallback,
because dropping it here makes the far-tail integral blow up at the in-tail
resonance dip), the drift/exponential-split lemmas that feed the `k`-sum and
`t`-tail integral separately, and the Gram-determinant identity that
decomposes the drift into parallel + perpendicular contributions for the
`ℓ∥k`/`ℓ∦k` case split used by the corrected `[τ,2τ]` resonant column
estimate.

## Downstream users

`GainDecay` (the `τ`-decay engine built on `echoColMajorantG`), `WindowIntegral`
(the far-tail integral bound and the `echo_col_bound` deliverable), and
`ColumnResonant`/`ColumnWindowSplit` (the corrected `[τ,2τ]` resonant column,
which reuses the drift/Gram geometry from this module).

## Compatibility notes

Imports `LandauDamping.Echo.Row`. As in `Echo/Row.lean`, the drift vector
`kt − ℓτ = modeVel t k - modeVel τ ℓ` and the gain bracket's argument live in
`EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than the source's
sup-normed `PDEGeometry.X d = Fin d → ℝ`. Statements are verbatim modulo that
re-typing; the only re-typed *signature* is the convenience unfolding
`rmag_sq`, whose argument moves from `Fin d → ℝ` to `EuclideanSpace ℝ (Fin d)`
(the space `rmag` is defined on) — its proof now goes through
`EuclideanSpace.norm_eq` instead of unfolding a bare `Real.sqrt (∑ …)`. The two
other proof-step differences are the coordinate readings `kvec k i = (k.val i
: ℝ)` and `(modeVel t k - modeVel τ ℓ) i = t·kᵢ − τ·ℓᵢ`, which the source got
from `simp only [kvec]` / `simp only [modeVel, Pi.sub_apply]` and which here
route through `CylinderFourier.latticeToEuclidean_apply` plus the `WithLp`
`ofLp` congruences. No numeric constants diverge from the pre-migration source
in this file.

This is a **verbatim port** of
`PDE/HarmonicAnalysis/EchoResonanceSum/ColumnSetup.lean` at TestProject tag
`phase4-echo-split` (`fb9f5ff`): statements verbatim modulo the
velocity-frequency re-typing above.

- **`Sch_le_echoColMajorantG` carries no `alignment:` row.** Previously tagged `M011.g`, an
  orchestrator milestone rather than a label. It is the pointwise majorant that sets up the column
  estimate, and the packet introduces its majorant inline while proving `lem:pre-b-echo-col`; there
  is no separate display to cite. Dropped rather than relabelled — the alternative would have been
  to invent a label or to attach it to a statement it does not equal.

## Deferred tasks

None. Mechanical split only — no `sorry`/`admit`/`axiom`, no statement or
proof text altered from the original monolith.
