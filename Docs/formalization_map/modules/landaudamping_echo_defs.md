---
module_path: LandauDamping/Echo/Defs.lean
import_path: LandauDamping.Echo.Defs
namespace: LandauDamping.Echo
dependency_layer: HarmonicAnalysis
status: production
source: p06pre-b-echo-resonance-sum
alignment:
  - label: def:P06-kernel
    source: p06-echo-schur-kernel
    declaration: Sch
    status: proved
  - label: lem:pre-b-drift
    declaration: rmag_modeVel_sub_ge
    status: proved
  - label: eq:core-comparable
    declaration: amplitude_comparability
    status: proved
tags:
  - echo-resonance
  - schur-test
  - resonant-kernel
  - kernel-operator
  - lintegral
  - drift-geometry
  - landau-damping
---

# Wiring layer and drift geometry (M001, M005)

First submodule (in dependency order) of the ten-way split of the former
single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean` (9,020 lines, 261
declarations; **mechanical move only**, no statement or proof text altered).
This module is the *wiring layer*: the concrete P06 reaction kernel `Sch`
(D1), its nonnegativity and joint measurability, the resonant `ℝ≥0∞` masses
`echoRowSum`/`echoColSum`, the region predicates, and the drift/amplitude
comparability geometry. No estimate lives here.

## Main definitions

- `modeVel` — the affine "velocity" coordinate vector `t • k = (t·kᵢ)ᵢ ∈ ℝ^d` of a lattice mode `k`, used as the `η`-argument of the mixed bracket.
- `rmag` — Euclidean magnitude `‖v‖ = √(∑ vᵢ²)` of a real coordinate vector.
- `amp` — the amplitude factor `|⟨k, ℓ⟩| / ‖ℓ‖²` (constant in the time variables).
- `Sch` — **D1**: the concrete P06 resonant reaction kernel, in the `SchurTest.schur_test_l2` kernel shape `ℝ → ℝ → Lat d → Lat d → ℝ`.
- `echoRowSum` — resonant **row** mass at output time `t`, mode `k`: `∑'_ℓ ∫⁻_{[t/2,t]} kernelE (Sch P s c) t τ k ℓ`.
- `echoColSum` — far-tail **column** mass at source time `τ`, mode `ℓ`, over `t ∈ [2τ,∞)`: `∑'_k ∫⁻_{[2τ,∞)} kernelE (Sch P s c) t τ k ℓ`.
- `nonResRowSum` — non-resonant **row** mass: the complement `τ`-window `[0, t/2]`.
- `resColSum` — resonant **column** mass: the `t`-window `[τ, 2τ]`.
- `Res` — resonant set (in `τ`): `|kt − ℓτ| < (1/100)·|k|·t`.
- `RegionO` — off-resonant set (in `τ`): the complement bound `(1/100)·|k|·t ≤ |kt − ℓτ|`.
- `RegionN` — echo-near set (in `τ`): drift length `t − τ ≤ n·t / (2σ)`.
- `RegionM` — echo-main set (in `τ`): drift length `n·t / (2σ) < t − τ`.
- `RegionD` — diagonal mode set: `ℓ = k`.
- `kvec` — the real coordinate vector `(kᵢ)ᵢ ∈ ℝ^d` of a lattice mode `k` (time weight `1`); `modeVel t k = t • kvec k`.
- `echoAlpha` — the poly-conversion exponent `α = 1/(s − a)` of the echo mechanism (M002).

## Main theorems

- `continuous_jbr` — `t ↦ ⟨t⟩` is continuous on `ℝ`. (The companion `continuous_lam` **moved out of this file** to `LandauDamping/Gevrey/Radius.lean` in the P09 Slice B packet: it is a fact about the P01 radius, and P14's continuity module needs it without importing the `Echo/` tree. Uses here resolve unqualified from the ambient `LandauDamping` namespace.)
- `continuous_mixedBracket_snd` — the `η`-section `η ↦ ⟨m, η⟩` of the mixed bracket is continuous on `ℝ^d`.
- `continuous_modeVel` — continuity of `modeVel t k` in the time variable `t`.
- `continuous_rmag` — continuity of `rmag` in its vector argument.
- `Sch_nonneg` — nonnegativity of the concrete kernel: every factor is nonnegative on the support `τ ≤ t`, and the kernel is `0` otherwise.
- `measurable_Sch` — joint measurability of the kernel in the exact `SchurTest.schur_test_l2` `hK` shape.
- `measurableSet_Res` — measurability of the resonant set `Res`.
- `measurableSet_RegionO` — measurability of the off-resonant set `RegionO`.
- `measurableSet_RegionN` — measurability of the echo-near set `RegionN`.
- `measurableSet_RegionM` — measurability of the echo-main set `RegionM`.
- `measurableSet_RegionD` — measurability of the diagonal mode set `RegionD`.
- `rmag_nonneg` — `rmag` is nonnegative.
- `rmag_eq_norm` — **Bridge.** `rmag` *is* the `EuclideanSpace ℝ (Fin d)` norm (`rfl` after the re-typing), giving access to the L² triangle and reverse-triangle inequalities.
- `rmag_neg` — `rmag (-v) = rmag v`.
- `rmag_add_le` — subadditivity (L² triangle inequality) of `rmag`.
- `abs_rmag_sub_rmag_le` — reverse-triangle inequality for `rmag`.
- `rmag_sub_le` — triangle inequality `rmag (u - v) ≤ rmag u + rmag v`.
- `rmag_smul` — homogeneity `rmag (a • v) = |a|·rmag v` (the norm's `smul` rule).
- `modeVel_eq_smul` — the velocity vector is the scaled mode vector: `modeVel t k = t • kvec k`.
- `rmag_modeVel` — `‖t·k‖ = |t|·‖k‖`.
- `drift_identity_one` — **`lemma_001`, first drift identity:** `kt − ℓτ = ℓ(t−τ) + (k−ℓ)t`.
- `drift_identity_two` — **`lemma_001`, second drift identity:** `k(t−τ) = (kt − ℓτ) − (k−ℓ)τ`.
- `drift_triangle_upper` — **`lemma_001`, triangle bound (upper):** `|kt − ℓτ| ≤ |ℓ|(t−τ) + |k−ℓ|t`.
- `drift_triangle_lower` — **`lemma_001`, triangle bound (lower):** `|k|(t−τ) ≤ |kt − ℓτ| + |k−ℓ|τ`.
- `rmag_modeVel_sub_ge` — **`lemma_001`, reverse-triangle lower bound** (the crux geometry): `|kt − ℓτ| ≥ | |k|t − |ℓ|τ |` for `0 ≤ τ ≤ t`.
- `amplitude_comparability` — **`lemma_007`, amplitude comparability** (`eq:core-comparable`, Step 1): if the resonant set meets the window `[t/2, t]`, then `|ℓ| ≍ |k|`, precisely `(99/100)|k| ≤ |ℓ| ≤ (202/100)|k|`.
- `k_le_of_resonant` — **`lemma_007` corollary:** on the resonant core `|k| ≤ (100/99)|ℓ|`.
- `exists_coord_ge` — **coordinate lower bound** (pigeonhole): some coordinate of `ℓ` carries at least a `1/√d` fraction of the length, `∃ j, |ℓ| ≤ √d·|ℓⱼ|`.
- `exists_coord_ge_of_resonant` — **`σ`-lower bound** (`lemma_007` + pigeonhole, consumed by M008): on the resonant core there is a coordinate with `|k|/(2√d) ≤ |ℓⱼ|`, hence `σ := |ℓ_{j⋆}| ≥ |k|/(2√d)`.

## Mathematical role

Fixes the concrete P06 reaction kernel `Sch`, its two resonant `ℝ≥0∞` Schur
masses, and the drift/amplitude-comparability geometry (`lemma_001`,
`lemma_007`) that every downstream case bound depends on. Commits verbatim to
the P06pre_a Option-B product-measure representation from `SchurTest`.

## Downstream users

Everything downstream in the chain: `ExponentAlgebra`, `ScalarEcho`,
`ResonantCore`, `Row`, `ColumnSetup`, `GainDecay`, `WindowIntegral`,
`ColumnResonant`, `ColumnWindowSplit`, and the `LandauDamping.Echo` shell all
import (transitively) this module's kernel, masses, region predicates, and
drift geometry.

## Compatibility notes

Imports `Mathlib`, `AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket`,
`LandauDamping.Base.SchurTest`, `LandauDamping.Gevrey.Radius`. The source
builds its kernel from `MixedFrequencyWeights.mixedBracket k η` with
`η : PDEGeometry.X d = Fin d → ℝ` (Mathlib **sup** norm, forcing coordinatewise
spellings); `AnalysisBase` carries the identical real number as
`CylinderFourier.mixedBracket k η = √(1 + latticeNorm k ^ 2 + ‖η‖ ^ 2)` with
`η : EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)`, the ℓ²-structured
space, where `‖η‖` *is* the source's `|η|`. The seam is concentrated in
`modeVel` and `rmag`; `rmag` is kept as a named abbreviation of the norm so
every downstream statement reads exactly as in the source, with its whole API
inherited from the norm instance in one line each — the only place the
*proofs* differ from the source (the *statements* do not). Lemma-name map:
`MixedFrequencyWeights.mixedBracket` → `CylinderFourier.mixedBracket`;
`mixedBracket_pos` → same name in `CylinderFourier`; the source's bridge
`rmag_eq_norm : rmag v = ‖(EuclideanSpace.equiv (Fin d) ℝ).symm v‖` degenerates
to `rmag v = ‖v‖` (`rfl`).

**Column domain `Set.Ici (2·τ)`** — the source-stated transposed window
(`τ ↔ t`, `k ↔ ℓ`), reconciled with the resonant `τ ≥ t/2` condition via the
near (gain) / far (drift) split; see the packet Q-D1 guard.

This is a **verbatim port** of `PDE/HarmonicAnalysis/EchoResonanceSum/Defs.lean`
at TestProject tag `phase4-echo-split` (`fb9f5ff`): statements verbatim modulo
the `η` re-typing above; proofs verbatim except where the norm instance
discharges a coordinate computation.

## Deferred tasks

None. Mechanical split only — no `sorry`/`admit`/`axiom`, no statement or
proof text altered from the original monolith.
