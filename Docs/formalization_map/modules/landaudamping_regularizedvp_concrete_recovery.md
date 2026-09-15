---
module_path: LandauDamping/RegularizedVP/Concrete/Recovery.lean
import_path: LandauDamping.RegularizedVP.Concrete.Recovery
namespace: RegularizedVP
dependency_layer: HarmonicAnalysis
status: production
source: p00b-xast-continuation
alignment:
  - label: lem:P00B-base-domination
    declaration: physicalOf_two_sided
    status: partial
    divergence: >
      The source's recovery is the inverse Gevrey multiplier `m(D)⁻¹` and this is the
      inclusion of a.e.-classes `L²(P_M·μ) → L²(μ)`, so the recovered physical norm is that
      of the carrier element rather than of `m(D)⁻¹` applied to it -- the `r_* = 0`
      normalization of `eq:P00-Xnorm`. The chain `‖h‖ ≤ ‖A₀h‖ ≤ ‖h‖_{X_*}` is proved with
      both constants `1`, but its left inequality is an identity at this recovery rather
      than the source's Plancherel-and-`m ≥ 1` argument.
  - label: eq:P00B-base-domination
    declaration: physicalOf_dominated
    status: partial
    divergence: >
      The left inequality alone, and at the `r_* = 0` normalization: the source proves
      `‖m(D)⁻¹g‖_{L²} ≤ ‖A₀g‖_{L²}` from Plancherel and `m ≥ 1`, whereas here the recovery
      *is* `A₀` and the two sides are the same real number, so the inequality is `le_rfl`.
  - label: lem:P00B-base-domination
    declaration: opNorm_physicalOf_le_one
    status: partial
    divergence: >
      The lemma's final clause, "the embedding `X_* ↪ L²_{z,v}` is continuous with operator
      norm at most 1", about the inclusion `A₀` rather than about the source's `m(D)⁻¹`; the
      bundling as a `ContinuousLinearMap` is what makes the clause statable at all, the
      source's `physicalOf` being an unbundled function with no operator norm.
tags:
  - regularized-vp
  - physical-recovery
  - base-domination
  - dec-7
  - landau-damping
---

# The physical recovery, as the plain inclusion of a.e.-classes

Layer C of `P16a`, **blueprint item 12, branch (P-A)** — gate `G3`, second revision. Register
entry `DEC-7` is **open**, and this page records why.

## Main definitions

- `physicalOf` — the **physical recovery** `X_* →L[ℂ] L²_{z,v}`, namely
  `AalphaCLM d M (zero_mem_Aindex d M)`: the graph operator `A₀`, i.e. multiplication by
  `v^0 = 1`, which is the inclusion `L²(P_M·μ) ↪ L²(μ)` in the `g`-parametrization. It is a
  contraction because the polynomial velocity weight satisfies `1 ≤ P_M`.

## Main theorems

- `physicalOf_apply` — unfolds the recovery to `A₀` (`simp`).
- `physicalOf_dominated` — the left inequality of `eq:P00B-base-domination`, which at this
  recovery is `le_rfl`. This is what the bundle's `physRep_dominated` field consumes and
  hence what every `L²` energy argument in `EnergyEstimates.lean` rests on.
- `physicalOf_two_sided` — `eq:P00B-base-domination` in full, both constants `1`.
- `norm_physicalOf_le` — the collapsed contraction form `‖physicalOf x‖ ≤ ‖x‖`.
- `opNorm_physicalOf_le_one` — the final clause `‖physicalOf‖ ≤ 1`.

## Mathematical role

`eq:P00B-base-domination` compares `‖h‖_{L²}`, `‖A₀h‖_{L²}` and `‖h‖_{X_*}`, where
`A₀ = m(D)` is the Gevrey multiplier of `eq:P00B-symbol`. This development uses the
weighted-`L²` `g`-parametrization: the carrier element *is* `g = m(D)h`, so the leftmost
quantity would need `h = m(D)⁻¹g`. Stage 7 carried the recovery as bundle data
(`physRep` + `physRep_dominated`, sign-off `Q1-C`); this module supplies a **term** for that
data, but not the source's operator.

## The (P-B) experiment, and why it was reverted

Branch **(P-B)** of gate `G3` was taken first (2026-08-21, commit `c02d259`): `physicalOf` was
`CylinderFourier.gevreyInvCLM ∘L AalphaCLM d M 0`, the literal `m(D)⁻¹`, with
`physicalOf_dominated` a theorem off `sobolevGevreyWeight_inv_le_one` (the source's own
`opNorm_mDinv_le`) and `physicalOf_realizes` certifying the symbol. It built, and it was then
found to conflict with the **next** item of the packet.

`L2SkewBridgeData` — the per-time datum `mr4_L2_ceiling` needs for the quadratic equation —
asks jointly for `descend u = S_ε (physRep (f t))` and
`physRep (L₂) = S_ε (descend (𝓕 · 𝒟ₜ u))`, and `L₂ = −S_ε(𝓕 · 𝒟ₜ S_ε f)` is built from the
**carrier** element. A Fourier multiplier commutes with `S_ε` and with `𝒟ₜ` but **not** with
multiplication by the field `𝓕`, which is a function of `(z,v)`; the two sides then differ by
the commutator `[m(D)⁻¹, 𝓕·]`, and routing the freedom through `descend` moves the same
obstruction into `htransport`. That is a genuine fact about the operators, not a missing lemma
(`MATH-P16-seps-smooth-lift`, restated).

**Nothing else in `P16a`/`P16b` consumes the Gevrey structure of the recovery**: the field
space is a sup-Sobolev space, the smoothing bound is a bounded-multiplier statement, and the
existence machinery is Banach-space content. This project's actual Gevrey-regularity propagation
lives entirely in the `Gevrey/**` coefficient-carrier development (`P07`–`P15a`), which never
mentions `Xast` or `physRep`. So `m(D)⁻¹` appeared here only to match the source's name for the
map, and dropping it costs nothing this repository proves elsewhere. `DEC-7` is therefore open,
with the semantic content of the source's recovery recorded as outside this packet's scope.

The general-purpose bundling the experiment produced —
`AnalysisBase/HarmonicAnalysis/Cylinder/Multiplier/CLM.lean` — **stays landed in the base
library**. `multiplierCLM` is still consumed here (it is what `Concrete/Smoothing.lean` builds
`S_ε` out of); only its `gevreyInvCLM` specialization is currently unconsumed, which is recorded
in the register rather than fixed by deleting working base-library code.

## What made this cheap

`P16a` item 1, which pinned the carrier's base measure to `cylinderMeasure d d` and so made
`A₀`'s codomain **be** `CylinderL2 d d` (register entry `MATH-torus-instance`). Without it even
the inclusion would need a transport.

## The parameters

The recovery takes no Gevrey data at all: `physicalOf (d M : ℕ)`. The bundle's `hr : 0 < r` and
`hs : s ∈ Set.Ioc 0 1` fields remain on the record there as the admissible range, and are
genuinely unused by the recovery — which is the honest statement of what branch (P-A) costs.

## Downstream users

- `LandauDamping/RegularizedVP/Concrete/Assemble.lean` — the linearized bundle's `physRep`.
- `LandauDamping/RegularizedVP/Concrete/Quadratic.lean` — the quadratic bundle's `physRep`,
  where `norm_physicalOf_zero` upgrades the contraction to an isometry at `M = 0`.
- `LandauDamping/RegularizedVP/Concrete/SingleMode.lean` — the non-degeneracy witness chain,
  which is stated at this recovery and, because there is now only one, serves both bundles.

## Compatibility notes

- Imports only `LandauDamping.RegularizedVP.Concrete.Carrier`. The
  `AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.CLM` import of the (P-B) version is gone
  from this module; `Concrete/Smoothing.lean` still imports it.
- **Signature change against the landed (P-B) version.** `physicalOf (d M : ℕ) (r s : ℝ)
  (hr : 0 ≤ r)` became `physicalOf (d M : ℕ)`, and `physicalOf_realizes` was deleted — there
  is no symbol to realize. Every call site (`Concrete/Assemble.lean`,
  `Concrete/Nondegeneracy.lean`, `Concrete/SingleMode.lean`, `Concrete/Quadratic.lean`,
  `Meta/AxiomsAudit.lean`) was updated in the same commit; the axioms audit probes
  `norm_physicalOf_zero` in place of `physicalOf_realizes`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `DEC-7` — the source's `m(D)⁻¹` recovery — is **open and out of scope for this packet**, not
  a stage awaiting more work: nothing downstream needs it, and building it here is what made
  the quadratic skew bridge unsatisfiable.
- The *other* half of `D-5` — that `Ener_ε` equals a physical operator norm, i.e. the
  **isometry** rather than the domination — is untouched and stays open.
