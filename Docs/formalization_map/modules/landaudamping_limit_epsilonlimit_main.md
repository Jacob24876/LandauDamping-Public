---
module_path: LandauDamping/Limit/EpsilonLimit/Main.lean
import_path: LandauDamping.Limit.EpsilonLimit.Main
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - finite-moments
  - gevrey
alignment:
  - label: thm:P15-limit
    declaration: EpsilonLimitEquationSetup.toFiniteMomentGevreyLimitOn
    status: partial
    divergence: "The theorem constructs a finite-moment Gevrey limit with exact field identification, all three bounds, and compatible global-horizon packaging. The graph is identified with the explicit pointwise unregularized right-hand side at the zeroth velocity moment only (`zeroMomentPointwiseEqn`, at the interior times of the horizon); at every other retained multi-index the equation is still recorded as the closed graph of exact regularized Duhamel solutions rather than identified with `unregProfileRhs`."
  - label: eq:unreg-profile
    declaration: GlobalFiniteMomentGevreyLimit.hasDerivAt_limitCoeffRep_horizonCeil
    status: partial
    divergence: "The pointwise `HasDerivAt` form of `eq:unreg-profile` is asserted at the zeroth velocity moment `alpha = 0` only -- every other retained `alpha` keeps `IsClosedFiniteMomentEquationOn`, unchanged and unweakened -- and at every `t > 0` rather than at every `0 <= t`: the initial time is excluded because the epsilon-limit's Cauchy estimate lives on `[0,T]` and supplies no data at negative times, so a two-sided derivative at `t = 0` is not available. The representative is the one belonging to the horizon `ceil t + 1`, not a single global representative."
  - label: eq:P15-limit-bounds
    declaration: EpsilonLimitEquationSetup.toFiniteMomentGevreyLimitOn
    status: partial
    divergence: "Density and dissipation retain their stated constants; the energy constant has the approved finite retained-index cardinality loss."
---

# Assembled finite-moment Gevrey limit

## Main definitions

- `FiniteMomentGevreyLimitOn`, `GlobalEpsilonLimitSetup`, `GlobalFiniteMomentGevreyLimit` — the fixed-horizon limit, coherent horizon family, and global finite-moment Gevrey package.

## Main theorems

- `EpsilonLimitEquationSetup.toFiniteMomentGevreyLimitOn`, `EpsilonLimitSetup.limitCurve_eq_of_regXlowPoint_eq`, `GlobalEpsilonLimitSetup.globalLimitCurve`, `GlobalEpsilonLimitSetup.globalLimitCurve_eq` — fixed-horizon assembly, overlap uniqueness, the global curve, and its restriction theorem.
- `GlobalEpsilonLimitSetup.lt_horizonCeil`, `GlobalEpsilonLimitSetup.mem_Ioo_horizonCeil` — every time is **strictly** below the horizon `⌈t⌉ + 1`, hence every positive time is interior to it; that is why the index is `⌈t⌉ + 1` and not `⌈t⌉` (at an integer time the latter gives only `t ≤ T`).
- `GlobalFiniteMomentGevreyLimit.hasDerivAt_limitCoeffRep` — **Stage E′, item 16**: every integer-horizon restriction of a global limit satisfies the pointwise zeroth-moment profile equation on the interior of its own horizon.
- `GlobalFiniteMomentGevreyLimit.hasDerivAt_limitCoeffRep_horizonCeil` — the endpoint consequence: at **every** `t > 0` some horizon's canonical representative satisfies `eq:unreg-profile` at the zeroth velocity moment, in the literal pointwise `HasDerivAt` sense.

## Mathematical role

Provides one checked fixed-horizon output object for items 27--31, the closed-equation result, and
the pointwise zeroth-moment profile equation. The finite hierarchy concerns velocity moments only;
the energy field carries spatial Gevrey regularity.

### The two equation fields

`closedEquation` (`IsClosedFiniteMomentEquationOn`) is the norm-closed equation notion of the
Layer-E closeout, at **every** retained multi-index. It is untouched by Stage E′ and remains the
equation notion at every `alpha != 0`.

`zeroMomentPointwiseEqn` is `eq:unreg-profile` in its literal pointwise form — verbatim the body of
`UnregProfileSolution.heqn` at `alpha = 0`, with the solution family read as
`fun s _ => limitCoeffRep s` — at the canonical continuous representative of `PointwiseRep.lean`.
It supplements rather than replaces `closedEquation`: the sup-embedding route that produces it is
available at `alpha = 0` only, where `RegClass.hq : d < 2*floor m` is exactly tight, and this is the
locked, human-approved scope of `_formalization/p15e_nonlinear_graph_pointwise_replan.md`.

## Compatibility notes

**The interval.** The record field is stated on the **open** horizon interval `(0, T)`, because
`limitCoeffRep` is totalized by zero outside `[0,T]`. The global assembly removes the right endpoint
entirely — every `t > 0` is interior to the horizon `⌈t⌉ + 1` — and leaves only `t = 0`, which is
genuinely unavailable: the `ε`-limit's Cauchy estimate lives on `[0,T]` and controls nothing at
negative times, whereas `RegProfileSolution.heqn` reaches `t = 0` only because the P20 Picard
construction solves on a two-sided window containing `0` in its interior. Register entry
`MATH-P15E-pointwise-equation-endpoints`, narrowed to `t = 0`.

**Per-horizon, not one global representative.** `hasDerivAt_limitCoeffRep_horizonCeil` states the
equation at the representative belonging to the chosen horizon. A *single* global pointwise
representative would additionally need cross-horizon agreement of the chosen representatives;
`GlobalEpsilonLimitSetup.compatible` is an equality in the `L²` carrier `XlowLp` and does not imply
pointwise agreement, and two horizons' scale families are typed at their own interaction kernels, so
no such agreement follows from the landed bundle. Register entry
`MATH-P15E-global-pointwise-representative`.

**`main_theorem_audit_readiness.md` §3 clause 2 needs a matching update** — "`U` solves the
unregularized profile equation for every retained moment" now holds pointwise at `alpha = 0` and in
closed/weak form elsewhere. Flagged here, deliberately not edited from this packet.

## Downstream users

The remaining nonlinear graph-identification pass, at `alpha != 0`.

## Deferred tasks

- `MATH-P15E-nonlinear-graph-identification` — **narrowed at Stage E′ to `alpha != 0`**: identify the closed equation with the explicit unregularized right-hand side at every retained multi-index other than the zeroth.
- `MATH-P15E-zero-moment-pointwise-equation-closed` — the closed record of the `alpha = 0` half, with its scope and interval.
- `MATH-P15E-global-pointwise-representative` — a single global pointwise representative for the whole horizon family.
- `MATH-P15E-pointwise-equation-endpoints` — the initial time `t = 0`.
