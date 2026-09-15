---
module_path: LandauDamping/RegularizedVP/Concrete/Ceiling.lean
import_path: LandauDamping.RegularizedVP.Concrete.Ceiling
namespace: RegularizedVP
dependency_layer: Kinetic
status: production
source: p00b-xast-continuation
alignment:
  - label: eq:P00B-L2-gronwall
    declaration: physRep_ceiling_of_L2_zero
    status: partial
    divergence: >
      `prop:P00B-L2-bound`'s Grönwall conclusion
      `sup_{0≤t≤T'} ‖f(t)‖_{L²} ≤ e^{C T'}‖f(0)‖_{L²}`, but proved for a **maximal**
      solution on `[0,Tmax)` with one-sided derivatives, and **only when the transport
      term `L₂` vanishes identically**. The source's proof routes through the energy
      identity plus the skew cancellation of `lem:P00B-skew-cancellation`, which is
      what `L₂ ≠ 0` requires; at `L₂ = 0` no energy identity is used at all and the
      constant `gronwallConst E = C^P C^F ‖∇_v f⁰‖` comes straight from A1/A4 via
      `physRep_L1_norm_le`. So this is the source's statement on a strictly smaller
      class of equations, obtained by a different and shorter route — not a weaker
      statement about the same class. The quadratic case is `physRep_ceiling_of_skewBridge`.
  - label: prop:P00B-L2-bound
    declaration: regularizedVP_L2_gronwall_within
    status: partial
    divergence: >
      The source states `prop:P00B-L2-bound` for a **smooth** solution on
      `[0,T'] ⊆ [0,T]` and concludes both the Dini differential inequality
      `eq:P00B-L2-differential` and the integrated `eq:P00B-L2-gronwall`. The Lean
      states only the integrated bound, on `[0,b] ⊆ [0,T]`, for a solution that is
      differentiable only *within* the interval (`AbstractODE.IsSolutionOn`) — which
      is weaker on the solution and therefore stronger as a theorem — and with the
      constant named `gronwallConst E` rather than existentially quantified. The
      hypothesis `IsSolutionOn` in place of a bare family of right derivatives is
      forced, not cosmetic: one-sided differentiability at every point of an interval
      does not imply continuity there, and the Grönwall lemma requires `ContinuousOn`.
      The skew cancellation the source invokes is carried as the `L2SkewBridgeData`
      datum, whose construction for a concrete bundle is `MATH-P16-seps-smooth-lift`.
  - label: eq:P00B-L2-gronwall
    declaration: physRep_ceiling_of_skewBridge
    status: partial
    divergence: >
      The `sup_{0≤t≤T'}` bound of `eq:P00B-L2-gronwall`, for a **maximal** solution on
      `[0,Tmax)` rather than a smooth solution on a closed subinterval, and with the
      skew cancellation supplied as the per-time `L2SkewBridgeData` datum rather than
      derived. The exponent is enlarged from `C·t` to `C·T` to make the ceiling uniform
      in `t`, which is what the continuation argument downstream consumes.
tags:
  - regularized-vp
  - gronwall
  - l2-ceiling
  - maximal-solution
  - one-sided-derivative
  - energy-identity
  - landau-damping
---

# The `L²` ceiling: for a vanishing transport term, and for the quadratic one

Supplies `regularizedVP_gwp_headline`'s `hL2ceil` hypothesis twice: for every bundle whose
transport term `L₂` vanishes identically (the `Seps := 0` instantiation of `P16a`), and — as of
`P16b` items 35–36 — for **any** bundle given the skew bridge at every interior time. The second
is register entry `DEC-8`, now closed.

## Main theorems

- `physRep_hasDerivWithinAt_Ici` — the physical state of a solution has a **right** derivative
  `physRep (NL_ε(t, f t))` at every interior time, by composing the solution's one-sided
  derivative with the continuous linear `physRep`.
- `physRep_hasDerivWithinAt_Ici_split` — the same, with the derivative distributed over the `D7`
  split `NL_ε = L₁ + L₂` by `map_add`, which is the shape the energy step needs so that the `L₂`
  summand can be isolated and killed.
- `physRep_ceiling_of_L2_zero` — **the ceiling at `L₂ ≡ 0`**:
  `‖physRep (f t)‖ ≤ ‖physRep (f 0)‖ · exp (gronwallConst E · T)` on all of `[0, Tmax)`.
- `hL2ceil_of_L2_zero` — the same, packaged in the exact shape
  `regularizedVP_gwp_headline` consumes.
- `regularizedVP_L2_gronwall_within` — **`L9` one-sided**: for a solution on `[0,b] ⊆ [0,T]`
  differentiable only *within* the interval, and with the skew bridge on `[0,b)`,
  `‖physRep (f t)‖ ≤ exp(gronwallConst E · t) · ‖physRep (f 0)‖` on `[0,b]`.
- `physRep_ceiling_of_skewBridge` — **the ceiling for the quadratic equation**, on all of
  `[0,Tmax)` for a maximal solution.
- `hL2ceil_of_skewBridge` — that ceiling in the exact `hL2ceil` shape. **This is `DEC-8`.**

## Mathematical role: two routes, and why they differ

At `L₂ = 0` the argument goes **around** the energy identity. `NL_ε = L₁`, and
`physRep_L1_norm_le` already bounds `‖physRep (L₁(t,g))‖` by `gronwallConst E · ‖physRep g‖`, so
the physical state satisfies a scalar differential inequality directly and Mathlib's one-sided
Grönwall `norm_le_gronwallBound_of_norm_deriv_right_le` applies **as stated**: it wants
`HasDerivWithinAt _ _ (Set.Ici x) x` on `Ico a b`, which is exactly what a solution on `Icc 0 b`
gives through the landed `isSolutionOn_hasDerivWithinAt_Ici`.

For the **quadratic** equation that route is unavailable, and not for a technical reason:
`‖physRep (L₂(t, f t))‖` is genuinely *not* bounded by `C‖physRep (f t)‖`. The transport term is
controlled only after the skew cancellation, which is a statement about the *inner product*, not
about the norm. So the argument must go **through** the energy identity — differentiate
`‖physRep f‖²`, split the real part along `NL_ε = L₁ + L₂`, kill the `L₂` half by `skew_re_zero`,
bound the `L₁` half by Cauchy–Schwarz — which is `L9`.

## What `DEC-8` was, and exactly what closing it did and did not settle

`DEC-8` recorded that this second route was blocked because a maximal solution is differentiable
only *within* `[0,Tmax)` while `AbstractODE.normSq_hasDerivAt` — the energy identity `L9` consumes
— is two-sided. `P16b` item 35 added `AnalysisBase.AbstractODE.normSq_hasDerivWithinAt`, the
one-sided analogue, by the same proof with `HasDerivWithinAt.inner` and
`HasFDerivWithinAt.comp_hasDerivWithinAt`. The entry's diagnosis was exact and its priced route is
the one taken.

Two things measured while closing it, recorded here rather than left implicit:

- **The entry's condition was necessary but not sufficient.** One-sided differentiability at every
  point of an interval does not imply continuity there — an indicator of a half-line is
  right-differentiable everywhere — and `le_gronwallBound_of_liminf_deriv_right_le` requires
  `ContinuousOn`. So `regularizedVP_L2_gronwall_within` is stated over
  `AbstractODE.IsSolutionOn`, whose two-sided-within derivative supplies the continuity, rather
  than over a bare family of right derivatives. This is why its signature differs from the
  blueprint's item 36.
- **What closes is the derivation, not the datum.** `hL2ceil_of_skewBridge` hypothesizes the
  `L2SkewBridgeData` at every interior time. Constructing that datum for a concrete bundle needs a
  smooth periodic representative of `S_ε f(t)`, which is the separate and larger obligation
  `MATH-P16-seps-smooth-lift`. `DEC-8`'s own text understated this, and the understatement is
  recorded on both entries.

## No horizon-exhaustion step, on either route

For `t ∈ [0,Tmax)` pick any `b` with `t < b < Tmax`, apply Grönwall on `[0,b]`, and the resulting
bound is *already* uniform in `t` because `t < Tmax ≤ T` and the constant is nonnegative. No
`b ↑ Tmax` limit appears. This is also why `regularizedVP_L2_gronwall_within` states its bound with
the **named** constant `gronwallConst E` rather than an existentially quantified `C`: a per-`b`
existential would produce a possibly `b`-dependent constant and the ceiling would not assemble.
Recorded because the blueprint's item 27 sketch expected the limit step, and it would have been
dead work.

## Downstream users

- `LandauDamping/RegularizedVP/Concrete/Assemble.lean` — item 27's headline instance, through
  `hL2ceil_of_L2_zero`.
- The quadratic headline, through `hL2ceil_of_skewBridge`.

## Compatibility notes

- Imports only landed modules (`EnergyEstimates`, `LocalExistence`); nothing from the `Concrete/`
  layer, so it can be read and reused independently of the `P16a` instantiation. The module lives
  under `Concrete/` for historical reasons and is generic over the bundle throughout.
- Stated over an **arbitrary** bundle — with `hL2 : ∀ t g, L2 … t g = 0` on the first route and
  with the `L2SkewBridgeData` family on the second — so any future instantiation gets both.
- `L2SkewBridgeData` carries a period parameter `P` as of `P16b` item 34; the ceiling statements
  are `P`-implicit and inert in it.
- One raised `maxHeartbeats` (1200000) on `regularizedVP_L2_gronwall_within`, for the same reason
  as `regularizedVP_L2_gronwall` in `EnergyEstimates.lean`, with the rationale comment the linter
  requires.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `DEC-8` is **closed** by this module plus item 35 in `AnalysisBase`.
- `MATH-P16-seps-smooth-lift` — the skew-bridge datum for a concrete bundle — remains open, and is
  what `hL2ceil_of_skewBridge` still hypothesizes.
