---
module_path: LandauDamping/Base/GevreySymbol/MomentSum.lean
import_path: LandauDamping.Base.GevreySymbol.MomentSum
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
status: partial
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-sup
    declaration: tsum_fiber_sup_le
    status: partial
    divergence: the constant is `Csup` (`CqCore d q` times the explicit Leibniz constant) rather
      than the source's closed form `eq:P11-Csup`, and the added `L^2` hypothesis `hL2` of item 11a
      is carried through, quantified over modes as well; both are inherited from
      `fiber_sup_le_moment_sum` and neither changes what any consumer reads.
tags:
  - landau-damping
  - p11
  - gevrey
  - sobolev-embedding
  - carrier-seam
  - ennreal
  - promotion-candidate
---

# `eq:P11-sup` summed over modes (P11 item 11b)

## Main theorems
- `enn_rpow_two` — `x ^ (2 : ℝ) = x ^ 2` in `ℝ≥0∞`, the rpow/npow reconciliation this file needs at
  every step.
- `rpow_tsum_sq_finset_sum_le` — **finite `ℓ²` Minkowski over a countable index, in `ℝ≥0∞`**, with no
  summability and no measurability hypothesis.
- `rpow_tsum_sq_const_mul` — pulling a constant out of an `ℓ²(ℝ≥0∞)` norm.
- `ofReal_sqrt_toReal` — `ofReal (√ M.toReal) = M ^ (1/2)` for **finite** `M`, the bridge between
  the `ℝ≥0∞` spelling of the moment norms and the `ℝ`-valued `gevreyNormA`/`gevreyNormB`. Finiteness
  is essential: at `M = ⊤` the left side is `0` and the right side is `⊤`.
- `ofReal_sqrt_integral_eq_rpow_lintegral` — the Bochner-to-`lintegral` bridge that turns item 11a's
  `√(∫ (Ψ‖g‖)²)` into `(∫⁻ Ψ²‖g‖ₑ²)^{1/2}`. This is the single place item 11a's `hL2` is spent.
- `weightedCoeffSq_eq_tsum_lintegral` — `weightedCoeffSq` fiber by fiber, i.e. the
  `MATH-P09-carrier-seam` crossing (curried `MixedCoeffField` to uncurried `CoeffIndex`) written out.
- `tsum_fiber_sup_le` — **`lem:P11-sup` (`eq:P11-sup`), the summed deliverable.** Its
  `hmu : 0 ≤ mu` is **vacuous from P14 item 18 (`rem:P14-sign`) onward** — `psiSup` now carries
  `|μ|`, so nothing downstream of `fiber_sup_le_moment_sum` needs a sign on `μ`. The hypothesis is
  retained deliberately: dropping it would change a landed signature consumed by
  `Gevrey/Density/InitialNb.lean` and `Gevrey/Density/Profiles.lean`, both outside P14 item 18's
  edit scope. Register entry `DEBT-P14-momentsup-hmu`. This file itself is unchanged by item 18.

## Mathematical role
Item 11a bounds the weighted fiber at a single velocity frequency; this file takes the `k`-wise
supremum and sums over the lattice, landing on `weightedCoeffSq` — the carrier in which item 14's
`SmallData.budget` and item 19's `Ener_eps` are stated. Everything is `ℝ≥0∞`-valued deliberately:
`⨆` and `∑'` in `ℝ≥0∞` have no junk value, so unlike item 11a's `√(∫ …)` right side the *statement*
needs no integrability hypothesis to be meaningful.

## Compatibility notes

**`Base/CountableMinkowskiL2.lean` is not the tool here, against the expectation recorded in the
deferral register.** The register's route for item 11b said "Minkowski in `ℓ²` over the finite
`α`-sum (`Base/CountableMinkowskiL2.lean`)". That file's `eLpNorm_two_tsum_le` puts the `tsum` on the
**family index** and the `L²` on a fixed measure — it is Minkowski for a countable family of
functions. Item 11b needs the opposite assignment: the family (`α`) is **finite** and the `ℓ²`
variable (`k`) is the countable one. The right tool is therefore Mathlib's
`ENNReal.lintegral_Lp_add_le` at `p = 2` over `Measure.count`, applied two terms at a time by
`Finset` induction, with `lintegral_count` translating `∫⁻ ∂count` into `∑'`. That is
`rpow_tsum_sq_finset_sum_le`, and it costs no hypotheses at all: in `ℝ≥0∞` a divergent `∑'` is `⊤`
(so the bound is trivially true) and every function from a countable space with measurable singletons
is measurable.

**Where item 11a's `hL2` is actually consumed.** Exactly once, in
`ofReal_sqrt_integral_eq_rpow_lintegral`, through `ofReal_integral_eq_lintegral_ofReal`. That is also
the clearest statement of why item 11a needed the hypothesis at all: without integrability the
Bochner side is the junk value `0` while this `lintegral` side is `⊤`, so the two sides of the bridge
are *not* equal and the `ℝ≥0∞` statement would be strictly stronger than the `ℝ` one it is derived
from.

**Why this page is `status: partial`.** `hvel`, `hreg` and `hL2` are undischarged in the tree today,
because item 14 — which instantiates all three — is not built. Same call, for the same reason, as
`Base/GevreySymbol/MomentSup.lean`; both flip to `production` in the slice that lands item 14.

## Downstream users
`thm:P11-initial` (item 14) and `lem:P11-profiles` (item 19).
