---
module_path: LandauDamping/Base/GevreySymbol/MomentSup.lean
import_path: LandauDamping.Base.GevreySymbol.MomentSup
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
status: partial
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-sup
    declaration: fiber_sup_le_moment_sum
    status: partial
    divergence: the constant is `CqCore d q` times the explicit Leibniz constant
      `symbolLeibnizConst` rather than the source's closed form `eq:P11-Csup`
      (`(2pi)^{-d/2} kappa_m c_max^{1/2} N_m^{1/2} C^L_m`); both are explicit and depend only on
      `(d, q, mu, p, r)`, and no consumer reads anything but that. Additionally an `L^2`
      hypothesis `hL2` on each weighted moment fiber is carried, without which the right side's
      `sqrt (integral ...)` collapses to the Bochner junk value `0` on any non-integrable summand
      and the inequality can fail.
  - label: lem:P11-sup
    declaration: norm_iteratedCoordDerivX_weightMul_le
    status: partial
    divergence: the pointwise Leibniz step of the same lemma, with the binomial weights bounded by
      `2^q` and the per-`gamma` order frozen at the top order `q`, rather than the source's
      `gamma`-resolved Leibniz sum; the resulting constant is larger and `beta`-independent, which
      is what the following `L^2` step needs.
  - label: lem:P11-sup
    declaration: sqrt_integral_norm_iteratedCoordDerivX_sq_le
    status: partial
    divergence: the per-`beta` `L^2` step of the same lemma, routed through Chebyshev rather than
      Minkowski, so it carries a `sqrt (card)` factor the source's Minkowski step does not; the
      factor is absorbed into `symbolLeibnizConst`. Carries the same added `hL2` hypothesis.
  - label: rem:P14-sign
    source: p14-global-bootstrap-closure
    declaration: norm_iteratedCoordDerivX_weightMul_le
    status: proved
    divergence: stronger than the source, which claims only the negative-exponent case; the Lean
      statement holds for every real `mu` of either sign, at the same constant.
tags:
  - landau-damping
  - p11
  - p14
  - gevrey
  - symbol-calculus
  - sobolev-embedding
  - leibniz
  - promotion-candidate
---

# The weighted fiber sup bound by velocity moments (P11 item 11a, `lem:P11-sup`)

## Main theorems
- `sqrt_sum_le_sum_sqrt` — subadditivity of `Real.sqrt` over a `Finset`. General-purpose; Mathlib
  carries no `Real.sqrt_add_le` to induct from, so this goes through
  `Finset.sum_sq_le_sq_sum_of_nonneg` directly.
- `iicCard`, `iicCard_pos`, `card_Iic_le_iicCard` — a `β`-**uniform** bound on the number of
  sub-multi-indices of a multi-index of total order `≤ q`.
- `prod_choose_le_two_pow` — the Leibniz binomial product is `≤ 2^q` on such multi-indices.
- `card_multiIndexLeDeg_pos` — the `α`-index set is nonempty (`0` is in it).
- `symbolLeibnizConst`, `symbolLeibnizConst_pos`, `symbolLeibnizConst_nonneg` — the packet's Leibniz
  constant and its positivity.
- `Csup`, `Csup_pos` — **`eq:P11-Csup`** in this repository's explicit form.
- `symbolLeibnizConst_mono_mu` — the Leibniz constant is nondecreasing in the Gevrey radius `μ`.
  P14 item 18 **added** `hmu : 0 ≤ mu` (landed form: `(h : mu ≤ mu') (p : ℝ) {r : ℝ} (hr : 0 ≤ r)`),
  inherited from `symbolDerivConst_mono`.
- `Csup_mono_mu` — **and so is `C_sup`, which `lem:P11-profiles` cannot do without**: item 19 must
  replace the running `λ(τ)` inside the constant by `λ̄ = λ(0) ≥ λ(τ)`, and the source's own text calls
  that "the only reason a single `τ`-independent constant exists". P14 item 18 **added**
  `hmu : 0 ≤ mu` here too; its one call site (`Gevrey/Density/Profiles.lean`) supplies it from
  `lam_pos`.
- `IsVelocityMomentFamily` — the naming predicate `∂^α_η ĝ_k = i^{|α|}(v^α g)^_k`.
- `contDiff_coeff_of_weightMul` — smoothness of the bare coefficient fiber, **derived** from
  smoothness of the weighted product.
- `norm_iteratedCoordDerivX_weightMul_le` — step 3, the pointwise Leibniz bound. P14 item 18
  dropped its landed `hmu : 0 ≤ mu`, which it only forwarded to two lemmas that no longer ask.
- `sqrt_integral_norm_iteratedCoordDerivX_sq_le` — step 4, the per-`β` `L²` bound. Its
  `0 ≤ mu` hypothesis is **vacuous from P14 item 18 onward** and is retained on purpose (binder
  `_hmu`); see Compatibility notes.
- `fiber_sup_le_moment_sum` — **`lem:P11-sup` (`eq:P11-sup`), the deliverable.**

## Mathematical role
This is §Risks 2 of the P11 blueprint: the item that has to hold four carriers simultaneously —
`sobolev_sup_embedding`'s `S3RegX` bundle on `X d`, `iteratedCoordDerivX`'s multi-index calculus, the
`v^α ↔ ∂^α_η` duality (carried as the naming predicate `hvel`), and the weighted-moment `L²` norms
that item 11b will reassemble into `weightedCoeffSq`. It is pointwise in `η`, not an `sSup`,
inherited from `sobolev_sup_embedding`, and that is what lets item 11b take the `k`-wise supremum
afterwards.

## Compatibility notes

**`hL2` is an added hypothesis, and the statement is not provable without it.** The right side spells
the moment norms as `√(∫ …)`, and a Bochner integral of a non-integrable nonnegative function is `0`
by convention. So if some weighted moment fiber `Ψ·â^{(α)}_k` fails to be in `L²`, that summand
silently collapses to `0` while the left side does not, and the inequality can fail. This is §Risks 4
of the blueprint's junk-value trap one layer down, and it is **not** repaired by `hreg`: the `S3RegX`
bundle forces the `α = 0` fiber and the derivatives of the *product* into `L²`, never the individual
moments, and the Leibniz expansion of `∂^β(Ψ·â_k)` can cancel across its `γ`-terms. The same
hypothesis in `eLpNorm`-shape would be `eLpNorm (Ψ·â^{(α)}_k) 2 ≠ ⊤`, since `⊤.toReal = 0` carries
the identical junk. Both consumers supply it — item 14 from `SmallData.budget`, item 19 from
`Ener_eps` — so nothing downstream weakens.

**Two hypotheses of the blueprint's signature are *not* needed and are omitted:** `hp0 : 0 < p` and
`hr : 0 ≤ r`. Item 10 was measured to need only `p ≤ 1`, and nothing in the assembly reintroduces
them.

**Landed-statement edit, P14 item 18 (`rem:P14-sign`).** The sentence above previously read "Item 10
was measured to need only `0 ≤ μ` and `p ≤ 1`". `psiSup` now carries `|μ|`, so item 10 needs no sign
condition on `μ` at all, and `norm_iteratedCoordDerivX_weightMul_le` lost its landed
`hmu : 0 ≤ mu` (landed signature: `{mu p r : ℝ} (hmu : 0 ≤ mu) (hp1 : p ≤ 1) …`). Two consequences
recorded here rather than silently:

- `symbolLeibnizConst_mono_mu` and `Csup_mono_mu` **gain** `hmu : 0 ≤ mu`, because monotonicity in
  `μ` is genuinely false at negative `μ` once `psiSup` reads `|μ|` (`μ = -5 ≤ 0 = μ'`).
- `sqrt_integral_norm_iteratedCoordDerivX_sq_le`, `fiber_sup_le_moment_sum` and
  `MomentSum.tsum_fiber_sup_le` **keep** a now-vacuous `0 ≤ mu`. Dropping it would ripple into
  `Gevrey/Density/InitialNb.lean` and `Gevrey/Density/Profiles.lean`, which are outside P14 item
  18's edit scope; the first of the three carries the hypothesis under the binder name `_hmu` so
  the unused-variable linter stays quiet, and the other two still forward it. Register entry
  `DEBT-P14-momentsup-hmu`.

**Smoothness of the coefficient fiber is derived, not assumed.** The Leibniz rule
(`CoordSobolev.norm_iteratedCoordDerivX_mul_le`) needs `ContDiff` on *both* legs, and `hreg` supplies
it only for the product `Ψ·â_k`. `contDiff_coeff_of_weightMul` recovers the bare leg by multiplying
by `Ψ⁻¹`, which is legitimate because `sobolevGevreyWeight_pos` is strict and unconditional. Without
that observation a second smoothness hypothesis would have entered the signature.

**Step 4 avoids Minkowski deliberately.** `Base/CountableMinkowskiL2.lean` is `tsum`/`eLpNorm`-shaped
(`eLpNorm_two_tsum_le`) and does not restate cleanly for a finite sum in the `√(∫(·)²)` spelling: it
would cost an `eLpNorm ↔ √(∫(·)²)` bridge plus an `eLpNorm_comp_measurePreserving` transport.
Chebyshev (`sq_sum_le_card_mul_sum_sq`) plus `sqrt_sum_le_sum_sqrt` costs a `√(card)` factor instead,
and that factor is absorbed into `symbolLeibnizConst`, whose value no consumer reads.

**No `(β,γ) → α = β − γ` reindexing happens, against expectation.** The assembly was expected to need
a combinatorial reindexing of the Leibniz sum onto the `α`-sum, absorbing the binomials. It does not:
bounding the binomials by `2^q` (`prod_choose_le_two_pow`) and each single term
`Ψ·|â^{(β−γ)}_k|` by the *whole* `α`-sum (`Finset.single_le_sum`, legitimate because `β − γ` is
itself of order `≤ q` and every summand is nonnegative) reaches a `β`-uniform bound with only a
cardinality factor. This is the fourth predicted obstacle in this item's chain to dissolve on
contact, and the reason no fourth enabler was built.

**`symbolDerivConst_mono_order` is what freezes the constant.** The Leibniz terms carry
`symbolDerivConst (∑ γ)` at every order `∑ γ ≤ q`, and only a *uniform* constant can leave the sum.
That order-monotonicity is the companion of `symbolDerivConst_mono` and was added to
`Base/GevreySymbol/WeightDeriv.lean` for this step. This paragraph used to end "unlike the
`μ`-direction it does need `0 ≤ μ`"; since P14 item 18 the two directions have swapped — the order
direction is unconditional and the `μ` direction is the one that needs `0 ≤ μ`.

**Why this page is `status: partial` while `WeightCoordDeriv.lean` is `production`.** The page-status
criterion is "`production` iff the module assumes nothing", sharpened by "does the repo contain a
proof of the hypothesis for a concrete instance?". Three hypotheses here are undischarged **today**:
`hvel` (the naming predicate), `hreg` (the `S3RegX` bundle) and `hL2`. That is not a defect in the
statement -- all three are the source's own quantifier ranges or a junk-value guard -- but nothing in
the current tree instantiates them, because the two items that do (`thm:P11-initial`, item 14, from
`SmallData.budget`; `lem:P11-profiles`, item 19, from `Ener_eps`) are not built yet. So the
conditionality reads as a gap rather than as reusability, exactly as the criterion says, and the page
flips to `production` in the slice that lands item 14. This is the same call already made for
`Gevrey/Density/Initial.lean` and `Gevrey/Density/Easy.lean`.

## The smoothness hypotheses are finite (2026-09-06)

`contDiff_coeff_of_weightMul` is now stated at a general natural order `N` (dividing by the smooth
strictly positive weight preserves the order), and the four lemmas that thread smoothness of the
bare zeroth fibre — `norm_iteratedCoordDerivX_weightMul_le_on`, `norm_iteratedCoordDerivX_weightMul_le`,
`sqrt_integral_norm_iteratedCoordDerivX_sq_le_on`, `sqrt_integral_norm_iteratedCoordDerivX_sq_le` —
take `ContDiff ℝ (q + 2)` in place of `ContDiff ℝ ∞`. That is exactly what `FieldTrace.S3RegX q`
now carries, so `fiber_sup_le_moment_sum_on` reads it straight off `(hreg k).1`; a caller holding
`C^∞` adds `CoordSobolev.contDiff_nat_of_infty h (q + 2)`. See item (a) of
`MATH-R9-limit-class-membership`.

## Downstream users
`lem:P11-sup`'s summed form (item 11b), and through it `thm:P11-initial` (item 14) and
`lem:P11-profiles` (item 19).

## Main helper theorems

- `norm_iteratedCoordDerivX_weightMul_le_on`, `sqrt_integral_norm_iteratedCoordDerivX_sq_le_on`, `fiber_sup_le_moment_sum_on` — localized moment-to-supremum estimates used by the regularized trace bounds.
