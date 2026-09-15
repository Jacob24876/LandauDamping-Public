---
module_path: LandauDamping/Base/GevreySymbol/WeightDeriv.lean
import_path: LandauDamping.Base.GevreySymbol.WeightDeriv
namespace: CylinderFourier
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-symbol-deriv
    declaration: norm_iteratedFDeriv_sobolevGevreyWeight_le
    status: partial
    divergence: stated for the operator norm of `iteratedFDeriv R N` rather than for each partial
      derivative at a multi-index of size `N`, exactly as item 9 - the iterated-Frechet norm
      dominates every such partial derivative and is the form Mathlib's Leibniz rule consumes.
      **Otherwise stronger than the source's regime**: the source carries `0 < p`, `0 <= r` and
      `0 <= mu` and none is used, so all three are absent; only `p <= 1` remains.
  - label: eq:P11-symbol-deriv
    declaration: symbolDerivConst
    status: partial
    divergence: the constant is `2^N . bracketDerivConst N r . expDerivBound N (psiSup N |mu| p)`,
      an explicit **bound** built from the three crudenesses of the proof, not the source's
      unnamed `C_beta`; and it is dimension-free, so the source's `n` slot is absent.
  - label: lem:P11-symbol-deriv
    declaration: symbolDerivConst_mono
    status: proved
  - label: rem:P14-sign
    source: p14-global-bootstrap-closure
    declaration: psiSup
    status: proved
  - label: rem:P14-sign
    source: p14-global-bootstrap-closure
    declaration: norm_iteratedFDeriv_gevreyExponent_le
    status: proved
    divergence: stronger than the source, which claims only the negative-exponent case; the Lean
      statement holds for every real `mu` of either sign, at the same constant.
  - label: rem:P14-sign
    source: p14-global-bootstrap-closure
    declaration: norm_iteratedFDeriv_sobolevGevreyWeight_le
    status: proved
    divergence: stronger than the source, which claims only the negative-exponent case; the Lean
      statement holds for every real `mu` of either sign, at the same constant, and
      `symbolDerivConst` is unchanged in value on `mu >= 0`.
tags:
  - landau-damping
  - p11
  - p14
  - gevrey
  - symbol-calculus
  - iterated-derivative
  - promotion-candidate
---

# The Gevrey–Sobolev weight is a symbol of order zero (P11 item 10)

## Main definitions
- `expDerivBound` — `∏_{j<N} ((j+1)·2^j·P)`, the **closed form** that replaces what looks like a
  strong recursion over all lower constants.
- `psiSup` — `max 1 (|μ| · bracketDerivConst N p)`, the single bound serving every derivative of the
  Gevrey exponent up to order `N`. **P14 item 18 (`rem:P14-sign`) edited this landed definition**:
  it read `max 1 (μ · bracketDerivConst N p)` and the whole file carried `hmu : 0 ≤ mu`. The two
  agree on `μ ≥ 0`, so no landed bound changed value.
- `symbolDerivConst` — `2^N · bracketDerivConst N r · expDerivBound N (psiSup N μ p)`, the constant
  of `eq:P11-symbol-deriv`.

## Main theorems
- `expDerivBound_zero`, `expDerivBound_succ`, `one_le_expDerivFactor`, `one_le_expDerivBound`, `expDerivBound_nonneg` — the closed form's structure; every factor is `≥ 1` when `P ≥ 1`.
- `expDerivBound_mono_order`, `expDerivBound_mono_bound` — nondecreasing in the order and in `P`;
  the first is what lets the induction step use the order-`M` constant at every lower order.
- `norm_iteratedFDeriv_exp_le` — **the exponential half, at an abstract exponent**: if every
  derivative of `ψ` of order `1 ≤ j ≤ N` is bounded by `P ≥ 1`, then
  `‖D^M e^ψ‖ ≤ expDerivBound M P · e^ψ` for `M ≤ N`. Nothing about the bracket enters; this is the
  reusable statement.
- `contDiff_mixedBracket_rpow` — `⟨k,·⟩^ρ` is smooth.
- `bracketDerivConst_mono_order`, `bracketDerivConst_mono_exponent` — item 9's constant is
  nondecreasing in the order and (on `r ≥ 0`) in the exponent.
- `one_le_psiSup`, `psiSup_mono_mu` — the exponent bound is `≥ 1` and monotone in `|μ|`.
  `psiSup_mono_mu`'s landed hypothesis was `mu ≤ mu'`; P14 item 18 restated it as `|mu| ≤ |mu'|`.
- `psiSup_mono_order` — and monotone in the differentiation order, now for **every real `μ`**. Its
  landed form carried `hmu : 0 ≤ mu` and a docstring saying that direction "does need `0 ≤ μ`";
  with `|μ|` in the definition the multiplier is nonnegative by construction.
- `norm_iteratedFDeriv_gevreyExponent_le` — **all derivatives of `μ⟨k,·⟩^p` of order `≥ 1` are
  bounded.** This is the one place `p ≤ 1` is spent, and it is the whole reason the exponential half
  is elementary. P14 item 18 dropped its landed `hmu : 0 ≤ mu`, the single place that hypothesis
  was ever spent in this file (an `abs_of_nonneg` after `norm_smul`).
- `symbolDerivConst_pos` — `0 < symbolDerivConst`.
- `symbolDerivConst_mono` — **the monotonicity clause**: nondecreasing in `μ` and in `r`. P14
  item 18 **added** `hmu : 0 ≤ mu` here: with `|μ|` in `psiSup`, `μ ≤ μ'` alone is false
  (`μ = -5`, `μ' = 0`), and every call site is a Gevrey radius that already has nonnegativity.
- `symbolDerivConst_mono_order` — the **order** companion: nondecreasing in the differentiation
  order, for every real `μ` (P14 item 18 dropped its landed `hmu : 0 ≤ mu`, which it spent only on
  `psiSup_mono_order`). This is what lets a Leibniz sum over all sub-multi-indices of an order-`≤ q`
  multi-index be frozen at the single top-order constant `symbolDerivConst q μ p r`; `lem:P11-sup`
  (item 11a) is the consumer, and only a uniform constant can leave the sum.
- `norm_iteratedFDeriv_sobolevGevreyWeight_le` — **`lem:P11-symbol-deriv`
  (`eq:P11-symbol-deriv`)**: `‖D^N Ψ_{μ,p,r}(k,·)(η)‖ ≤ symbolDerivConst N μ p r · Ψ_{μ,p,r}(k,η)`.

## Mathematical role
The Gevrey–Sobolev weight is a symbol of order zero in the velocity frequency: differentiating it
costs a constant, not decay. Together with item 9 this is the pair P09 declined at its gate G5
(`lem:P09-symbol`, `lem:P09-Aderiv`) and P11's blueprint named its cost centre; both are now
discharged.

**The monotonicity clause is load-bearing, not decoration.** `lem:P11-profiles` says in its own text
that it is "the only reason a single `τ`-independent constant exists; a formalization must carry it":
item 19 replaces `λ(τ)` by `λ̄ = λ(0) ≥ λ(τ)` inside the constant, which *is* monotonicity in `μ`.
Without it `C_nl` stops being `τ`-independent and the packet's headline is worthless.

## Compatibility notes
**The expected well-founded recursion did not materialize, and that is the finding.** `D(e^ψ) = e^ψ • Dψ`
makes the Leibniz sum give `K_{M+1} = Σ_{i≤M} C(M,i) K_i ‖D^{M-i+1}ψ‖` — a strong recursion over all
lower `K_i`, which is why this item was priced above item 9. Two facts remove it: item 9 at exponent
`p` bounds *every* `‖D^jψ‖` for `j ≥ 1` by `μ·bracketDerivConst j p` (because `p ≤ 1 ≤ j` forces
`⟨k,η⟩^{p-j} ≤ 1`), and `bracketDerivConst` is nondecreasing in the order — so a **single** `P`
serves all orders. The crude step `Σ_i C(M,i) K_i P ≤ 2^M (max_i K_i) P`, with `Σ_i C(M,i) = 2^M`
(`Nat.sum_range_choose`), is then satisfied by the closed-form `Finset.prod`, and the induction is
the same single-step `∀ M ≤ N` argument as item 9's.

Written over an arbitrary real normed space for the exponential half, per the `synthInstance`
measurement recorded on item 9's page.

**Landed-statement edit, P14 item 18 (`rem:P14-sign`).** The definition
`psiSup (N : ℕ) (mu p : ℝ) : ℝ := max 1 (mu * bracketDerivConst N p)` became
`max 1 (|mu| * bracketDerivConst N p)`, and `hmu : 0 ≤ mu` was dropped from
`norm_iteratedFDeriv_gevreyExponent_le`, `norm_iteratedFDeriv_sobolevGevreyWeight_le`,
`psiSup_mono_order` and `symbolDerivConst_mono_order`, while `symbolDerivConst_mono` **gained** it
and `psiSup_mono_mu` was restated at `|mu| ≤ |mu'|`. `psiSup` and `symbolDerivConst` are unchanged
in value on `μ ≥ 0`, so every landed consumer's bound is identical and only its argument list
moved. The gate ruling is `G-B` of `_formalization/p14_global_bootstrap_closure.blueprint.md`
(a primed sibling tree at `|μ|` was rejected); the register entry is `MATH-P07-F3`.

## Downstream users
`lem:P11-sup` (items 11a-11b), `thm:P11-initial` (item 14) and `lem:P11-profiles` (item 19) — none
landed yet; see `MATH-P11-symbolderiv`. Since P14 item 18, also
`LandauDamping.norm_iteratedCoordDerivX_muInv_le` (`cor:P14-mu-deriv`,
`Base/GevreySymbol/MuInverse.lean`), which is the negative-rate consumer the `|μ|` edit was for.

## Deferred tasks
`PROM-P11-symbol`: promotion material, namespace `CylinderFourier`, importing Mathlib, the bracket
and weight modules, and item 9 only.
`MATH-P11-symbolderiv`: items 9 and 10 are discharged; items 11a, 11b and 14 remain. Item 10 also
discharges P09's `lem:P09-Aderiv`.
