---
module_path: LandauDamping/Gevrey/Density/Pairing.lean
import_path: LandauDamping.Gevrey.Density.Pairing
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: production
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-prefactor
    declaration: norm_cdot_field_le
    status: partial
    divergence: the composition of `lem:P11-prefactor` with `lem:P11-field`, transported into the
      bilinear `i(xi - k tau) . E(tau, l)` pairing carrier that `lem:P11-majorant` consumes. Neither
      source lemma is stated in that carrier, and the source states them separately rather than
      composed; the two are already recorded individually as `proved` on
      `Gevrey/Density/Splitting.lean`.
tags:
  - landau-damping
  - p11
  - gevrey
  - density-source
  - carrier-bridge
---

# The `i(ξ−kτ)·E(τ,ℓ)` pairing of `eq:P11-Hnl` (P11 item 22's carrier layer)

## Main theorems
- `cvec`, `cvec_apply`, `norm_cvec` — the real velocity-frequency vector viewed in `ℂ^d`, and the
  fact that the coercion is an isometry.
- `cdot` — **the bilinear coordinate pairing** `x · y = Σ_j x_j y_j` that the source writes as
  juxtaposition.
- `norm_cdot_le` — Cauchy–Schwarz for that pairing.
- `norm_smul_I_cvec` — multiplying by `i` preserves the norm.
- `norm_cdot_field_le` — **`eq:P11-prefactor` composed with `eq:P11-HW` in the pairing carrier**, the
  pointwise bound item 22's Step 3 spends.

## Mathematical role
The P11 blueprint's own correction to item 22 says that "`i(ξ−kτ)` and `E(τ,ℓ)` are both
`EuclideanSpace ℂ (Fin d)`-valued, so their product in the display is the **dot product**, and getting
that pairing and its coercions right is the remaining carrier work — it is the reason item 22 is *not*
a transcription exercise even with the formula pinned." This file is that carrier work, done and
composed with the two landed pointwise inputs.

## Compatibility notes

**`cdot` is deliberately not `inner`, and this is the file's whole reason for existing.**
`EuclideanSpace ℂ`'s inner product conjugates its **first** argument. The source's expression has no
conjugation on either factor: `i(ξ−kτ)·E(τ,ℓ)` is the `ξ`-Fourier symbol of `∇_v·(E f)`, which is
bilinear in `(∇, E)`. Writing `inner` would silently conjugate `i(ξ−kτ)` — flipping the sign of the
whole reaction term — and **no elaboration check would catch it**, because `inner` typechecks
perfectly in that position. That is precisely the class of defect the blueprint's §Probe warns about
(`Tnl = 0` in `probe22` being the other instance in this same item), so the pairing is given its own
name and its own Cauchy–Schwarz lemma rather than being inlined.

Consequently `norm_cdot_le` goes through the **discrete** Cauchy–Schwarz inequality
`Real.sum_sqrt_mul_sqrt_le` on coordinate norms, not through `norm_inner_le_norm`.

**`0 ≤ C_W` is not a hypothesis.** It follows from `hW` evaluated at the given `ℓ ≠ 0`, whose left
side is a product of norms. One fewer hypothesis than a first draft carried.

**Scope: this is the carrier layer, not `lem:P11-majorant`.** Item 22's headline — the `dξ dτ` double
integral of the `ℓ`-sum with its four proof steps (absolute values and `σ_ε ≤ 1` twice, the partition
rewrite, the substitution `ξ = kt − w`, the weight move of item 1, and the two time branches through
item 18) — is **not** in this file. See `MATH-P11-slice2` in the deferral register for what remains and
in what order.

## Downstream users
`lem:P11-majorant` (item 22's headline), and `thm:P11-easy` (item 23) through it.
