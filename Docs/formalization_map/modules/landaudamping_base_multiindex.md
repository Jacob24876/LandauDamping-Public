---
module_path: LandauDamping/Base/MultiIndex.lean
import_path: LandauDamping.Base.MultiIndex
namespace: MultiIndex
dependency_layer: FunctionSpaces
status: production
tags:
  - multi-index
  - finset
  - antidiagonal-tuple
  - combinatorics
  - d1-promotion-candidate
---

# Multi-indices of bounded total degree, and Pascal's rule at a multi-index

Two independent pieces of multi-index combinatorics, neither with any analysis in it.

The `Finset` of multi-indices `α : Fin d → ℕ` with `|α| = ∑ i, α i ≤ q`, and its membership
characterisation, arriving with Phase 4 Stage 4, where `Gevrey/BootstrapQuantities.lean` and
`Gevrey/InitialBounds.lean` sum a Gevrey norm over `α ∈ multiIndexLeDeg d q`.

Then Pascal's rule for `C(γ,β) = ∏_j C(γ_j, β_j)` and the sum split it licenses over
`Finset.Iic γ`, added in P08 slice 4 for the multi-index induction of `eq:P08-vSeps`, and the
total-mass identity `∑_{γ ≤ β} C(β,γ) = 2^{|β|}` that runs on the same engine, added 2026-08-14
with `Base/CoordSobolev/LeibnizProduct.lean`.

## Main definitions

- `multiIndexLeDeg` — the `Finset` of multi-indices of total degree `≤ q`, a `biUnion` over
  exact degrees `m ≤ q` of Mathlib's `Finset.Nat.antidiagonalTuple d m`. Total: every `d` and
  `q`, including `d = 0` (one empty multi-index) and `q = 0` (the zero multi-index alone).

## Main theorems

- `mem_multiIndexLeDeg` — membership is exactly the total-degree bound
  `∑ i, α i ≤ q`. This is the only fact consumers use; nothing downstream unfolds the
  `biUnion`.
- `sum_add_single`, `add_single_sub_add_single`, `add_single_sub_of_le` — the three multi-index
  arithmetic facts a shift by `e_i` needs: `|β + e_i| = |β| + 1`; `(γ+e_i) − (β+e_i) = γ − β`
  unconditionally; and `(γ+e_i) − β = (γ−β) + e_i` **given `β ≤ γ`**. The last hypothesis is not
  removable — at `β i = γ i + 1` the left side is `0` in the `i`-th slot and the right side is `1` —
  and it is exactly where a multi-index Leibniz induction can silently go wrong.
- `mem_Iic_pi` — membership in `Finset.Iic γ` on `Fin d → ℕ` is the pointwise bound
  `∀ j, β j ≤ γ j`. Unpacked once so the bookkeeping below never sees `Pi.le_def`.
- `prod_choose_add_single` — **Pascal's rule at a multi-index**:
  `C(γ + e_i, β) = C(γ, β) + [β_i ≠ 0]·C(γ, β − e_i)`. The guard `[β_i ≠ 0]` is forced by
  truncated `ℕ` subtraction, which makes `β − e_i = β` at `β i = 0`; without it the identity is
  false there. Hypothesis-free.
- `sum_Iic_add_single` — the sum split that rule licenses, over an arbitrary `AddCommMonoid` and
  an arbitrary family `T`:
  `∑_{β ≤ γ+e_i} C(γ+e_i,β) • T β = ∑_{β ≤ γ} C(γ,β) • T (β+e_i) + ∑_{β ≤ γ} C(γ,β) • T β`.
  Hypothesis-free.
- `sum_Iic_prod_choose` — **the total mass of the multi-index binomial coefficients**,
  `∑_{γ ≤ β} C(β,γ) = 2^{|β|}`. Proved through the *same* engine at the constant family `T ≡ 1`,
  where the sum split reads `S(β+e_i) = S β + S β` and `sum_add_single` supplies
  `|β+e_i| = |β|+1`; no one-dimensional `Nat.sum_range_choose` and no product-over-axes
  bookkeeping. Hypothesis-free, including `d = 0` (both sides `1`). It is what turns a multi-index
  Leibniz *bound* into a *constant*.

## Mathematical role

Two roles, one file.

The `multiIndexLeDeg` half is purely indexing: it exists so that a "sum over all derivatives of
order at most `q`" has a `Finset` to range over, which is what makes `Finset.sum_nonneg`-style
steps available to the bootstrap-quantity norms.

The Pascal half is the combinatorial engine of a multi-index Leibniz induction. It is stated over
an opaque `AddCommMonoid` **on purpose**: the P08 consumer `eq:P08-vSeps` has one analytic step
(a product rule plus the `|δ| = 1` frequency-derivative rule) and one combinatorial step
(reindexing `Finset.Iic (γ + e_i)` into two copies of `Finset.Iic γ`), and only the second is
fiddly. Isolating it here means no derivative, transform or norm can appear in the part where
truncated `ℕ` subtraction can bite, so the two failure modes are debuggable separately. The
multi-index binomial coefficient is written out as `∏ j, Nat.choose (γ j) (β j)` rather than
behind an abbreviation, because the consumer's `Nonlinear.multiChoose` is definitionally that
term and closes the gap by `rfl` — moving `multiChoose` down here would have dragged a P08
constant into the base layer for nothing.

## Why it lives under `Base/` — and why it should not stay there

**This is a D1 promotion candidate, and a clean one.** It mentions no Landau-damping object
whatsoever: no `LDParameters`, no echo, no Vlasov–Poisson, no ε-regularization — only
`Fin d → ℕ`, `Finset`, and Mathlib's `antidiagonalTuple`. By D1's promotion test ("if it
mentions no LD-specific object, it is a promotion candidate") it belongs in `AnalysisBase`;
it is quarantined here purely to avoid blocking Stage 4 on a cross-repository edit.

Promote as-is. The only open question at promotion time is the target namespace — this page
uses `MultiIndex`, which is a guess at what a general home would call it.

Contrast the other two `Base/` residents: `CountableMinkowskiL2` is likewise
domain-agnostic and queued for promotion, while `Base/FieldTrace/Defs.lean` is
**not** a candidate — it is irreducibly Vlasov–Poisson-specific and stays.

## Downstream users

`Gevrey/BootstrapQuantities.lean` and `Gevrey/InitialBounds.lean` (Stage 4);
`Gevrey/Nonlinear/Constants.lean` (P08 slice 2) and `Gevrey/Nonlinear/VelocityExpansion.lean`
(P08 slice 4) — the latter is the consumer of `sum_Iic_add_single`.
`Base/CoordSobolev/LeibnizProduct.lean` (2026-08-14) is the second consumer of
`sum_Iic_add_single` — it runs the *same* induction for the general multi-index Leibniz rule — and
the only consumer of `sum_Iic_prod_choose`, which supplies the `2^{|β|}` of
`CoordSobolev.norm_iteratedCoordDerivX_mul_le_of_bounds`.

## Compatibility notes

- Imports `Mathlib` only. Nothing from `AnalysisBase`, and nothing from this repo — which is
  the strongest possible evidence for the promotion claim above.
- **Namespace changed from the source's `FieldTrace` to `MultiIndex`.** Keeping a
  domain-agnostic combinatorial fact behind a field-trace name is exactly what hides
  reusable content from a search; this is the same call the countable-`L²` Minkowski toolkit
  got in Stage 3 slice 2, and the reason it was worth splitting out then. Consumers `open
  MultiIndex` and the call sites read unqualified, as in the source.
- **No `alignment:` rows, and no `source:`.** None of these declarations formalizes a labelled
  result in any packet — they are indexing and combinatorial infrastructure the Lean needs, and
  the papers simply write them as "`∑_{|α| ≤ q}`" and "by Pascal's rule". Same treatment as
  `CountableMinkowskiL2`. The labelled result that *consumes* `sum_Iic_add_single` is
  `eq:P08-vSeps`, and its `alignment:` row lives on the consumer's page
  (`landaudamping_gevrey_nonlinear_velocityexpansion.md`), where the analysis is.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/Defs.lean` lines 393–404 at
  TestProject tag `phase4-volterra-split` (`adf5841`) for the `multiIndexLeDeg` half. Statements
  and proofs unchanged; only the namespace differs. The Pascal half is new in P08 slice 4 and has
  no upstream.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Queued for D1 promotion to `AnalysisBase`.** Nothing blocks it but the namespace choice.
