---
module_path: LandauDamping/Gevrey/Commutator/FieldBridge.lean
import_path: LandauDamping.Gevrey.Commutator.FieldBridge
namespace: LandauDamping
dependency_layer: Asymptotics
status: production
source: p03b-commutator-field
alignment:
  - label: lem:B-core
    declaration: abs_symbolB_sub_commutator_le
    status: proved
    divergence: the core estimate in repository terms — symbolB and mixedBracket at
      the commutator geometry X = (k,η), Y = (k−ℓ, η−tℓ), Z = (ℓ, tℓ) — with the
      parameter side-conditions derived from the LDParameters hierarchy rather than
      assumed. No new constant appears.
  - label: lem:B-comm
    declaration: abs_symbolB_sub_commutator_absorbed_le
    status: proved
    divergence: the implicit constant of the paper's ≲ is made explicit as
      profileDerivConst · Cβ, with Cβ existentially quantified and depending on
      (c, s, λ_∞); the c < 1 hypothesis is carried for downstream consumers but is
      not used in the proof.
  - label: lem:B-field
    declaration: mixedBracket_onLine_mul_norm_fieldCoeff_le
    status: proved
    divergence: the concrete specialization of the abstract comparison at
      ρ̂ = densityTrace, obtained by instantiation with no new mathematics; it bounds
      the field *coefficient* and says nothing about the field itself, which is not
      migrated.
tags:
  - gevrey
  - commutator
  - repository-bridge
  - mixed-embedding
  - epsilon-regularizer
  - field-coefficient
  - vlasov-poisson
  - landau-damping
---

# Gevrey commutator — the repository bridge (M004)

The abstract deliverables live in two worlds: `Symbol`/`Core` on `EuclideanSpace ℝ (Fin n)` for a
generic `n`, and `FieldComparison` over abstract lattice symbols. This module connects both to the
repository's concrete objects as **additive corollaries only** — nothing abstract is altered and
nothing is redefined.

## Where the dimensions get welded, and where the quarantine is consumed

`Symbol` and `Core` are generic in `n` with no lattice slot at all — which is why those two modules
needed no re-typing. **This module is where that ends**, in exactly two places:

* `mixedEmbed`'s target is `EuclideanSpace ℝ (Fin (2*d))`, so **bridge (a) fixes `n = 2*d`** — a
  mixed frequency carries `d` lattice coordinates and `d` velocity-frequency ones.
* bridge (c) inherits `n = d` on the velocity side from `densityTrace`.

Bridge (c) is also the **only** place in Stage 4 that touches
[`LandauDamping/Base/FieldTrace/Defs.lean`](landaudamping_base_fieldtrace_defs.md), the
ε-regularizer chain quarantined in slice 1 — and only in two declarations, out of the commutator
cluster's 35. That is what the Stage-4 recon predicted, and what made the deferral fork in the
blueprint cheap to offer.

## Main definitions

- `mixedEmbedEquiv` — the reindexing `Fin d ⊕ Fin d ≃ Fin (2*d)`.
- `mixedEmbed` — the mixed frequency `(k, η)` as a vector in `EuclideanSpace ℝ (Fin (2*d))`.
  **This is where `n = 2*d` enters the development.**

## Main theorems

- `mixedEmbed_apply`, `mixedEmbed_ofLp` — `rfl` displays.
- `norm_mixedEmbed_sq` — `‖embed (k,η)‖² = |k|² + ‖η‖²`, by reindexing the `Fin (2*d)` sum through
  the equivalence and splitting via `Sum.elim`.
- `mixedEmbed_add` — additivity. **This is what makes the commutator geometry transport**: `Core`'s
  estimate is stated for `X = Y + Z`, and additivity is how a lattice-side decomposition becomes one.
- `jbr_mixedEmbed` — the bracket bridge `jbr (embed k η) = mixedBracket k η`.
- `symbolBE_mixedEmbed` — the symbol bridge `symbolBE (λ(t)) s σ (embed k η) = symbolB P t k η`; the
  primary handle by which the repository reads `Core`'s estimate.
- `abs_symbolB_sub_commutator_le` — **`lem:B-core` in repository terms.** Every parameter
  side-condition (`0 < s`, `s < 1`, `0 ≤ σ`, `0 ≤ λ(t)`) is **derived** from the `LDParameters`
  hierarchy rather than assumed, and no new constant appears.
- `abs_symbolB_sub_commutator_absorbed_le` — **`lem:B-comm`, the absorbed form.** See below.
- `Efield_densityTrace_eq` — the field bridge, `rfl`.
- `mixedBracket_onLine_mul_norm_fieldCoeff_le` — **`lem:B-field`** at the concrete density trace, a
  one-line instantiation.

## `lem:B-comm` lives here, not in `Core`

Worth stating plainly, because the fidelity record briefly said otherwise. The `Core` page carried a
`not-formalized` row for `lem:B-comm` during slice 3 — accurate at the time, since no declaration
for it existed — and it went stale one slice later. `abs_symbolB_sub_commutator_absorbed_le` **is**
the factor-free bound: it fixes `c ∈ (c₀,1)`, obtains `⟨Z⟩ ≤ C_β·exp(β⟨Z⟩ˢ)` from the base's
`self_le_const_mul_exp_rpow` at `β = (c−c₀)λ_∞ > 0`, threads the `λ_∞`-dependence honestly through
`lamInf_lt_lam`, and closes with the split `cλ(t) = (c−c₀)λ(t) + c₀λ(t)`.

The result is genuinely **`λ_∞`-dependent** — `C_β` is existentially quantified and depends on
`(c, s, λ_∞)` — which is exactly the packet's grading of this as the weaker, constant-hiding form of
the estimate. `Core`'s `lem:B-core` keeps the `⟨Z⟩` prefactor explicit and is the sharper statement.

## Compatibility notes

- Imports `FieldComparison`, `Gevrey.Symbols` (for `symbolB`, `symbolB_eq`, `symbolB_pos`) and
  `Base.FieldTrace.Defs` (the quarantine).
- **Re-typings**: `X d` is `EuclideanSpace ℝ (Fin d)`; `etaFreqSq η` is `‖η‖ ^ 2`; `latticeFreqSq k`
  is `latticeNorm k ^ 2`; `latticeVecToX` is `latticeToEuclidean`. `MixedCoeffField` is the slice-1
  spelling, which collapsed the source's two duplicate names.
- **`norm_mixedEmbed_sq`'s proof changes shape.** The source finished by unfolding `latticeFreqSq`
  and `etaFreqSq`; here the two halves close with `latticeNorm_sq` and an explicit `EuclideanSpace`
  norm expansion, since neither `*FreqSq` exists in the base.
- **`jbr_mixedEmbed` needs one step the source did not.** The base's `mixedBracket` is
  `√(1 + |k|² + ‖η‖²)` with the sum left-associated, while `norm_mixedEmbed_sq` supplies
  `1 + (|k|² + ‖η‖²)`; a `congr 1; ring` reconciles them.
- **`hc1 : c < 1` is carried but unused**, and deliberately so — the source records it as the
  subcritical regime for `c`, keeping the absorbed rate below the free `λ`-growth, "for downstream
  consumers". Retained verbatim. Fourth instance of a source hypothesis that the proof does not
  consume, after `l1_summand_le`'s `hC`, `hProfileDeriv_le`'s `hlow` and
  `FieldComparison`'s `ht`.
- **One `show`-tactic style warning** at the `0 ≤ λ(t)` step, from the source's proof shape. Left
  verbatim; the same warning appears throughout the Stage-2 `Radius`/`Symbols` modules, so it is
  consistent with the tree rather than new debt.
- **The field itself is not migrated**, so `lem:B-field`'s row here bounds the field *coefficient*
  only. `FieldTrace.field` rests on the source's obsolete `InverseFourierSeries` layer — see the
  quarantine page.
- **Verbatim port** of `PDE/Asymptotics/LandauDamping/GevreyCommutator.lean` lines 705–960 at
  TestProject tag `phase4-reference`, the last of four pieces. All 12 declarations carried over
  under their own names, in source order.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **The `lemma_008` citation in the source docstring is a work-order tag, not a label**, and is not
  reproduced. The Stage-3 blueprint's `lemma_NNN` translation table maps the *Volterra* modules'
  flat index to Paper A; it does not apply to P03, where the same numbering means something else.
  `lem:B-comm` is the real label, established by reading the statement.
- The unused `hc1` binder above, which is intentional per the source.
