---
module_path: LandauDamping/Gevrey/Commutator/FieldComparison.lean
import_path: LandauDamping.Gevrey.Commutator.FieldComparison
namespace: LandauDamping
dependency_layer: Asymptotics
status: production
source: p03b-commutator-field
alignment:
  - label: lem:B-field
    declaration: mixedBracket_onLine_mul_norm_Efield_le
    status: proved
    divergence: stated over an abstract Fourier symbol ρ̂ rather than the density
      trace, which is the source's theorem-drift firewall; the concrete
      specialization is an additive corollary in FieldBridge. The 0 ≤ t hypothesis
      is carried but unused — see the compatibility notes.
  - label: lem:B-field
    declaration: mixedBracket_onLine_mul_multiplier_mul_norm_Efield_le
    status: proved
    divergence: the multiplier-weighted form; the multiplier is kept abstract because
      the comparison uses only its nonnegativity, which is exactly what the packet
      records in its remark rem:B-field.
tags:
  - gevrey
  - commutator
  - coulomb
  - field-comparison
  - lattice-norm
  - euclidean-space
  - landau-damping
---

# Gevrey commutator — the Coulomb density–field comparison (`lem:B-field`)

The B4 block. Under the Coulomb hypothesis `(H_W) : |Ŵ(k)| ≤ C_W·|k|^{-2}`, the on-line mixed
weight times the field modulus is bounded by `√2·C_W·⟨t⟩·|ρ̂(k)|`.

**The content is an exact cancellation.** `norm_Efield` contributes one power of `|k|`, the bracket
bound `⟨k,kt⟩ ≤ √2·|k|·⟨t⟩` contributes another, and `(H_W)` supplies `|k|^{-2}`. What survives is
`k`-free — which is the whole reason the Coulomb potential's two-power decay is the right
hypothesis.

## The theorem-drift firewall

The statement mentions **no** `densityTrace`: `Efield` mirrors `FieldTrace.fieldCoeff` with an
arbitrary `ρ̂` in its place. So **this module never touches slice 1's ε-regularizer quarantine** —
only `FieldBridge` does, and there the specialization is `rfl`. That is the firewall paying for
itself: the analytic estimate is independent of the regularizer.

## Main definitions

- `Efield` — the abstract field vector `Ê(k) = -i·k·Ŵ(k)·ρ̂(k)`, in `EuclideanSpace ℂ (Fin d)` so
  its norm is the Euclidean modulus. No hypotheses.

## Main theorems

- `Efield_apply` — the componentwise `rfl` display.
- `norm_Efield` — the modulus factors **exactly**: `‖Ê(k)‖ = |k|·|Ŵ(k)|·|ρ̂(k)|`. An identity, not
  an estimate, and valid at `k = 0` too (both sides vanish).
- `mixedBracket_onLine_le_sqrt_two_mul` — `⟨k,kt⟩ ≤ √2·|k|·⟨t⟩`. **`k ≠ 0` is essential**: at
  `k = 0` the left side is `1` and the right side `0`. Every real `t`, including negative.
- `mixedBracket_onLine_mul_norm_Efield_le` — **`lem:B-field`**, the weight-bound form, where the
  `|k|` factors cancel.
- `mixedBracket_onLine_mul_multiplier_mul_norm_Efield_le` — the same times any nonnegative
  multiplier `A`. Keeping `A` abstract is why this module needs no symbol machinery; the intended
  instantiation is `symbolA P t k (t • latticeToEuclidean k)`, nonnegative by `symbolA_pos`.

## Migration notes — the lattice magnitude, and it simplifies

Unlike `Symbol` and `Core`, this module does re-type: the source's `latticeFreqSq k = ∑ (kⱼ)²` is
`CylinderFourier.latticeNorm k ^ 2` (`latticeNorm_sq`), so `Real.sqrt (latticeFreqSq k)` — the
magnitude `|k|` — is just `latticeNorm k`. **Three proof steps disappear:**

* `norm_Efield` loses the source's `Real.sq_sqrt (latticeFreqSq_nonneg k)`: with `latticeNorm k ^ 2`
  already a square, `(|k|·‖Ŵ‖·‖ρ̂‖)² = |k|²‖Ŵ‖²‖ρ̂‖²` is pure `ring`;
* `mixedBracket_onLine_le_sqrt_two_mul` likewise loses one `Real.sq_sqrt`;
* `one_le_latticeFreqSq` and `latticeFreqSq_nonneg`, which the source re-proved locally, become
  `CylinderFourier.one_le_latticeNorm_sq` and `latticeNorm_nonneg` from the base.

The on-line bracket identity `⟨k,kt⟩² = 1 + (1+t²)|k|²` is the base's
`CylinderFourier.mixedBracket_onLine_sq`, and `latticeVecToX` is `latticeToEuclidean`.

## Compatibility notes

- Imports `Core` (for chain linearity only — see below), `AnalysisBase.Geometry.PeriodicBox` and
  the base's `Cylinder.SourceNormalized.FrequencyLine`.
- **The `Core` import is not a real dependency.** None of these declarations uses `symbolBE` or the
  segment machinery; `FieldComparison` is mathematically independent of `Symbol`/`Core`. The import
  keeps the cluster the linear chain that the aggregator and `All.lean` document, and costs nothing
  because `FieldBridge` needs `Core` anyway. Recorded rather than hidden.
- **`PeriodicBox` had to be imported explicitly.** It is not reachable through
  `Core → Symbol → Gevrey.Radius → Parameters` (which imports only `Mathlib`), and its absence
  produced a cascade of spurious "unknown identifier `LatticeVec`/`latticeNorm`" errors from a
  single failed `open`. Worth knowing: one unresolvable name in an `open` line invalidates the whole
  line.
- **`0 ≤ t` is carried but never used**, in both `lem:B-field` rows. The bracket bound holds for
  every real `t` — `⟨t⟩ = √(1+t²)` is even — so the estimate is true without the hypothesis. It is
  retained verbatim because the packet states the lemma for `t ≥ 0` and dropping a binder changes
  the declaration's type; flagged here as a genuine sharpening rather than lint. Third instance of
  this pattern in Phase 4, after `l1_summand_le`'s `hC` and `hProfileDeriv_le`'s `hlow`.
- **`C_W` is not assumed nonnegative.** It inherits whatever sign `(H_W)` forces; nothing in the
  proof needs a sign, so none is imposed.
- **Verbatim port** of `PDE/Asymptotics/LandauDamping/GevreyCommutator.lean` lines 565–704 at
  TestProject tag `phase4-reference`, the third of four pieces. All 6 declarations carried over
  under their own names, in source order.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The unused `ht` binder above, if the sharpened statement is ever wanted.
