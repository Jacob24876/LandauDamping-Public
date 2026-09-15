---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/KernelBounds.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.KernelBounds
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
tags:
  - field-trace
  - gaussian-kernel
  - frechet-derivative
  - sup-bound
  - leibniz
  - d1-quarantine
  - landau-damping
---

# Global bounds on the Gaussian kernel's derivatives

P00A's `M008.d`, chunk A (`P1`). Eight declarations, arriving with Phase 4 Stage 5 slice 5.

**Every iterated Fréchet derivative of `ϑ̂_ε` is globally sup-bounded.** `KernelBounded` is the
reusable predicate — `C^∞` plus a uniform bound at every order — and it is **what replaces compact
support**: `ϑ̂_ε` has none, so the usual "differentiate under the integral against a compactly
supported bump" route is unavailable, and a uniform bound at each order is exactly the substitute
that makes chunk B's dominated-convergence argument go through.

## Main definitions

- `KernelBounded` — the predicate: `ContDiff ℝ ∞ H` together with, for every order `m`, a global
  bound on `‖iteratedFDeriv ℝ m H‖`.

## Main theorems

- `exists_sup_of_tendsto_zero_cocompact` — **the only genuinely topological step**: a continuous
  map that vanishes on the cocompact filter is globally bounded. Everything else is algebra.
- `tendsto_neg_half_atBot`, `tendsto_pow_mul_gaussian_atTop` — the decay bookkeeping.
- `exists_sup_abs_pow_mul_gaussian` — `|t|ⁱ e^{-b t²}` is bounded, by evenness plus decay at
  `+∞`. **The only non-`private` declaration of this helper group**, since Stage 10; see the note
  below. (Read "group" narrowly — the module also has the public `KernelBounded` and
  `kernelBounded_thetaepsFourierC`.)
- `exists_sup_iterate_deriv_thetaGaussFactor` — every 1-D derivative of the per-coordinate factor
  is bounded, from the Hermite `(polynomial)·Gaussian` form of `M008.b`.
- `exists_sup_iteratedFDeriv_coordGauss` — the 1-D bound transported to `d` dimensions through
  the coordinate projection. **The projection has operator norm `≤ 1` for the sup norm of `X N`**
  (`norm_le_pi_norm`), so the transport costs nothing — the second place in Phase 4 where `X N`
  carrying the *sup* norm rather than the Euclidean one is a positive.
- `kernelBounded_thetaepsFourierC` — **the `P1` deliverable.** `norm_iteratedFDeriv_prod_le` (the
  Leibniz estimate) assembles the `d` per-coordinate bounds into one bound for the product, with
  a combinatorial constant summed over `Finset.sym` — the multiset of derivative orders assigned
  to the factors. The constant is explicit but never read; `KernelBounded` quantifies it away.

## Mathematical role

This is the hypothesis, not the estimate. Nothing here is about `J_ε` or the data — it is a
statement about a fixed Gaussian, and its only job is to be strong enough for chunk B's
differentiation under the integral and weak enough to be true without compact support.

## Compatibility notes

- **`exists_sup_abs_pow_mul_gaussian` is no longer `private`** (Stage 10, P08 slice 3a). P08's
  `lem:P08-sigma-deriv` needs exactly this scalar fact at `b = 1/2`, to bound
  `|H_β(y)|·e^{-|y|²/2}`, and the P08 blueprint's reuse table listed it as available — which it was
  not, being `private`. The `private` was dropped rather than the lemma duplicated in the P08 tree.
  **No statement changed** and the five other `private` helpers stay `private` (corrected at the P08
  audit: this said "six neighbours", counting the public `KernelBounded` and
  `kernelBounded_thetaepsFourierC` among them). Consumer:
  `Hermite.exists_sup_abs_polyEval_mul_gaussian`
  (`Base/FieldTrace/FiberSobolev/SymbolDeriv/Hermite.lean`).
- Imports `Mathlib` and the slice-4 `GaussianKernelBounds` module.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 2173–2333 at
  TestProject tag `phase4-reference` (`d806e17`), except that the kernel is the pulled-back
  `thetaepsFourierX` — same reason as `GaussianKernelBounds`, whose docstring states the decision
  in full.
- **One `show` became `change`**, per this project's linter; the tenth instance in Phase 4.
- **No `alignment:` rows.** Chunk A is an internal step of `M008.d`, which itself carries no P00A
  label — the milestone exists to support `eq:P00A-fiber-Wq2` in slice 6.
- **Split from `ConvSmoothness.lean` on the source's own chunk A/B boundary.** The blueprint had
  slice 5 as one 495-line module; with docstrings that would approach the 800-line soft cap, and
  the source already names the two chunks separately.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Folded into the standing `FiberSobolev` promotion question.** `KernelBounded`,
  `exists_sup_of_tendsto_zero_cocompact` and the Gaussian-decay lemmas mention no
  Vlasov–Poisson object; only `kernelBounded_thetaepsFourierC` does. Revisit at the Stage-5
  close.
