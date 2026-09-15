---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/SymbolDeriv/SymbolConstants.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.SymbolConstants
namespace: GaussianSymbol
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-Sigma
    declaration: muConst
    status: partial
    divergence: the constant `mu_n` of `eq:P08-Sigma`, transcribed in the closed form
      `n^{n/2} e^{-n/2}`. This row records the **transcription** only; the identification of that
      closed form with the supremum of `u^n e^{-u^2/2}` on `[0,infinity)` is the separate
      `muConst_isGreatest` row below, which since the 2026-08-10 relocation is a theorem of this
      same module rather than of another one.
  - label: eq:P08-Sigma
    declaration: muConst_isGreatest
    status: proved
    divergence: the `mu_n` clause of `eq:P08-Sigma`, `mu_n = sup_{u>=0} u^n e^{-u^2/2} =
      n^{n/2} e^{-n/2}`, with the supremum **attained** (`IsGreatest`) rather than merely bounding.
      Proved for every `n`, `n = 0` included -- **wider than the display's `n >= 1` reading, and
      deliberately so**: under the real-exponent convention `0^0 e^0 = 1`, so the tex's separate
      stipulation `(mu_0 := 1)` is the same number as the closed form, and
      `sup_{u>=0} e^{-u^2/2} = 1` is attained at `u = 0`. The `n = 0` case is therefore the source's
      own stipulation proved rather than assumed; nothing is asserted that the source denies.
  - label: eq:P08-Sigma
    declaration: pow_mul_gaussian_le_muConst
    status: proved
    divergence: the pointwise form of the same `mu_n` clause, `u^n e^{-u^2/2} <= mu_n` for `u >= 0`,
      which is the form every estimate downstream actually consumes.
  - label: eq:P08-Sigma
    declaration: SigmaConst
    status: partial
    divergence: the maximum of `eq:P08-Sigma` is spelled `Finset.fold max 0`, which is total where
      the source's max over the exact-degree index set is undefined (only at `d = 0` with `n > 0`,
      where that set is empty); every summand is nonnegative, so the two agree wherever the
      source's is defined.
tags:
  - field-trace
  - explicit-constants
  - gaussian-moment
  - epsilon-uniform
  - harmonic-analysis
  - landau-damping
---

# `eq:P08-Sigma`: the Gaussian moment `mu_n` and the derivative constant `Sigma^{(n)}`

The two constants of `eq:P08-Sigma` that the symbol-derivative bound needs, in closed form:
`mu_n = sup_{u >= 0} u^n e^{-u^2/2} = n^{n/2} e^{-n/2}` (Step 2 of the proof of
`lem:P08-sigma-deriv`) and `Sigma^{(n)} = max_{|beta| = n} kappa_beta mu_n`, which is the constant of
`eq:P08-sigma-deriv` itself. The third constant of the same display, `kappa_beta`, is
`Hermite.hermiteSupConst` in `SymbolDeriv/Hermite.lean`.

## Main definitions

- `muConst` -- **`mu_n = n^{n/2} e^{-n/2}`**, in real (`rpow`) exponents so that `mu_0 = 1` holds by `Real.rpow_zero`.
- `SigmaConst` -- **`Sigma^{(n)} = max_{|beta| = n} kappa_beta mu_n`**, depending on `(d,n)` and **never on `eps`**.

## Main theorems

- `muConst_zero`, `muConst_nonneg` -- the basic data.
- `pow_mul_exp_neg_le` -- `w^n e^{-w} <= n^n e^{-n}` for `w >= 0`, a pure `N`-power inequality.
- `muConst_sq` -- `mu_n^2 = n^n e^{-n}`.
- `pow_mul_gaussian_le_muConst` -- **`eq:P08-Sigma`'s `mu_n`, pointwise**.
- `muConst_isGreatest` -- **`eq:P08-Sigma`'s `mu_n`, as an attained supremum**, at `u = sqrt n`.
- `SigmaConst_nonneg`, `le_SigmaConst`, `SigmaConst_zero` -- nonnegativity, the per-term domination every estimate consumes, and `Sigma^{(0)} = 1`.

## Mathematical role

Both constants depend on `(d, n)` alone -- **never on `eps`** -- and that is type-level visible:
neither signature has an `eps` slot. The `eps`-independence is the entire content of
`lem:P08-sigma-deriv` and of `rem:P08-P04-gap`.

**`mu_n` is proved without the source's monotonicity analysis.** The tex computes
`sup_{u>=0} u^n e^{-u^2/2}` from the sign of `phi'(u) = u^{n-1} e^{-u^2/2}(n - u^2)`, positive on
`(0, sqrt n)` and negative after. This module squares instead: with `w = u^2` the claim becomes the
`N`-power inequality `w^n e^{-w} <= n^n e^{-n}`, which follows from `1 + x <= e^x` at `x = w/n - 1`
raised to the `n`-th power. Same constant, same equality case `u = sqrt n`, no
interval-monotonicity API, and no real exponents inside the core -- the `rpow` work is confined to
two arithmetic lemmas (`muConst_sq`, and the `(sqrt n)^n = n^{n/2}` step of `muConst_isGreatest`).

`Sigma^{(0)} = 1` is what makes `Gamma_0 = 1` and hence `C_sharp = M_1` at `m = 0`, the
normalization `prop:P08-t0-failure` assumes.

## Downstream users

`SymbolDeriv/SigmaDeriv.lean` (`lem:P08-sigma-deriv`, Step 4, through `pow_mul_gaussian_le_muConst`
and `le_SigmaConst`), `Gevrey/Nonlinear/Constants.lean` (`GammaConst` and `OmegaConst` are sums of
`SigmaConst` terms, and `Sigma^{(0)} = 1` is what proves `1 <= Gamma_m`),
`Gevrey/Nonlinear/VelocityNorm.lean` (`lem:P08-H1` consumes `pow_mul_gaussian_le_muConst` again at
`n = 1`), `Gevrey/Nonlinear/SymbolPays.lean` and the `Gevrey/Nonlinear/Main/` layer.

## Compatibility notes

**Assembled by the 2026-08-10 relocation** (`PROM-P08-sigmaderiv`, and the P08 source's own flag
F4) out of two files, with no statement and no proof changed:

- `muConst`, `muConst_zero`, `muConst_nonneg`, `SigmaConst`, `SigmaConst_nonneg`, `le_SigmaConst`
  and `SigmaConst_zero` came from `LandauDamping/Gevrey/Nonlinear/Constants.lean`, which
  **was split** -- that module keeps every constant of `eq:P08-Csharp` and `eq:P08-M`, which are the
  packet's, and its `## Source` line no longer claims `eq:P08-Sigma`;
- `pow_mul_exp_neg_le`, `muConst_sq`, `pow_mul_gaussian_le_muConst` and `muConst_isGreatest` came
  from `LandauDamping/Gevrey/Nonlinear/Regularizer/Gaussian.lean`.

Namespace `LandauDamping.Nonlinear` -> `GaussianSymbol`, deliberately **not** `FieldTrace`: `mu_n`
and `Sigma^{(n)}` are constants of a Gaussian symbol's derivatives, not field-trace objects.

The blueprint's item 26 carries the hypothesis `1 <= n` and treats `n = 0` as a separate remark.
That hypothesis is unnecessary and is **not** present here; see the `muConst_isGreatest` row for why
dropping it is faithful rather than a strengthening beyond the source.

A helper `mul_exp_neg_le_exp_neg_one` (`v e^{-v} <= e^{-1}`) was written for an earlier `rpow`-based
route to `mu_n` and deleted when the squaring route replaced it, rather than left in place unused.

## Deferred tasks

None. No `sorry`/`admit`/`axiom`.
