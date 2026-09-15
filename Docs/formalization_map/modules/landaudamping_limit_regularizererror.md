---
module_path: LandauDamping/Limit/RegularizerError.lean
import_path: LandauDamping.Limit.RegularizerError
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:P15-varpi-decay
    declaration: varpi
    status: partial
    divergence: "`varpi` records **both** contributions of the frequency split as a sum -- the
      low-frequency `(max eps eps')^{(2nu+2)/(nu+2)}` and the high-frequency
      `(max eps eps')^{nu/(nu+2)}` -- rather than the single displayed rate; `varpi_le` collapses
      them to the slower one, which is the source's. The rate is deliberately unsharp (source flag
      F2): any positive power suffices for every consumer."
  - label: lem:P15-reg-error
    declaration: Seps_sub_xlow_le
    status: partial
    divergence: "the `S_eps` half, in the member-wise reading (the regularizer is applied to each
      member of the velocity-moment family separately; see `RegularizerBounded.lean`'s row), with
      the finiteness hypotheses the `ℝ≥0∞`-to-`ℝ` passage needs stated explicitly. The regime
      hypothesis `max eps eps' <= 1` is retained but not used by this bound -- the two exponent
      identities hold for every positive `max eps eps'` -- and is what `varpi_le`, the decay
      statement consumers actually use, needs."
  - label: lem:P15-reg-error
    status: not-formalized
    divergence: "the `J^flat_eps` half is **not formalized**. Its first summand
      `M_{Theta_eps}(Pi_eps - Pi_eps')` is done -- `latticeNorm_gt_of_Pieps_ne` and
      `sobolevWeight_le_of_Pieps_ne` give it in one step at the strictly better exponent `nu` --
      but its second summand `(M_{Theta_eps} - M_{Theta_eps'})Pi_eps'` needs a velocity-fibre
      Plancherel bridge that exists in neither repository, and the obvious kernel route is
      **refuted**: `||Theta_eps - Theta_eps'||_{L^1}` does not decay with `max(eps,eps')` (take
      `eps = (eps')^2`). A third finding is that even the first summand cannot meet the bare
      `varpi` -- absorbing the heat convolution costs `C_J`, which
      `rem:P15-no-contraction-claim` says is not `1` -- so the correct statement carries
      `C_J * varpi`, which is the source's own \"enlarging varpi if necessary\". Register entry
      `MATH-P15-Jeps-error-velocity`; the full account is in the module's \"Item 23\" section."
  - label: eq:P15-Seps-error
    declaration: Seps_sub_xlow_le
    status: partial
    divergence: "same declaration; the displayed inequality of `eq:P15-Seps-error` at the `S_eps`
      half, with `varpi` in place of the source's single-term rate."
tags:
  - landau-damping
  - p15
  - regularizer
---

# `LandauDamping/Limit/RegularizerError.lean`

`lem:P15-reg-error`: `S_ε → I` and `J^♭_ε → I` in `X_low`, uniformly on the energy ball.

## Main definitions

- `nuOf` — the gap `ν = σ + 1 − q_0` between the `X_low` order and the energy order.
- `Cvarpi`, `varpi` — the decay rate `ϖ(ε,ε')` of `eq:P15-varpi-decay`.

## Main theorems

- `nuOf_pos`, `two_add_nuOf_pos`, `Cvarpi_pos`, `varpi_def`, `varpi_nonneg` — the rate's API.
- `varpi_le` — `eq:P15-varpi-decay`: `ϖ(ε,ε') ≤ C·(max ε ε')^{ν/(ν+2)}` for `max ε ε' ≤ 1`.
- `abs_exp_neg_sub_le` — `|e^{−a} − e^{−b}| ≤ |a − b|` for `a, b ≥ 0`, from
  `Real.add_one_le_exp` and no mean-value theorem.
- `abs_sepsSymbol_sub_le` — the symbol difference bound it gives.
- `weightedCoeffSq_le_of_weight_norm_le` — moves the weight **and** the field at once; the landed
  `AnalysisBase` API moves only one at a time.
- `coeffNorm_const_mul_gevrey` — the constant-multiple form at the Gevrey weight.
- `latticeNorm_gt_of_Pieps_ne`, `sobolevWeight_le_of_Pieps_ne` — the one-step high-frequency
  bound for the mode cutoff: `Π_ε(k) ≠ Π_{ε'}(k)` forces `|k| > (max ε ε')^{-1}`, hence
  `⟨k,η⟩^{q_0} ≤ (max ε ε')^ν B(t,k,η)`. No low/high split and no optimization in `R`.
- `Seps_sub_xlow_le` — `lem:P15-reg-error`, `S_ε` half.

## Mathematical role

The estimate that makes the `ε → 0` limit a limit at all: it is the only place in the packet where
the regularizer's *departure from the identity* is quantified, and it is what `prop:P15-cauchy`
would consume as its inhomogeneous term.

**The frequency split never reaches the functional.** Both majorants are multiples of the same
weight `B(t,·)` with nonnegative coefficients, so the case distinction on `⟨k,η⟩ ≤ R` collapses
pointwise before any integral is taken — which is why `ϖ` is a *sum* of the two contributions
rather than their maximum, and why no decomposition of `weightedCoeffSq` over a frequency region
is needed here (register entry `HYG-P15-frequencysplit-orphan`).

## Downstream users

`prop:P15-cauchy`, which is not formalized (`MATH-P15-cauchy-derivloss`, `MATH-P10-regprofile`).

## Compatibility notes

`Jeps` is the **repaired** `J^♭_ε = M_{ϑ_ε}Π_ε`. Its `k`-side factor is an **indicator**, so the
source's mean-value step `|σ_ε − σ_{ε'}| ≤ |ε²−ε'²|⟨k,η⟩²` is false for it and is not used; the
correct argument is one high-frequency step with the strictly better rate `(max ε ε')^ν`.

## Deferred tasks

**The `J^♭_ε` half of `lem:P15-reg-error` is not formalized** — register entry
`MATH-P15-Jeps-error-velocity`. Its first summand is done (the two `Pieps` lemmas above); its
second needs a fibrewise velocity Plancherel bridge, and the kernel route is refuted rather than
merely expensive. The module's "Item 23" section carries the whole account, including the intended
statement, so nothing has to be re-derived. Beyond that, see the module docstring; the remaining
divergences are recorded as `alignment:` rows.
