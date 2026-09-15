---
module_path: LandauDamping/Volterra/Resolvent/Weights.lean
import_path: LandauDamping.Volterra.Resolvent.Weights
namespace: Volterra
dependency_layer: FunctionSpaces
status: production
source: p10-density-volterra-reduction
alignment:
  - label: lem:P10-A-ge-one
    declaration: one_le_streamSymbolA
    status: proved
  - label: eq:P10-dominated
    declaration: abs_le_weighted
    status: proved
  - label: lem:P10-ratio-A
    declaration: streamSymbolA_ratio_le
    status: proved
    divergence: the Lean right-hand side exhibits the constant as `lambda(0)` exactly and carries
      the polynomial factor `(1+x)^sigma`, where the source's first pass writes an unnamed `C` and
      omits the polynomial factor; the Lean statement is therefore sharper, and the polynomial
      factor is what forces the `sigma`-dependence of `eq:P10-Cres`.
  - label: lem:P10-ratio-t
    declaration: jbr_ratio_le
    status: proved
    divergence: `0 <= tau` is retained from the source but unused — the bracket bound holds for
      every real `tau` — and only `tau <= t` is consumed.
  - label: lem:P10-bracket-lip
    status: not-formalized
    divergence: the general `n`-dimensional 1-Lipschitz bracket increment is deliberately not
      written. Every use in P10 is the one-dimensional instance, which is
      `LandauDamping.jbr_le_jbr_add_norm_sub` at `E = R` and is consumed directly inside
      `jbr_ratio_le`; the on-line multi-dimensional increments are already proved in
      `AnalysisBase` as the `mixedBracket_onLine` family.
tags:
  - landau-damping
  - volterra
  - resolvent
  - gevrey
  - bracket
  - function-spaces
---

# The two weight ratios along the density trace (P10 Layer B.2)

## Main definitions
None.

## Main theorems
- `one_le_streamSymbolA` -- **`lem:P10-A-ge-one`**, multiplier half: the streaming symbol is `>= 1` for every `P`, `t`, `k`.
- `one_le_jbr_rpow_mul_streamSymbolA`, `jbr_rpow_mul_streamSymbolA_pos` -- the same for the full transported weight, and its positivity.
- `abs_le_weighted` -- **`eq:P10-dominated`**: the unweighted modulus is dominated by the weighted one.
- `continuous_jbr_rpow`, `continuous_streamSymbolA`, `continuous_jbr_rpow_mul_streamSymbolA` -- continuity of the two weights and their product, consumed by every measurability side condition downstream.
- `lam_mul_streamBracket_increment_le` -- **`lem:P10-ratio-A`, Step 2**: the exponent comparison at a *decaying* radius, the isolated repair of the naive frozen-`lambda` reduction.
- `streamSymbolA_ratio_le` -- **`lem:P10-ratio-A` / `eq:P10-ratio-A`**: the ratio is bounded by `e^{lambda(0) x^s}(1+x)^sigma` with `x = |k|(t-tau)`.
- `streamSymbolA_ratio_le_A_ratio` -- the frozen-`lambda` companion, which makes the landed `Volterra.A_ratio_le` reusable at the repository's time-dependent radius.
- `jbr_ratio_le` -- **`lem:P10-ratio-t`**: the time-weight ratio is bounded by `(1+(t-tau))^b`.

## Mathematical role
The whole new content of Layer B.2: the transported weight
`<t>^b A(t;k,kt) / (<tau>^b A(tau;k,ktau))` is bounded by a function of the **time separation
alone**. That is what turns the weighted resolvent operator into an unweighted causal
convolution, and it is the single fact that makes the Young route available.

The coincidence that makes `lem:P10-ratio-A` true is worth naming: `|k|^s |t-tau|^s = x^s`, so
the Gevrey **gain** and the resolvent **decay** are functions of the *same* variable
`x = |k|(t-tau)`. That is invisible in the source's first-pass display, and it is why one
exponential budget can pay for the other in `lem:P10-kernel-major`.

## Downstream users
`Volterra.Resolvent.transportedKernel_le` (`Transfer.lean`) consumes `streamSymbolA_ratio_le` and
`jbr_ratio_le`; `Volterra.Resolvent.wAbs` and its measurability lemmas (`Functional.lean`) consume
`abs_le_weighted` and the three continuity lemmas.

## Compatibility notes
The naive reduction to the frozen-`lambda` layer **fails**. `Volterra.A sigma lam s k t` takes
`lam` a constant real, and `AnalysisBase` carries no decaying-radius weight anywhere; the obvious
step `e^{lambda(t)<W_t>^s - lambda(tau)<W_tau>^s} <= e^{lambda-bar(<W_t>^s - <W_tau>^s)}` would
need `lambda(tau) >= lambda(0)`, which is false for `tau > 0`. The correct route is the source's
Step 2, isolated as `lam_mul_streamBracket_increment_le`, whose second inequality needs **both**
`lambda(tau) <= lambda(0)` and the Step-1 monotonicity of the on-line bracket.

Only two properties of `lambda` are used, and both are landed: `Gevrey.Radius.antitoneOn_lam` and
`lam_le_lam_zero`, plus `lam_pos` for nonnegativity. That is exactly `ass:P10-lambda`. **Confirmed
by the event**: the repository's radius *was* replaced by P09's derivative-first `lambda-dagger`
(P09 Slice B, `_formalization/deferrals.yaml#DEC-10`), and nothing here changed except one
argument -- `lam_le_lam_zero` is now gated at `0 <= tau`, and this file's `ass:P10-lambda` regime
already carries that hypothesis (module docstring, `0 <= tau`), so the gate is one projection away.

## Deferred tasks
None. Generalizing `streamSymbolA_ratio_le` and `streamSymbolA_ratio_le_A_ratio` to an abstract
antitone nonnegative radius is still cheaper done at a use than now; the `DEC-10` switch that
motivated the note has landed and cost nothing here, which is evidence for leaving it undone.
