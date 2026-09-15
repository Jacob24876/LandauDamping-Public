---
module_path: LandauDamping/Limit/Existence/Barrier/FieldL2.lean
import_path: LandauDamping.Limit.Existence.Barrier.FieldL2
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: lem:P00-field-bound
    declaration: norm_fieldCoeff_le_of_mixedL2
    status: partial
    divergence: "The coefficient-side counterpart of the label, at the label's own low norm. The
      label bounds `sup_{t in [0,T]} ||F_eps[f](t)||_{W^{N,infty}_{z,v}}` by
      `C_{eps,N,T} ||f||_{L^2}`; this bounds the single Fourier coefficient
      `||F_eps[c](t,l)_j||` by `C_fld(d,eps,C_W) ||c||_{L^2}`, i.e. the source's Step 1 plus the
      `-i l W(l)` factor of eq:P00-field-fourier, WITHOUT Step 2 (the `W^{N,infty}` derivative
      count) and Step 3 (the summation over modes). Stronger than the label in one respect: the
      bound is two-sided in time, holding for every real `t` rather than on `[0,T]` only, and the
      constant is `T`-free."
tags:
  - landau-damping
  - p20
  - barrier
  - existence-theory
  - field-bound
---

# `LandauDamping/Limit/Existence/Barrier/FieldL2.lean`

P20 barrier, item 2: **`lem:P00-field-bound` with the field factor spent in the low norm.**

`Limit.norm_fieldCoeff_le_of_envBound` bounds the regularized field coefficient by `C_W . S` with
`S` the datum's **envelope**. This module proves the same bound with the datum's **`L^2` norm**:

    ||F_eps[c](t,l)_j||  <=  C_fld(d,eps,C_W) ||c||_{L^2} ,     C_fld = C_W (8 pi eps^2)^{-d/4} ,

uniformly in the mode, the component and the time. That single substitution is the whole content of
the source's two-norm argument (`:416`: *"the linear forcing is bounded by the `L^2` size of the
field, not its `X_*` size"*), and it is what turns the landed closure table's constant — quadratic
in the envelope — into an affine one.

## Main definitions

- `regFieldL2Const` — the low-norm field constant `C_fld = C_W (8 pi eps^2)^{-d/4}`: the potential's
  decay spent once on the field's `|l|` prefactor, times the Cauchy-Schwarz constant
  `||Theta_eps||_{L^2}` of the heat regularization. `t`-free, `l`-free, and blowing up as
  `eps -> 0`.

## Main theorems

- `regFieldL2Const_pos`, `regFieldL2Const_nonneg` — the constant's positivity lemmas.
- `norm_densityTrace_le_of_mixedL2` — the regularized density trace is bounded by the `L^2` norm of
  the datum, **uniformly in time over all of `R`**.
- `norm_fieldCoeff_le_of_mixedL2` — item 2: the regularized field coefficient is bounded by
  `C_fld ||c||_{L^2}`.

## Mathematical role

This is the estimate that decouples the field factor from the envelope. Downstream, the two halves
of the closure table (`Limit/Existence/Barrier/ClosureLow.lean`) call it in place of
`Limit.norm_fieldCoeff_le_of_envBound`, at the free field-bound parameter `M` that
`Limit.envBound_shearDot_of_support` already exposes, so no closure proof is re-run.

## Downstream users

`Limit/Existence/Barrier/ClosureLow.lean`, and through it the Grönwall layer of the barrier packet.

## Compatibility notes

- **`FieldTrace.densityTrace_bound` was read before being cited, and supplies the claimed bound
  with one restriction that matters here**: its time variable is quantified as
  `t ∈ Set.Icc (0 : ℝ) T` with `T` a parameter of the theorem, so it gives a forward-in-time,
  `T`-indexed family of constants, while the barrier is stated on the two-sided `Icc (-sigma) sigma`
  and item 2 quantifies `∀ t : ℝ`. This module therefore calls the engine underneath it,
  `FieldTrace.norm_Jeps_le`, which is uniform in the velocity frequency and hence `t`-free —
  `densityTrace eps c t k` is by definition that fibre evaluated at `eta = t k`. Both declarations
  are on the blueprint's own cite-don't-rebuild list; nothing is re-derived.
- **Named `regFieldL2Const`, not the blueprint's `fieldL2Const`.** That name is already taken in the
  same namespace by P15a's `Limit.fieldL2Const` (`Limit/CauchyRepair/FieldXlow.lean:173`), the
  `l^2`-in-`k` constant of `eq:P15a-aniso-Hq0`. The collision was found by the elaborator, not by
  reading.
- `gamma` is carried by `regFieldL2Const` because the blueprint prints it, but does not occur in the
  value: the potential's decay exponent is entirely consumed by
  `Limit.latticeNorm_mul_norm_W_le`, which returns the `gamma`-free bound `|l| ||W(l)|| <= C_W`.

## Deferred tasks

None of its own; the packet's open items are `MATH-P20-apriori-barrier` and, for the threshold this
chain runs at, `MATH-P20-barrier-q0-threshold`.
