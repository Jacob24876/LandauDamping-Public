---
module_path: LandauDamping/Limit/Existence/Barrier/L2Class.lean
import_path: LandauDamping.Limit.Existence.Barrier.L2Class
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p20
  - barrier
  - existence-theory
  - envelope
---

# `LandauDamping/Limit/Existence/Barrier/L2Class.lean`

P20 barrier, item 1: **the envelope ⇒ `L²` bridge at `q0 > d`** — the first genuinely new
mathematical content of the a-priori barrier packet.

`prop:P00-continuation` is a two-norm argument: the high norm `X_*` is propagated by a Grönwall
whose rate is controlled by the **low** norm `‖f_eps‖_{L^2}`. On this carrier the two norms are
`Limit.EnvBound q0 S` (a pointwise weighted **sup**) and `FieldTrace.mixedL2Norm`, and the source's
domination `‖h‖_{L^2} <= ‖h‖_{X_*}` — free from the definition of `X_*` at `:142` — is **not** free
here. It costs a convergent lattice-times-fibre integral, which converges exactly above the
threshold

    sum_k int_eta <k,eta>^{-2q0} d_eta  <  infinity      iff      d < q0 .

Both halves lose `d` (the `d`-dimensional fibre integral and the `d`-dimensional lattice), and the
split `<k,eta>^{-2q0} <= <k>^{-q0} <eta>^{-q0}` distributes the order symmetrically, so the single
hypothesis `(d : ℝ) < q0` licenses both.

## Main definitions

- `velBracketMass` — the velocity-fibre mass `V(d,q0) = int_{R^d} <eta>^{-q0} d_eta`, finite exactly
  for `d < q0`.
- `bracketMass` — the bracket mass `K(d,q0) = sum_k int_eta <k,eta>^{-2q0}`, the exact constant of
  the bridge. The blueprint's embedded decision gate is resolved in favour of a `def` plus a
  positivity lemma, not an abstract `exists K`.

## Main theorems

- `mixedBracket_rpow_neg_le` — the pointwise split `<k,eta>^{-2q0} <= <k>^{-q0} <eta>^{-q0}`, which
  separates the lattice convergence from the fibre convergence at the same threshold.
- `integrable_jbr_rpow_neg` — the fibre half: `<eta>^{-q0}` is integrable on `R^d` for `d < q0`.
- `summable_latticeBracket_rpow_neg_of_lt` — the lattice half: `sum_k <k>^{-q0}` converges for
  `d < q0`.
- `velBracketMass_nonneg`, `bracketMass_nonneg`, `integral_mixedBracket_rpow_neg_nonneg` — the
  positivity lemmas of the two named constants and of the fibre integrals they are built from.
- `integrable_mixedBracket_rpow_neg` — each fibre integrand is integrable above the threshold.
- `integral_mixedBracket_rpow_neg_le` — each fibre integral is dominated by `<k>^{-q0} V(d,q0)`.
- `summable_integral_mixedBracket_rpow_neg` — hence the mode-wise fibre masses are summable, which
  is what makes `bracketMass` a real number rather than a junk `tsum`.
- `EnvBound.norm_le_rpow_neg` — the envelope in divided form, `‖c(k,eta)‖ <= S <k,eta>^{-q0}`.
- `mixedCoeffSquare_le_of_envBound` — the coefficient square is `<= ENNReal.ofReal (S^2 K(d,q0))`,
  in `ENNReal` and with no side condition beyond the threshold. Both halves of the bridge are read
  off this one bound.
- `envBound_mixedCoeffL2` — **the bridge**: `EnvBound q0 S c` implies `MixedCoeffL2 c` and
  `mixedL2Norm c <= sqrt (bracketMass d q0) * S`, for `d < q0`.

## Mathematical role

The bridge runs **envelope ⇒ `L^2`**, never the reverse, so it does **not** re-enter
`MATH-P20-envelope-not-xlow`, whose obstruction is the `X_low` ⇒ envelope (sup-embedding) direction
and whose blocker is `S3RegX`. Nothing of that kind appears here.

The threshold is a genuine translation-induced hypothesis with no counterpart in the source, and it
is the only place in the packet where the pointwise-envelope carrier changes *which* estimate is
needed rather than only how it is phrased. It is false at `q0 <= d`: at `q0 = d` the fibre integral
of `<eta>^{-d}` already diverges.

## Downstream users

`Limit/Existence/Barrier/FieldL2.lean`, `Limit/Existence/Barrier/ClosureLow.lean`, and the energy
and Grönwall layers of the barrier packet (blueprint items 8–11).

## Compatibility notes

- **The two candidate lemmas the blueprint named do not supply their halves**, and the finding is
  recorded in the module docstring. `Volterra.memLp_mixedBracket_neg_rpow` is the *one-dimensional*
  profile `t ↦ <k, t k>^{-sigma}` on `Ioi 0` along the ray `eta = t k`, not the `d`-dimensional
  fibre integral; `Limit.summable_latticeBracket_rpow_mul` *assumes* polynomial summability of
  `‖c k‖ |k|^m` rather than supplying a lattice `p`-series. What does supply them is
  `CylinderFourier.summable_latticeBracket_rpow_neg` (`AnalysisBase`) and Mathlib's
  `integrable_rpow_neg_one_add_norm_sq`. Both were confirmed by elaboration before the module was
  written.
- `envBound_mixedCoeffL2` carries two hypotheses of the blueprint's printed signature that its
  proof does not use — `_hq0 : 0 <= q0` (implied by `(d : ℝ) < q0`) and `_hcont` (fibre
  continuity). The bridge consumes **no** measurability or continuity at all:
  `FieldTrace.mixedCoeffSquare` is a total `ENNReal`-valued functional and both `lintegral_mono`
  and `ENNReal.tsum_le_tsum` are unconditional. They are kept so that the statement is the
  blueprint's verbatim, on the precedent of `FieldTrace.densityTrace_bound`'s `_hq`/`_ht`.
- No `alignment:` rows: item 1 is a bridge and carries no source label. `source:` is set because
  the module exists to translate `prop:P00-continuation`'s two-norm structure onto this carrier.

## Deferred tasks

- `MATH-P20-barrier-q0-threshold` — the barrier is dischargeable only at `q0 > d`, which the landed
  consumers' `hq0 : 0 <= q0` does not imply.
- `PROM-P20-barrier-atoms` — `bracketMass` and the four convergence lemmas around it carry no
  Landau-damping content and belong in `AnalysisBase`; not promoted in this packet.
