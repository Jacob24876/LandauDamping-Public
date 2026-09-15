---
module_path: LandauDamping/Limit/Damping.lean
import_path: LandauDamping.Limit.Damping
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:P15-admissible
    declaration: qAdmissible
    status: proved
  - label: lem:P15-current-bound
    declaration: current_bound
    status: partial
    divergence: "stated against the `ScatteringData` hypothesis bundle rather than under
      `thm:P15-limit`'s hypotheses (gate G-2 branch (b)), and the continuity equation it uses is a
      field of that bundle rather than a theorem (no coefficient-carrier Vlasov equation exists
      here -- register entry `MATH-P10-regprofile`). This is a bound **uniform in `t`**, not a
      decay estimate (`rem:P15-bounded-not-decaying`), and that is exactly why the damping rate
      below is `<t>^{-2b/3}` rather than `<t>^{-b}`."
  - label: eq:P15-current-bound
    declaration: current_bound
    status: partial
    divergence: "same declaration; the displayed inequality, with the moment-to-sup constant
      `C_1(d) = sqrt d * CqCore d q_sup` at a parametrized velocity-moment order `q_sup` rather
      than the source's fixed one."
  - label: thm:P15-damping
    declaration: damping
    status: partial
    divergence: "the rate is the fixed `<t>^{-2b/3}` determined by the fixed data, in place of the
      source's first-pass `<t>^{-b+theta}` for arbitrarily small `theta`; the loss is the price of
      a bounded rather than decaying bound on the time derivative of the density
      (`rem:P15-bounded-not-decaying`, source flag F1, register entry `MATH-P15-rate-sharp`), the
      theorem is unconditional on any hypothesis about the data, and since `b > 6` the rate still
      exceeds four powers of polynomial decay. Two further divergences: the passage from
      `current_bound` to a Lipschitz bound on `t |-> ||rho(t)||_{H^q}` is carried here as the
      explicit hypothesis `hlip`, whose right-hand side is exactly `current_bound`'s -- since P17
      it is a **theorem** (`Limit.lipschitz_bareDensityHNorm`) and
      `Limit.damping_of_scatteringData` is `damping` with it discharged, so this clause is about
      `damping`'s own signature and not about what the repository can prove; and the constant
      carries the honest `2^{gamma_W/2}` of the punctured-lattice potential comparison (the
      source's `|k|^{-gamma} <= <k>^{-gamma}` runs the wrong way) while omitting the source's
      further `max(K_rho, K_E) >= 1` factor, which makes the Lean bound strictly sharper."
  - label: eq:P15-damping-concl
    declaration: damping
    status: partial
    divergence: "same declaration; the displayed conclusion, with `dampConst` in place of
      `C_damp` and the rate divergence above."
tags:
  - landau-damping
  - p15
  - damping
---

# `LandauDamping/Limit/Damping.lean`

`thm:P15-damping`: Landau damping of the physical density and field, stated against the
`ScatteringData` bundle.

## Main definitions

- `qAdmissible` — `eq:P15-admissible`, the Sobolev orders the damping rate is asserted at.
- `currentSupConst` — `C₁(d) = √d · CqCore d q_sup`, the moment-to-sup constant of the current.
- `dampConst` — the constant of `eq:P15-damping-concl`.

## Main theorems

- `qAdmissible.nonneg`, `qAdmissible.le_sigma`, `qAdmissible_zero` — the predicate's API and its
  inhabitation at `q = 0`.
- `bareDensityHNorm_le_streamDensityNorm` — Step 1's density half: `⟨k⟩^q ≤ A(t;k,kt)`, so the
  weighted `L²_τ` density bound applies to `‖ρ(t)‖_{H^q}` directly.
- `bareFieldHNorm_le_mul_bareDensityHNorm` — Step 1's field half: `|k||Ŵ(k)| ≤ C_W2^{γ_W/2}⟨k⟩^{-γ_W}`
  and `γ_W ≥ 1` absorb the extra derivative of `E = −∇W ∗ ρ`.
- `currentSupConst_pos`, `currentSupConst_nonneg` — positivity.
- `S3RegX_mono` — the standing regularity is monotone in the order, which is what lets the
  sup-embedding be applied at the shifted base index `e_j`.
- `fibreGevrey`, `fibreGevrey_le_of_bracket`, `summable_fibreGevrey`, `tsum_fibreGevrey` — the
  per-mode Gevrey fibre mass of the current and its `k`-sum, the `ℝ≥0∞`-to-`ℝ` bridge the
  bundle's `hfinB` field makes lossless.
- `bracket_rpow_le_symbolB` — `⟨k⟩^{q+1} ≤ B(t,k,ξ)`, from `qAdmissible.le_sigma`; this is
  what absorbs the `k`-weight, with no bracket split needed.
- `sum_shifted_gevreyNormB_le`, `trace_shift_le` — the injection `β ↦ e_j + β` into the
  multi-index set and the resulting bound on the shifted moment family, which is where the
  bundle's naming equation `hvelAll` is spent, at `|α| + |β| = 1 + |β| ≤ 1 + qsup ≤ ⌊m⌋`. This is
  the **only** consumer of that field in the whole tree, and the fact that it sits inside the
  retained range is what let `hvelAll` be truncated on 2026-09-06 (register entry
  `MATH-R6-scatteringdata-unconstructed`); `hqm` is now spent twice here, once for `S3RegX_mono`
  and once for `hvelAll`'s range.
- `current_bound_aux` — the conjunction of the `k`-summability of the weighted current family and
  `lem:P15-current-bound`'s estimate, which is how the single domination argument produces both.
  Its two projections are what consumers use.
- `summable_dtTrace_bracket_sq` — the summability half, named because `current_bound` does **not**
  imply it (`tsum` is junk off the summable set) and `Limit.lipschitz_partialDensityHNorm` needs it
  to put a finite partial sum below the `tsum`.
- `current_bound` — `lem:P15-current-bound`, a bound uniform in `t`.
- `damping` — **`thm:P15-damping`**, `eq:P15-damping-concl`.

## Mathematical role

The packet's headline for the physical observables. Its whole content is that the *weighted `L²`
in time* bound `Rho_ε(∞) ≤ 2K_ρε₀` plus a *bounded* time derivative give a *pointwise in time*
decay rate — that trade is `lem:P15-lip-decay`, landed in `AnalysisBase` as
`FunctionSpaces.lipschitz_tail_decay`, and the cube root in its exponent is where `2b/3` comes
from.

## Downstream users

`LandauDamping.Limit.DampingLipschitz` (P17): `damping` is applied there with `hlip` discharged, and
`summable_dtTrace_bracket_sq` is consumed by the finite-mode-set mean-value step. Through that,
`LandauDamping.Limit.DampingModewise`. Nothing else in this repository consumes it.

## Compatibility notes

`bareDensityHNorm` and `bareFieldHNorm` sum over the **punctured** lattice `{k ≠ 0}`, matching
`Rho_eps` since the 2026-08-15 repair; `Volterra.Resolvent.NbAll` is the all-modes variant and is
not what `eq:P15-uniform` bounds.

## Deferred tasks

`MATH-P15-rate-sharp` (the rate is not sharp) is still open, and is **not** repaired by P17's
mode-wise refinement: `damping_modewise`'s `t`-exponent is the same `-2b/3`, because `current_bound`
is still a bound uniform in `t` rather than a decay estimate.

The `hlip` hypothesis is **no longer deferred.** It was recorded here as waiting on a
differentiable-in-`H^q` realization of the density (i.e. on `MATH-P10-regprofile`); that pricing was
too pessimistic. `Limit.lipschitz_bareDensityHNorm` proves it with no such realization and no
Minkowski inequality, by running the mean-value inequality in the finite-dimensional
`EuclideanSpace C S` for each finite mode set and taking the supremum. `hlip` remains a hypothesis
*of `damping`* only so that a consumer holding a Lipschitz bound from another source can still use
it.

## R11 note (2026-09-11)

GATE S-i truncated `Limit.ScatteringData.hreg` and `hvelAll` to the retained pointwise range
`|alpha| <= mrange` at nonnegative times, so `Limit.trace_shift_le` and `Limit.current_bound_aux`
now state their budget as `qsup + 1 <= mrange` rather than `qsup + 1 <= floor P.m`, and
`trace_shift_le` gained `0 <= t`. No conclusion on this page changed. The consequence is recorded
in `MATH-R11-damping-chain-at-eps-limit`: at the public parameters the `eps`-limit carrier can
only supply those two fields at `mrange = 1`, so this chain is not available there.
