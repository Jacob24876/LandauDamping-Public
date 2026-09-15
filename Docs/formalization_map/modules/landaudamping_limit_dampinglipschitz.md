---
module_path: LandauDamping/Limit/DampingLipschitz.lean
import_path: LandauDamping.Limit.DampingLipschitz
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: lem:P15-current-bound
    declaration: lipschitz_bareDensityHNorm
    status: partial
    divergence: "this is the **Lipschitz consequence** of the source lemma -- a step inside the
      source's proof of `thm:P15-damping` rather than the displayed inequality `eq:P15-current-bound`
      itself, which is `Limit.current_bound`. It is at `current_bound`'s constant with no slack. Like
      `current_bound` it is stated against the `Limit.ScatteringData` hypothesis bundle rather than
      under `thm:P15-limit`'s hypotheses (gate G-2 branch (b)), and it needs the fixed-time
      `ell^2_k` summability of the weighted density as a hypothesis `hsum`, because
      `bareDensityHNorm` is a `tsum` and returns the junk value `0` off the summable set. Since
      2026-09-11 it also needs `hdt0`, the ONE-SIDED derivative of the density trace at the origin,
      because `Limit.ScatteringData.hdtTrace` is asked at positive time only
      (`MATH-R11-dttrace-endpoint`); the conclusion is unchanged."
  - label: thm:P15-damping
    declaration: damping_of_scatteringData
    status: partial
    divergence: "`hlip` discharged: this is `Limit.damping` with the Lipschitz hypothesis replaced
      by the theorem `lipschitz_bareDensityHNorm`, so the `hlip` divergence recorded against
      `Limit.damping` does **not** apply here. Since 2026-09-11 it carries `hdt0`, the one-sided
      derivative of the density trace at the origin, which no instance in this tree discharges
      (`MATH-R11-dttrace-endpoint`); the conclusion is unchanged. Every other divergence of that row is inherited
      verbatim and is why this row is `partial` rather than `proved`: the rate is the fixed
      `<t>^{-2b/3}` determined by the fixed data in place of the source's first-pass
      `<t>^{-b+theta}` (register entry `MATH-P15-rate-sharp`); the statement is against the
      `Limit.ScatteringData` bundle rather than under `thm:P15-limit`'s hypotheses; and the constant
      carries the honest `2^{gamma_W/2}` of the punctured-lattice potential comparison while omitting
      the source's further `max(K_rho, K_E) >= 1` factor, which makes the Lean bound strictly
      sharper."
  - label: eq:P15-damping-concl
    declaration: damping_of_scatteringData
    status: partial
    divergence: "same declaration; the displayed conclusion, with `dampConst` in place of `C_damp`,
      the rate divergence above, and `hlip` discharged."
tags:
  - landau-damping
  - p15
  - p17
  - damping
  - lipschitz
---

# `LandauDamping/Limit/DampingLipschitz.lean`

`thm:P15-damping`'s Lipschitz hypothesis `hlip`, proved rather than assumed, and the resulting
one-hypothesis-shorter form of the damping theorem.

## Main definitions

- `partialDensityHNorm` -- `(sum_{k in S} <k>^{2q}||rho-hat(t,k)||^2)^{1/2}`, the `H^q` density norm
  truncated to a **finite** set `S` of nonzero modes: the norm of a curve in the finite-dimensional
  Hilbert space `EuclideanSpace C S`, which is what makes the mean-value inequality available.

## Main theorems

- `partialDensityHNorm_nonneg`, `partialDensityHNorm_le_bareDensityHNorm` -- positivity, and the
  truncation below the full norm (needs the summability hypothesis: without it the `tsum` is junk).
- `bareDensityHNorm_eq_iSup_partial` -- `||rho(t)||_{H^q}` **is** the supremum of its finite
  truncations. An equation, not an inequality: the Lipschitz transfer needs both directions.
- `lipschitz_partialDensityHNorm` -- every finite truncation is Lipschitz on `[0,infinity)` with
  `lem:P15-current-bound`'s constant `C_1 * 2 K_E eps_0`, **uniformly in `S`**.
- `lipschitz_bareDensityHNorm` -- `lem:P15-current-bound`'s Lipschitz consequence, i.e. exactly
  `Limit.damping`'s hypothesis `hlip`, at the same constant and with no slack.
- `damping_of_scatteringData` -- **`thm:P15-damping`, `eq:P15-damping-concl`, with `hlip`
  discharged**: `Limit.damping` with one hypothesis fewer.

## Mathematical role

The one commissioned worked example of the "propagate forward or hypothesize" test, and it came out
on the short-derivation side: no new estimate and no new bundle field. `Limit.current_bound`'s
right-hand side is already `Limit.damping`'s Lipschitz constant, with no slack to spend.

The route deliberately avoids the fundamental theorem of calculus in `H^q_x`, which this repository
cannot state at the coefficient carrier. For a **finite** mode set the density tuple is a curve in
`EuclideanSpace C S`; `hasDerivAt_pi` assembles its derivative from the bundle field `hdtTrace`
componentwise (transported across `PiLp` by `PiLp.hasFDerivAt_toLp`); a finite partial sum of a
nonnegative family is below the whole sum, which is what `current_bound` bounds; and
`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on `Set.Ici 0` turns that into Lipschitzness of
the norm with a constant independent of `S`. The full norm is then the supremum over `S` and
inherits the common modulus. **No Minkowski integral inequality and no integrability of `dtTrace` in
time appear** -- the only such Minkowski in either repository
(`AnalysisBase`'s `eLpNorm_integral_le_lintegral_eLpNorm`) is hard-wired to `volume` on `R` for the
outer variable and would not apply with a countable outer index anyway (register entries
`PROM-young`, `MATH-minkowski-p`).

Branch choice, recorded because the blueprint left it open: the vector-valued route (its branch
(alpha)) is what landed, at ~40 lines of Lean, and the instance risk it was hedged against did not
materialize -- `PiLp.hasFDerivAt_toLp` composed with `hasDerivAt_pi` by `exact`. The scalar
`normSq` fallback (branch (beta), via `AnalysisBase.AbstractODE.normSq_hasDerivAt`) was not needed
and is not present.

Likewise recorded: `bareDensityHNorm_eq_iSup_partial` landed on the **real-valued** route
(`isLUB_hasSum` for a nonnegative summable family, then `Monotone.map_ciSup_of_continuousAt` to
commute `Real.sqrt` with the supremum). The `ENNReal.tsum_eq_iSup_sum` fallback the blueprint held
in reserve was not needed.

## Downstream users

`LandauDamping.Limit.DampingModewise`: `lipschitz_partialDensityHNorm` is used there at the
**singleton** `S = {k}`, which is why it is stated for an arbitrary finite mode set rather than only
for the full sum.

## Compatibility notes

**Page status is `partial`, matching `Limit/Damping.lean`.** Every theorem here takes a
`Limit.ScatteringData` bundle as an argument, and the only inhabitant of that bundle in this
repository is the degenerate `Limit.scatteringData_zero`, so the module's mathematical content is
conditional in `check_page_status.py`'s sense. Discharging `hlip` removes one hypothesis of
`damping`; it does not touch that conditionality, and nothing here should be read as making
`thm:P15-damping` unconditional.

`Limit.damping` is unchanged and stays -- a consumer holding a Lipschitz bound from some other
source should still be able to use it, so `hlip` remains one of its hypotheses.
`damping_of_scatteringData` is the discharged wrapper, not a replacement.

`Limit.summable_dtTrace_bracket_sq` (in `Limit/Damping.lean`) exists for this module: the blueprint
assumed `current_bound`'s internal summability `have` was reachable by name, and it was not, so
`current_bound` was factored through `current_bound_aux`, which returns the summability and the
bound as a conjunction. `current_bound`'s own statement is byte-for-byte unchanged.

The `EuclideanSpace C S` in the proof is `PiLp 2 (fun _ : S => C)`; the derivative transport uses
`WithLp.toLp` and `PiLp.hasFDerivAt_toLp`, and the norm identification is `EuclideanSpace.norm_eq`
together with `Finset.sum_coe_sort` (which must be given its summand explicitly -- the higher-order
unifier will not find it).

## Deferred tasks

None created. `MATH-P15-rate-sharp` still applies to `damping_of_scatteringData`'s rate, unchanged:
discharging `hlip` does not touch the `t`-exponent, because `current_bound` is still a bound uniform
in `t` rather than a decay estimate (`rem:P15-bounded-not-decaying`).

## R11 note (2026-09-11)

`Limit.ScatteringData.hdtTrace` was restricted to `0 < t` by GATE S-i, because at an `eps`-limit
carrier the two-sided derivative at the origin is FALSE: the family vanishes at negative times by
construction, so the left derivative is `0` while the right one is the trace derivative. The
mean-value step of `lipschitz_partialDensityHNorm` still runs on `Set.Ici 0` and every conclusion
on this page is unchanged; what moved is that the **endpoint** is now an explicit hypothesis
`hdt0` of four theorems here and in `Limit/DampingModewise.lean`. It is the only hypothesis in
this repository with no discharge anywhere -- see `MATH-R11-dttrace-endpoint` -- and
`MATH-R11-damping-chain-at-eps-limit` records the separate reason this chain is not available at
the `eps`-limit carrier at all.
