---
module_path: LandauDamping/Limit/FieldModeSum.lean
import_path: LandauDamping.Limit.FieldModeSum
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: lem:P15-field
    declaration: bareFieldCoeff_mode_sum_le
    status: partial
    divergence: "Steps 1-3 of `lem:P15-field` only (Step 4 is
      `phaseSupSobolevNorm_barePullbackField_le`), and with the source's Step 2 repaired: the
      source bounds a supremum by a **weighted** `L^2` norm, which is false, whereas the Sobolev
      sup-embedding needs the fibre's `eta`-**derivatives**, i.e. the velocity moments. The Lean
      hypothesis is therefore the joint Sobolev bound for **every** member of the velocity-moment
      family up to order `q` rather than only at `alpha = 0` -- strictly stronger than
      `eq:P15-field-hyp`, and free in every application since `E_t` already carries all of
      `|alpha| <= floor m`. Correspondingly the finiteness condition is the sharp `d/2 < P +
      gamma_W - N` in place of the source's `N + d + 1 - gamma_W < P`; the moment order `q` is a
      parameter constrained only by `d < 2q` in place of the source's fixed `p = d/2+1`, which
      removes the source's unresolved `d = 1, N = 0` boundary case; the constant carries the
      derived (not displayed) exponent and an explicit factor `2^{gamma_W/2}`; and standing
      regularity, fibrewise integrability and `!= top` finiteness are explicit hypotheses.
      Register entry `MATH-P15-field-moment-reading`."
  - label: lem:P15-field
    declaration: bareFieldCoeff_mode_sum_le_of_trace
    status: partial
    divergence: "The hypothesis-generalized form of `bareFieldCoeff_mode_sum_le` (2026-08-30, P15
      Layer D item 3): Step 2 -- the pointwise trace bound at the moving point `eta = t.k` -- is a
      HYPOTHESIS `htrace` rather than derived from the datum, and the field is that of an arbitrary
      coefficient field `b` rather than of `a 0`. It carries every divergence of the landed row
      above (the source's Step 2 is repaired to the velocity-moment reading; the finiteness
      condition is the sharp `d/2 < P + gamma_W - N`; standing regularity, integrability and
      `!= top` hypotheses are explicit), and in exchange drops `hvel`, `hreg` and `hPw : 0 <= Pw`,
      which are spent entirely inside that step. The landed statement is the `b := a 0` instance
      and is unchanged; the generalization exists so that the REGULARIZED field
      (`Limit.trace_bound_Jeps`) reuses the same proof with the same constants and no `eps`."
tags:
  - landau-damping
  - p15
  - fourier
  - sobolev-embedding
---

# `LandauDamping/Limit/FieldModeSum.lean`

`lem:P15-field` Steps 1–3: the ε-uniform bound on the `⟨k⟩^N`-weighted mode sum of the field
coefficient, by the joint Sobolev norm of the velocity-moment family.

## Main definitions

- `fibreSq` — `s_alpha(k)^2 = ‖⟨k,·⟩^P a_alpha(k,·)‖^2_{L^2_eta}`, the per-mode fibre mass that
  `fiber_sup_le_moment_sum` produces.

## Main theorems

- `summable_finsetSum` — a finite sum of summable real families is summable.
- `sobolevGevreyWeight_zero_zero` — at `mu = 0`, `s = 0` the Sobolev–Gevrey weight collapses to the
  bare Sobolev weight, which is what lets `fiber_sup_le_moment_sum` be read at `⟨k,eta⟩^P`.
- `fibreSq_nonneg`, `lintegral_fibre_eq`, `summable_fibreSq_and_tsum` — the `ℝ≥0∞`-to-`ℝ` bridge:
  the `k`-fibre of `weightedCoeffSq` is `ENNReal.ofReal` of the real fibre integral, hence the
  `k`-sum of the real fibres **is** `(weightedCoeffSq …).toReal` and is summable. The fibrewise
  integrability and `≠ ⊤` hypotheses of the main theorem are exactly what these want.
- `bracket_rpow_mul_norm_bareTrace_le` — **`lem:P15-field` Step 2**, the pointwise trace bound at
  the moving point `η = t·k`: `fiber_sup_le_moment_sum` at `mu = 0`, `p = 0`, `r = P`, prefixed by
  `⟨k⟩ ≤ ⟨k, tk⟩` (the only place `hPw : 0 ≤ Pw` is spent). Exported because three consumers need
  it undivided.
- `bareFieldCoeff_mode_sum_le_of_trace` — **`lem:P15-field` Steps 1–3 at an arbitrary trace**, with
  Step 2 promoted to the hypothesis `htrace`.
- `bareFieldCoeff_mode_sum_le` — **`lem:P15-field` Steps 1–3**, with the summability of the
  weighted mode sum as a conjunct. Since 2026-08-30 the `b := a 0` instance of the previous
  theorem, statement unchanged.

## Mathematical role

The packet's central new estimate. It converts a pointwise-in-`t`, `Ener`-type bound into a
pointwise-in-`t` bound on the field whose constant mentions neither `ε` nor the horizon `T` — which
is what `lem:P00-field-bound` cannot do, since its constant is built from the Gaussian
regularizer's own normalizing factor `M_ε ~ ε^{-d/2}`.

Three steps: the bracket split `⟨k⟩^{2P} ≤ ⟨k,η⟩^{2P}` (`mode_bracket_split` at `p = 0`); the
moment-to-sup embedding evaluated at the **moving** point `η = t·k` (legitimate because
`FieldTrace.fiber_sup_le_moment_sum` is pointwise in `η`, not an `sSup` — its own module page
records that this is deliberate); and Cauchy–Schwarz in `k` against
`⟨k⟩^{N-gamma_W} = ⟨k⟩^{-(P+gamma_W-N)}·⟨k⟩^{P}`, with the summability from `fieldSumConst`'s
defining lattice sum.

## Downstream users

`phaseSupSobolevNorm_barePullbackField_le` (Step 4) composes with it to give
`eq:P15-field-concl`; `cor:P15-field-appl` reads that off at `u := J_ε f_ε(t)` and at a difference
of two regularizations.

## Compatibility notes

- **`hvel` widened 2026-09-06** (`MATH-R9-limit-class-membership` item (b1)). The naming-predicate
  slot of `bracket_rpow_mul_norm_bareTrace_le` (and hence `bareFieldCoeff_mode_sum_le`) was
  `IsVelocityMomentFamily`; it is now the truncated
  `Limit.IsVelocityMomentFamilyOn (multiIndexLeDeg d q)`, which is all the underlying trace
  step `FieldTrace.fiber_sup_le_moment_sum_on` ever read. Strictly more general -- a caller holding
  the full predicate supplies `Limit.isVelocityMomentFamilyOn_of_full _ h` -- and every conclusion
  is unchanged. The motive is that `Limit.UnregClass.hareg` is finite-order since the same date, so
  the naming identity of a DIFFERENCE of two class members is available only on the retained range.

The `k = 0` mode is killed by `bareFieldCoeff_zero`, so the hypothesis on `W` is needed only away
from the origin and the full and punctured lattice sums agree.

The Cauchy–Schwarz step is `DiscreteConvolution.tsum_abs_mul_le_sqrt_tsum_sq` from `AnalysisBase`,
applied **per multi-index**, with the `k`-sum and the finite `alpha`-sum exchanged by
`Summable.tsum_finsetSum`; this avoids a Minkowski inequality on the index set entirely.

## The `_of_trace` generalization (2026-08-30, P15 Layer D item 3)

The velocity-moment family enters this proof in **exactly one place**, the Step-2 trace bound, and
everything after it — the symbol bound, the `k`-Cauchy–Schwarz, the lattice series — is about `W`,
`k` and the right-hand moment sum only. `bareFieldCoeff_mode_sum_le_of_trace` therefore states the
whole theorem with that step hypothesized, at an arbitrary coefficient field `b`; the landed
`bareFieldCoeff_mode_sum_le` is its `b := a 0` instance, with `htrace` discharged by
`bracket_rpow_mul_norm_bareTrace_le` (the Step-2 argument that used to sit inline, verbatim).

**This is a proof edit, not a statement edit**, so no `alignment:` row of the landed theorem
changed. What it buys is `Limit.trace_bound_Jeps` (`Limit/RegFieldModeSum.lean`), which discharges
the same `htrace` at `b := J^♭_ε a₀` with the **same constant and no `ε`** — the heat average and
the mode cutoff cost nothing, because `Θ_ε ≥ 0` has unit mass and `|Π_ε| ≤ 1`. Blueprint finding
F1 of `_formalization/p15de_epsilon_limit.blueprint.md`.

## Deferred tasks

The source's Step 2 is corrected here rather than transcribed; see register entry
`MATH-P15-field-moment-reading` for the statement of the defect and of the repair. Nothing about
this module is deferred.
