---
module_path: LandauDamping/Volterra/Resolvent/Perturbative/Uniqueness.lean
import_path: LandauDamping.Volterra.Resolvent.Perturbative.Uniqueness
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: partial
source: p10a-resolvent-perturbative
alignment:
  - label: thm:P10a-uniqueness
    declaration: eq_zero_ae_of_causal_fixed_point
    status: partial
    divergence: the abstract scalar core of the theorem -- a bounded measurable solution of the
      homogeneous causal equation vanishes **almost everywhere**, not everywhere; and it is stated
      for a scalar kernel with an exponential majorant rather than at the P10 kernel, the mode
      quantifier being supplied by the two consumers below.
  - label: thm:P10a-uniqueness
    declaration: perturbativeRes_unique_ae
    status: partial
    divergence: the conclusion is equality almost everywhere on `(0,infinity)`, not at every
      nonnegative time as the source states; the source's pointwise claim is not derivable, because
      clause (ii) of `ass:P10a-resolvent` is an almost-everywhere identity and clause (i) is a
      bound, so modifying a resolvent on a Lebesgue-null set preserves both clauses. Second,
      smaller narrowing: the source fixes one mode and takes two functions of time satisfying the
      clauses at that mode, where the Lean hypotheses are the landed all-modes predicates
      `ResDecay`/`ResIdent`, so both clauses are assumed at every nonzero mode.
  - label: thm:P10a-uniqueness
    declaration: perturbativeRes_unique_of_continuousOn
    status: partial
    divergence: matches the source's pointwise conclusion only under an added continuity
      hypothesis on both resolvents, which `ass:P10a-resolvent` does not carry; it also inherits
      the all-modes hypothesis narrowing recorded for `perturbativeRes_unique_ae`.
tags:
  - landau-damping
  - volterra
  - resolvent
  - uniqueness
  - promotion-candidate
---

# Uniqueness of the resolvent (P10a Layer 4)

## Main theorems
- `integral_exp_neg_mul_Ioc` -- the elementary `integral over (0,t] of e^{-a tau} = (1 - e^{-at})/a`, by the fundamental theorem of calculus.
- `integral_exp_neg_mul_sub_Ioc_le` -- the bound the contraction spends, `integral over (0,t] of e^{-a(t-tau)} <= 1/a`.
- `integrableOn_shift_mul_of_bounded` -- a causal integrand of a pair bounded on `[0,infinity)` is integrable on `(0,t]`.
- `causalConv_sub_of_integrableOn` -- the causal convolution is linear in its first slot where both causal integrands are integrable; this is what subtracts the two resolvent identities (`eq:P10a-homog`).
- `norm_causalConv_le_of_ae_bound` -- **one contraction step** (`eq:P10a-uniq-ineq`): an a.e. bound `norm of D <= C` on `(0,infinity)` yields `norm of (D * K)(t) <= (beta/alpha) C` at every nonnegative time.
- `eq_zero_ae_of_causal_fixed_point` -- **`thm:P10a-uniqueness`, abstract core**: a bounded measurable solution of `D = D * K` vanishes a.e. when `beta < alpha`.
- `eq_of_ae_eq_of_continuousOn` -- the a.e.-to-everywhere upgrade on `[0,infinity)`, by a measure argument for density plus `Set.EqOn.of_subset_closure`.
- `perturbativeRes_unique_ae` -- **`thm:P10a-uniqueness`**, the form derivable from `ass:P10a-resolvent` alone: a.e. equality on `(0,infinity)` at every nonzero mode.
- `perturbativeRes_unique_of_continuousOn` -- **`thm:P10a-uniqueness`**, the source's literal pointwise conclusion, under an added continuity hypothesis on both resolvents.

## Mathematical role
Two objects satisfying `ass:P10a-resolvent` at the same kernel agree. At a fixed nonzero mode the
difference `D = R_1(.,k) - R_2(.,k)` is bounded by `(C_R^1 + C_R^2)|k|^{-1}` (both decay clauses,
exponentials at most `1`) and solves the homogeneous causal equation `D = D * K` (subtract the two
resolvent identities). The contraction hypothesis `beta < alpha` at
`beta = kappa_0|k|^{-1}`, `alpha = (lambda_0/2)|k|` is exactly the smallness threshold
`eq:P10a-star` combined with `|k|^{-1} <= 1 <= |k|` -- the source's own observation
(`rem:P10a-uniq-scope`) that `beta/alpha = kappa_0/(mu|k|^2)` is the *same* quantity
`eq:P10a-star` was chosen to make less than `1`.

## Compatibility notes
**Finding M1: the source's conclusion needs a hypothesis the source does not carry.**
`thm:P10a-uniqueness` concludes equality at **every** nonnegative time. That is not derivable from
`ass:P10a-resolvent` and is false at those hypotheses: clause (ii) is an almost-everywhere identity
and clause (i) is a bound, so redefining `R_1` at a single point preserves both clauses and breaks
pointwise equality. The source's step "taking the supremum over `t >= 0`" is where the slip
happens -- the inequality is available only for a.e. `t`, so the argument delivers a contraction of
the *essential* supremum and hence `D = 0` a.e. Both forms are formalized: the a.e. one at the
source's hypotheses, and the pointwise one with `ContinuousOn` on `[0,infinity)` added for both
resolvents. Human gate GATE-B answered CONT (2026-08-19): keep the literal conclusion and disclose
the added hypothesis.

**The mode quantifier.** The source fixes `k` and states the theorem for two functions of time
satisfying clauses (i) and (ii) *at that mode*; both Lean statements take the landed all-modes
predicates `ResDecay`/`ResIdent` instead, as the blueprint prescribes, so they assume both clauses
at every nonzero mode. That is formally more than the source asks and is recorded in both rows. It
costs nothing at the intended call site, where the pair comes from `thm_P10a_existence`, which
supplies the all-modes form; a consumer holding only single-mode data would have to extend it (for
example by `perturbativeRes` at the other modes) before applying either statement.

**The contraction is iterated, not taken once in the essential supremum.** The source contracts
`esssup norm of D` directly. Here the pointwise bound `N` that clause (i) already supplies is
iterated to `norm of D t <= (beta/alpha)^n N` for a.e. `t`, for every `n`, and
`(beta/alpha)^n -> 0`. This is not stylistic: the iteration applies its majorant to the
**commuted** convolution `D * K = K * D` (`causalConv_comm`, pointwise and hypothesis-free), where
the `D` factor is evaluated at the integration variable in `(0,t]`, so no null set has to be
transported through the reflection `tau |-> t - tau`.

**No bridge to the Gaussian tree**: nothing here *uses* `Volterra.ModelKernelBound`,
`Volterra.eps0`, `rhoNeumann` or `volterraSolution_unique` (`rem:P10a-no-bridge`), and nothing
imports `Volterra/GaussianKernel.lean`, `Volterra/GaussianMain.lean` or
`Volterra/Uniqueness.lean`, even transitively. As on `Perturbative/Kernel.lean`'s page, the
guarantee is a use-site one -- `ModelKernelBound` and `eps0` are in the transitive closure through
`Resolvent/Reduction` -- and what rules out a bridge is that the two kernel hypotheses are provably
incompatible. In particular this is a *different* uniqueness statement from
`Volterra/Uniqueness.lean`'s `volterraSolution_unique`, which identifies solutions of the
Gaussian-kernel equation, not resolvents.

## Downstream users
None yet. Uniqueness is a second, independent question from existence
(`rem:P10a-uniq-scope`): nothing in the P10a construction consumes it, and no landed P10-P15
statement needs the resolvent identified rather than merely exhibited.

## Page status: why `partial`, not `production`
`eq_zero_ae_of_causal_fixed_point` and `perturbativeRes_unique_ae` take no undischarged hypothesis:
the former's `beta < alpha` etc. are generic and trivially satisfiable, and the latter's
`ResDecay`/`ResIdent` bundle is discharged for the concrete instance `perturbativeRes`
(`Kernel.lean`'s `resDecay_perturbativeRes` / `resIdent_perturbativeRes`), so both are the
reusability case, not a gap. `perturbativeRes_unique_of_continuousOn` -- the declaration carrying
the source's own label -- is different: it additionally demands
`ContinuousOn (fun t => Res t k) (Set.Ici 0)` for both resolvents, and **no proof that
`perturbativeRes` is continuous exists anywhere in this repo** (checked by search, not merely by
omission). Nothing here reveals whether the theorem is ever applied to a genuine instance, which is
exactly the criterion's GAP case (`scripts/check_page_status.py`'s own worked precedent is
`Limit/Domination.lean`, demoted on the identical shape: a hypothesis with a witness only for a
degenerate case is treated as ungiven). Found at the P10a audit; not present in the formalizer's
original landing.

## Deferred tasks
Proving `perturbativeRes` continuous on `[0,infinity)` at each mode (a routine uniform-limit
argument -- `neumannSum`'s partial sums are continuous and converge locally uniformly by the
Erlang majorant `norm_convPow_le`) would discharge `perturbativeRes_unique_of_continuousOn`'s
hypothesis for the packet's own instance and let this page return to `production`; filed as
`_formalization/deferrals.yaml#MATH-P10a-uniqueness-continuity-witness`. A consumer that needs the
resolvent identified pointwise from `ass:P10a-resolvent` alone -- with no added continuity
hypothesis at all -- is not served by either form here; that residual scope question is
`_formalization/deferrals.yaml#MATH-P10a-uniqueness-ae`. The abstract section
(`eq_zero_ae_of_causal_fixed_point` and the four lemmas it is built from) is Landau-damping-free
and moves to `AnalysisBase` with `_formalization/deferrals.yaml#PROM-P10a-neumann`.
