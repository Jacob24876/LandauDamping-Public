---
module_path: LandauDamping/Volterra/Resolvent/CausalAlgebra.lean
import_path: LandauDamping.Volterra.Resolvent.CausalAlgebra
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: p10-density-volterra-reduction
alignment:
  - label: def:P10-conv
    declaration: causalConv
    status: proved
    divergence: the integration domain is spelled `Set.Ioc 0 t` rather than the source's `[0,t]`,
      matching `Volterra.volterraOp` and the base's Young layer; the two differ by a null set.
      The mode index of the source's kernel is carried by the consumers, not by this definition.
  - label: lem:P10-conv-alg
    declaration: causalConv_integrableOn
    status: proved
    divergence: clause (i), membership half only — `a, c` in `L^1((0,T))` implies `a * c` in
      `L^1((0,T))`. The norm inequality of the same clause is `integral_norm_causalConv_le`.
  - label: lem:P10-conv-alg
    declaration: integral_norm_causalConv_le
    status: proved
    divergence: clause (i), bound half only — the `L^1((0,T))` norm inequality
      `norm of a * c <= norm of a times norm of c`.
  - label: lem:P10-conv-alg
    declaration: causalConv_comm
    status: proved
    divergence: clause (ii), and **stronger** than the source: commutativity is proved pointwise
      at every real `t` with no integrability hypothesis, where the source claims it only almost
      everywhere on `(0,T)`.
  - label: lem:P10-conv-alg
    declaration: causalConv_assoc
    status: proved
    divergence: clause (iii), associativity, almost everywhere on the open interval `(0,T)`
      rather than the source's half-open `(0,T]`; the two restricted measures are equal.
tags:
  - landau-damping
  - volterra
  - resolvent
  - convolution
  - harmonic-analysis
  - promotion-candidate
---

# The causal convolution algebra on a bounded interval (P10 Layer A.1)

## Main definitions
- `causalConv` -- `def:P10-conv`: `(a * c)(t) = integral over (0,t] of a(t-tau) c(tau) dtau`, for scalar functions of one real variable.
- `trunc` -- zero-extension outside `(0,T)`, the single bookkeeping device that moves the bounded interval onto the full line.

## Main theorems
- `causalConv_def`, `trunc_apply`, `trunc_nonpos` -- the three unfolding lemmas.
- `causalConv_eq_zero_of_nonpos` -- `(a * c)(t) = 0` for `t <= 0`, unconditionally; what lets the truncation reduction iterate through nested convolutions.
- `causalConv_comm` -- **`lem:P10-conv-alg`(ii)**, pointwise at every real `t` and with no integrability hypothesis.
- `integrable_trunc`, `memLp_one_trunc`, `integral_norm_trunc` -- the truncation is an `L^1` isometry onto the full line.
- `integral_eq_causalConv`, `causalConv_eq_convolution`, `causalConv_eq_integral_mul` -- the three identifications of the causal integral with a full-line integral for a pair supported in `[0,infinity)`.
- `causalConv_trunc`, `causalConv_causalConv_trunc`, `causalConv_trunc_causalConv` -- truncation does not change the causal convolution inside `(0,T)`, in the bare and the two nested forms.
- `causalConv_eq_young_integrand` -- the pointwise identification with the base's Young integrand.
- `causalConv_integrableOn` -- **`lem:P10-conv-alg`(i)**, membership half.
- `integral_norm_causalConv_le` -- **`lem:P10-conv-alg`(i)**, bound half.
- `ae_integrableOn_causalConv_slice` -- the a.e. slice integrability that `lem:P10-resolvent-solve` and `thm:P10-resolvent-bound`(i) both consume.
- `causalConv_assoc_of_integrable` -- associativity on the full line for globally integrable functions vanishing on `(-infinity,0]`.
- `causalConv_assoc` -- **`lem:P10-conv-alg`(iii)**, associativity a.e. on `(0,T)`.
- `measurable_causalConv` -- (P10a item 1) the causal convolution of two measurable functions is measurable in the evaluation point, by `StronglyMeasurable.integral_prod_right'` on the product-measurable indicator integrand.
- `norm_causalConv_le_ae`, `norm_causalConv_le` -- (P10a item 2) the triangle inequality under the causal integral against an arbitrary integrable majorant of the integrand's norm, with the majorant hypothesis a.e. resp. everywhere on `(0,t]`.

## Mathematical role
Layer A of P10 is an algebra fact, not an estimate: the resolvent solve
(`lem:P10-resolvent-solve`) needs bilinearity, commutativity, associativity and a.e. finiteness of
the causal convolution, and nothing else -- no decay, no smallness, no uniqueness theorem. This
module supplies exactly that, on the bounded interval `(0,T)` the source works over.

The `Ioo`/`Ioc` and bounded/full-line seams are crossed **once**, here, through `trunc`; no later
file in the subtree sees them. That was blueprint risk 2, which named three separate transports as
the place a run loses an afternoon.

The last three declarations are **P10a additions** (items 1-2 of
`_formalization/p10a_resolvent_perturbative.blueprint.md`), carrying no label of their own: they
are the two generic facts the P10a Neumann series needs and the P10 layer never had to state.
`measurable_causalConv` is what supplies `ass:P10a-resolvent`'s "measurable in `t` for each `k`"
clause at the abstract layer, and `norm_causalConv_le` is the single step spent by both the
`eq:P10a-conv-bound` induction and the `eq:P10a-uniq-ineq` contraction. Neither is a fidelity row,
because neither is a statement the source makes.

## Downstream users
`Volterra.Resolvent.resolvent_solve` (`Solve.lean`) consumes `causalConv_assoc`,
`causalConv_comm` and `ae_integrableOn_causalConv_slice`; `Volterra.Resolvent.resConv`
(`Bound.lean`) is definitionally `causalConv` on the mode slices, which is the bridge
`prop:P10-volterra` crosses. `Perturbative/Neumann.lean` consumes `measurable_causalConv` and
`norm_causalConv_le`, and `Perturbative/Uniqueness.lean` consumes `norm_causalConv_le_ae` and
`causalConv_comm`.

## Compatibility notes
Two engines, deliberately. Clause (i) and the slice integrability go through `AnalysisBase`'s
`Volterra.young_convolution_Lp` at `p = 1` (its integrand is `t |-> integral of f(s) g(t-s)`,
which is `causalConv g f` after `mul_comm`), so no new abstract lemma is introduced. Clause (iii)
goes through Mathlib's `MeasureTheory.convolution_assoc`, whose `ConvolutionExistsAt` side
conditions are supplied by `Integrable.ae_convolution_exists` and
`Integrable.integrable_convolution` on the truncations.

This is a **second** causal convolution beside `AnalysisBase`'s half-line
`Volterra.causal_convolution_eq` / `volterra_absorption_Lp`. That duplication is intentional for
now and is the design question the promotion must settle.

## Deferred tasks
Promotion to `AnalysisBase`, merged with the existing half-line causal layer rather than installed
beside it: `_formalization/deferrals.yaml#PROM-P10-causalconv`. That entry enumerates this file's
inventory and was **restated at the P10a landing**, whose items 1-2 (`measurable_causalConv`,
`norm_causalConv_le_ae`, `norm_causalConv_le`) enlarge it; the promotion now also has to carry
`Perturbative/Neumann.lean`, which is defined on top of `causalConv`
(`_formalization/deferrals.yaml#PROM-P10a-neumann`). Nothing else.
