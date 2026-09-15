---
module_path: LandauDamping/Limit/Existence/MomentEnvelope.lean
import_path: LandauDamping.Limit.Existence.MomentEnvelope
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: lem:P00-Smap
    declaration: envBound_sepsMoment
    status: partial
    divergence: "The `S_eps` half of the label at **every velocity moment** rather than at the
      field itself, and in the pointwise envelope on the coefficient carrier rather than in `X_*`.
      The constant is the honest Leibniz sum `Limit.sepsMomentEnv` and is `eps`-FREE, which is
      stronger than the label's `C_{eps,T}` in that respect."
  - label: lem:P00-Smap
    declaration: envBound_dtMoment_sepsMoment
    status: partial
    divergence: "The `D_t S_eps` half of the label at every velocity moment, in the pointwise
      envelope rather than in `X_*`. The constant `Limit.dtSepsMomentEnv` is `O(1/eps)` and the
      whole `eps`-dependence sits in the single `gamma = 0` summand, as
      `MATH-P18-sepsMoment-gain-N` records for the `L^2` side. The one-step-lower budget is taken as
      a parameter `R` rather than summed, which is a performance measure and a strengthening (any
      bound serves)."
tags:
  - landau-damping
  - p20
  - reg-profile
  - existence-theory
  - gate-p20b
  - moment-hierarchy
---

# `LandauDamping/Limit/Existence/MomentEnvelope.lean`

GATE **P20-B** branch **(B-γ)**, second half: the **per-order envelope calculus** the truncated
moment hierarchy runs on. The pointwise-envelope counterpart of `Limit/Smoothing/MomentSum.lean`'s
`L²` estimates, at every multi-index rather than at order zero only.

## The two mechanisms, and where each is spent

The moment operators are Leibniz sums, and the whole content is which factor pays for the bracket
order that `D_t` spends:

* **`S_eps`'s derivatives are bounded outright.** `Nonlinear.sepsDerivSymbol eps gamma` satisfies
  `|pi_gamma| <= Sigma^{(|gamma|)}` with **no** bracket weight, so `Limit.sepsMoment` costs only the
  Leibniz combinatorics.
* **The streaming bracket is paid twice over, differently at `gamma = 0` and `gamma != 0`.** At
  `gamma != 0` the symbol itself pays (`eq:P08-symbol-pays`), at the `eps`-free price
  `Sigma^{(|gamma|)} <t>`. At `gamma = 0` there is no derivative to pay with and the Gaussian gain
  `<k,eta> sigma_eps <= eps^{-1}` does it instead. **That single summand is where the whole
  `eps`-dependence of the hierarchy sits.**

Neither mechanism exists at `eps = 0`.

## Main definitions

- `sepsMomentEnv` — the Leibniz constant of `Limit.sepsMoment` in the envelope,
  `Lambda(alpha, S) = sum over gamma <= alpha of C(alpha,gamma) Sigma^{(|gamma|)} S(alpha-gamma)`.
  `eps`-free.
- `dtSepsMomentEnv` — the constant of `D_t S_eps` at order `beta`, `O(1/eps)`. Takes the
  one-step-lower budget as a parameter `R` rather than summing over `i`: the caller has a finite
  range and can supply a max, and it keeps `Sigma^{(.)}` — a `Finset.fold max` — out of the unifier.

## Main theorems

- `jbr_le_jbr_of_abs_le` — the Japanese bracket is monotone in `|t|`, so one horizon constant serves
  the whole two-sided interval.
- `abs_dtSymbol_mul_abs_sepsDerivSymbol_le` — **the mathematical content of the module**: the
  streaming symbol against a Gaussian-symbol derivative, bounded by
  `((1+T) eps^{-1} + <T>) Sigma^{(|gamma|)}` with **no bracket left over**. The two cases are paid
  by different mechanisms; collecting them under one constant costs `Sigma^{(0)} = 1` at
  `gamma = 0` and nothing elsewhere.
- `sepsMomentEnv_nonneg` — positivity of the Leibniz sum. (The companion `le_sepsMomentEnv`, that
  the constant dominates the budget at its own index, was named on this page but never declared;
  removed at the P20b Part A close, where the `gamma = 0` term's role is carried instead by
  `Limit.sepsMomentEnv_le_of_order` in `Existence/Budget.lean`.)
- `envBound_sepsMomentTerm`, `envBound_sepsMoment` — one Leibniz term, and the whole moment family.
- `envBound_add_aux` — a two-term envelope combination stated abstractly. Purely arithmetic and a
  **performance measure**: with the two sides inlined, `linarith` on the assembled goal exceeds the
  heartbeat budget.
- `envBound_dtSymbol_mul_sepsMomentTerm`, `envBound_dtMoment_sepsMoment` — the composite
  `D_t S_eps` at every order, **at the same `q0`**: no order is lost.

## Mathematical role

The envelope half of the per-order hierarchy that GATE P20-B's discriminator identified as the
missing input. With it, the iterate class can carry a budget `S : (Fin d -> R) -> R` over the
truncated range and see it preserved.

⚠ **What this module does NOT supply, and it is the chunk's residual.** `heqn` at `alpha != 0` needs,
beyond the envelopes, the *identification* of `d_eta^alpha` of the vector field with its `alpha`-th
moment form. The landed route (`Limit.iteratedCoordDerivX_regQuad`, assembled as
`Limit.iteratedCoordDerivX_regQuad_momentOf`) consumes `ContDiff R inf` — all orders at once — and a
finite-order replacement additionally needs the `coordDerivX` fold to commute, which is itself a
smoothness fact. So the truncation moved the residual from the envelopes to the identification; it
did not remove it. Register entry `DEC-P20-moment-construction`.

## Downstream users

None yet. The next chunk, if approved, is the identification at finite order, after which the
hierarchy plus `Limit/Existence/Interchange.lean` closes `heqn` on the truncated range.

## Compatibility notes

- The constants are crude on purpose; a sharp one here would inherit
  `MATH-P18-xlow-cardinality`'s counterexample.
- The import of `LandauDamping.Gevrey.Nonlinear.SymbolPays` is new for the `Limit/` tree and is what
  brings `eq:P08-symbol-pays` into scope; the direction (`Limit/` depending on `Gevrey/Nonlinear/`)
  was already established by `Limit/Smoothing/MomentSum.lean`.

## Deferred tasks

`DEC-P20-moment-construction` (the identification residual), `MATH-P18-sepsMoment-gain-N`
(the `eps`-dependence of the `gamma = 0` summand, same phenomenon on the `L²` side).
