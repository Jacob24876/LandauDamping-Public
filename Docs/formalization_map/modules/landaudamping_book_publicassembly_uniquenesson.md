---
module_path: LandauDamping/Book/PublicAssembly/UniquenessOn.lean
import_path: LandauDamping.Book.PublicAssembly.UniquenessOn
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: EpsilonLimitEquationSetup.unique_against_unregClassOn
    status: partial
    divergence: the horizon- and moment-range-truncated form of the landed same-data uniqueness
      bridge, asserted for a `UnregProfileSolutionOn`/`UnregClassOn` competitor on `Set.Icc 0 T`
      at `|α| ≤ n` rather than for an untruncated `UnregProfileSolution`, with the competitor's
      class taken at the full parameter bundle `P` and reduced inside the proof, and it inherits
          the open residuals of `MATH-P15a-uniqueness-assembly`.
  - label: thm:MV
    declaration: EpsilonLimitEquationSetup.unique_against_unregClassOn_of_envelopes
    status: partial
    divergence: the horizon- and moment-range-truncated form of the landed same-data uniqueness
      bridge, with the competitor's solution-side and equilibrium-side pointwise envelopes taken
      as hypotheses rather than derived from its class, and it inherits the open residuals of
      `MATH-P15a-uniqueness-assembly`.
  - label: thm:MV
    declaration: EpsilonLimitEquationSetup.unique_against_unregClassOn_reduced
    status: partial
    divergence: the horizon- and moment-range-truncated form of the landed same-data uniqueness
      bridge, asserted for a competitor whose class is given at the intermediate moment bundle
      `momentOrderParameters P Q hQ` rather than at the full bundle `P`, and it inherits the open
      residuals of `MATH-P15a-uniqueness-assembly`.
tags:
  - public-api
  - uniqueness
  - epsilon-limit
  - horizon
---

# Public same-data uniqueness, against a horizon-indexed competitor

## Main theorems

- `EpsilonLimitEquationSetup.unique_against_unregClassOn_of_envelopes` — the core: the competitor is a `Limit.UnregProfileSolutionOn` at the reduced bundle `momentOrderParameters P n hn` carrying a `Limit.UnregClassOn` **plus** its two pointwise envelopes (`Sv` at `σ_𝒰`, `Fv` at `q₀+1`), both constants bound outside every quantifier; the conclusion is `coeffMeasure`-a.e. coefficient equality at every `t ∈ [0,T]` on `|α| ≤ n`.
- `EpsilonLimitEquationSetup.unique_against_unregClassOn` — the wrapper for a competitor whose class is given at the **full** bundle `P`; the two envelopes come from `Limit.UnregClassOn.hasPolynomialEnvelopeOn` and `Limit.UnregClassOn.envBound_f0_moment`.
- `EpsilonLimitEquationSetup.unique_against_unregClassOn_reduced` — the wrapper for a competitor whose class is given at an **intermediate** bundle `momentOrderParameters P Q hQ` with `n + q ≤ Q`; this is the form a physical competitor meets, since its retained moment range is a function of `d` alone and not of the free parameter `⌊P.m⌋`.

## Mathematical role

The landed `Limit.EpsilonLimitEquationSetup.unique_against_unregClass` takes an **untruncated**
`Limit.UnregProfileSolution` competitor and opens its proof by restricting it to the horizon and
to the tested moment range. R10's physical competitor is not produced in that shape: what the
construction builds is a `Limit.UnregProfileSolutionOn` on `[0,T]` together with a
`Limit.UnregClassOn`, so the caller cannot meet the landed hypothesis. This module states the same
bridge directly against that data — the two opening `let` lines of the landed proof become the
statement, and everything from `Limit.EpsilonLimitEquationSetup.exists_unregClassOn_limit` onward
is reused verbatim.

**Additive.** The landed untruncated theorem is not edited and is re-derivable from this one by
`Limit.UnregProfileSolution.restrictOn` / `Limit.UnregClass.restrictOn`.

**Which bundle the competitor's class is asserted at, and why there are three statements.** The
blueprint's draft signature asserted the class at the reduced bundle
`Limit.momentOrderParameters P n hn`, and that shape is unusable on its own: the solution-side
envelope `Limit.UnregClassOn.hasPolynomialEnvelopeOn` costs `n + q ≤ ⌊P.m⌋` velocity moments,
because the Sobolev sup trace spends `q > d/2` of them, and `Limit.floor_momentOrderParameters_m`
makes that budget read `n + q ≤ n` at the reduced bundle — i.e. `q ≤ 0`, which contradicts
`d < 2q`. The same is true of the equilibrium-side envelope `envBound_f0_moment`.

The resolution is to make the two envelopes **hypotheses** of the core statement
(`…_of_envelopes`), which is then stated at the reduced bundle with no false budget, and to
supply two wrappers for the two ways a caller can meet them. `…unique_against_unregClassOn` takes
the class at the full bundle `P`. `…_reduced` takes it at an intermediate bundle
`momentOrderParameters P Q hQ` with `n + q ≤ Q`; that is the form R10's **physical** competitor
meets, because the retained moment range a physical competitor's velocity-weight budget supports
is a function of `d` alone, while `⌊P.m⌋` is a free parameter of the public theorem. The
reduction composes on the nose: `momentOrderParameters` overwrites only the `m` field, so
`momentOrderParameters (momentOrderParameters P Q hQ) n hn` *is* `momentOrderParameters P n hn`.

## Interval and regime

`t ∈ Set.Icc 0 T` with `0 ≤ T`; moment range `|α| ≤ n` with `d/2 < n`, `n ≤ ⌊P.m⌋` and
`n + 2 + q ≤ ⌊P.m⌋`; `d < 2q`. The conclusion is `coeffMeasure`-a.e. equality of the mixed
coefficient fields, not pointwise equality.

## Downstream users

None yet. This is the bridge R10 item 20.3/20.4 threads: `h0` is the coefficient-level "same
initial datum" antecedent that `Limit.initial_coefficients_eq_of_physical_eq` is meant to supply
from a physical hypothesis on `F'`.

## Compatibility notes

- The competitor's two envelopes come from `Limit.UnregClassOn.hasPolynomialEnvelopeOn` and
  `Limit.UnregClassOn.envBound_f0_moment`
  (`LandauDamping/Limit/EpsilonLimit/HkmClass/ClassOnEnvelope.lean`) at the bundle `P`, mirroring
  the landed proof's use of the untruncated class's own envelopes.
- `Limit.UnregProfileSolutionOn.reduceMoments` leaves `a` and `f0` definitionally unchanged, so the
  statement quantifies over `V.a`/`V.f0` while the proof works with the reduced solution; no
  transport lemma is needed for that step.
- Source implementation pending Lean validation, as for the untruncated sibling.

## Deferred tasks

- `MATH-P15a-uniqueness-assembly` — inherited verbatim: the uniqueness core this bridge calls
  (`Limit.unregOn_uniqueness_of_envelopes`) still rests on that entry's open residuals, so this
  theorem is exactly as conditional as the landed one.
- `MATH-R10-physical-class-order` — the class order at which the competitor is tested is the
  strengthened `σ_𝒰`, not the source's displayed order.
