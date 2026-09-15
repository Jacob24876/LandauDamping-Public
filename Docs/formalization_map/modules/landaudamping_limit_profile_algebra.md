---
module_path: LandauDamping/Limit/Profile/Algebra.lean
import_path: LandauDamping.Limit.Profile.Algebra
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: cor:P15-field-appl
    declaration: shearDot_sub_field
    status: partial
    divergence: "Stated pointwise in the frequency `(k, eta)`, with two summability hypotheses.
      `shearDot` is a `tsum`, so a non-summable family makes it Mathlib's junk value `0`; the
      hypotheses are needed for the subtraction identity to be TRUE, not merely to prove it, and
      they live at a point. The source's linearity step is an identity of functions."
  - label: cor:P15-field-appl
    declaration: shearDot_sub_data
    status: partial
    divergence: "Same pointwise statement and same summability discipline as `shearDot_sub_field`,
      in the second slot of the shear pairing."
  - label: prop:P15-cauchy
    declaration: regQuad_sub_regQuad
    status: partial
    divergence: "The five-term bilinear-difference display of `prop:P15-cauchy`'s proof, term for
      term and in the source's own order, but stated **pointwise in `(k, eta)`** rather than as an
      identity of coefficient fields, because `shearDot` is a `tsum` and the five summability
      hypotheses that make the regrouping non-vacuous are statements at a fixed frequency. The
      linearity of the field in its datum is the landed `FieldTrace.fieldCoeff_sub`, whose
      hypothesis package (`0 < eps`, fibre measurability, `MixedCoeffL2` at both arguments) is
      threaded through unchanged."
  - label: prop:P15-cauchy
    declaration: regBg_sub_regBg
    status: partial
    divergence: "The background half of the same display, again pointwise in `(k, eta)` for the same
      reason, with three summability hypotheses and the landed `FieldTrace.fieldCoeff_sub`'s
      package."
  - label: eq:P15-diff-eqn
    declaration: diffLin
    status: partial
    divergence: "`Lin(t)[h]`'s three terms are quoted from the source term for term, each carrying
      `eq:reg-profile`'s minus sign; the blueprint's `eps'` parameter is dropped because no term of
      `Lin(t)[h]` mentions it -- every `S_eps` here carries the index `eps`."
  - label: eq:P15-diff-eqn
    declaration: diffRem
    status: proved
  - label: eq:P15-diff-eqn
    declaration: diff_hasDerivAt
    status: partial
    divergence: "The difference equation is derived at the top moment `alpha = 0` only. The
      general-`alpha` form is AVAILABLE -- Layers S/M make every moment explicit -- and what stops
      this declaration from stating it is only that the five-term regrouping was written at
      `alpha = 0`; extending it is bookkeeping, not new mathematics, and is deliberately out of
      scope so that the bilinear-difference algebra stays at one multi-index. The statement is also
      pointwise in `(k, eta)`, inheriting the eight summability hypotheses of
      `regQuad_sub_regQuad` and `regBg_sub_regBg`. Nothing about the `alpha = 0` statement is
      conditional -- not even on `GATE-E`, because `regQuadMoment_zero` is unconditional."
tags:
  - landau-damping
  - p15
  - bilinear-difference
  - gronwall-input
---

# `LandauDamping/Limit/Profile/Algebra.lean`

P10 Layer B: linearity of the shear pairing, the five-term bilinear difference of
`prop:P15-cauchy`'s proof, and `eq:P15-diff-eqn`'s `Lin`/`Rem` split as a theorem.

## Main definitions

- `shearTerm` — the `l`-th summand of `shearDot t E u` at a fixed `(k, eta)`, named so that every
  summability hypothesis below is a statement about one explicit family rather than an unfolded
  `tsum` body.
- `diffLin` — `Lin(t)[h]`, the part of the difference equation linear in `h = b - b'`: the source's
  own three-term list, each carrying `eq:reg-profile`'s minus sign.
- `diffRem` — `Rem(t)`, the regularizer-difference remainder, built purely from `b'`.

## Main theorems

- `shearDot_eq_tsum_shearTerm`, `shearDot_sub_of_shearTerm` — the naming bridge and the single
  splitting lemma items 11 and 12 run on.
- `shearDot_sub_field`, `shearDot_sub_data` — bilinearity of the shear pairing, in each slot.
- `regQuad_sub_regQuad` — the **five-term bilinear-difference display**, term for term and in the
  source's order.
- `regBg_sub_regBg` — the two-term difference of the background terms.
- `diff_hasDerivAt` — `eq:P15-diff-eqn` at the top moment, derived rather than assumed: a theorem
  about any two solutions of the coefficient-side equation, with no hypothesis bundle carrying the
  equation anywhere.

## Mathematical role

`prop:P15-cauchy`'s proof subtracts two regularized profile equations at two different regularizer
indices and regroups the difference into a part linear in `h` and a remainder built purely from
`f_{eps'}`. Writing `A(eps, E, c) = S_eps(E . D_t S_eps c)`, the five terms telescope through five
intermediate lattice sums `A_1 ... A_5`:

```
T1 = sigma_eps (A1 - A2),   T2 = sigma_eps (A2 - A3),   T5 = sigma_eps (A3 - A4),
T3 = sigma_eps (A4 - A5),   T4 = (sigma_eps - sigma_eps') A5,
```

so the sum is `sigma_eps A1 - sigma_eps' A5`, which is the difference. **Five** summability
hypotheses, one per intermediate sum, is therefore not an artefact — it is the count the telescope
forces.

## Downstream users

`prop:P15-cauchy` / `prop:P15a-cauchy-repaired`'s Grönwall (P15a Layer H, not yet written): the
`C_T |h| + |Rem|` shape is available because `diffLin` and `diffRem` make "what is linear in `h`"
visible in the type rather than asserted in prose.

## Compatibility notes

- **Blueprint item 9 is already landed and is cited, not restated.** `FieldTrace.fieldCoeff_sub`
  (`Base/FieldTrace/FieldBound/Assembly.lean`, milestone `M013`), through
  `FieldTrace.densityTrace_sub` and `FieldTrace.Jeps_sub`. Its hypothesis shape is `0 < eps` + fibre
  measurability + `MixedCoeffL2` at both arguments rather than the blueprint's integrability
  binders — a stronger, already-standard package, and the one every consumer in this development
  already carries. The blueprint's own reuse note asked for exactly this check.
- **Summability makes the statements true, not merely provable.** `shearDot` is a `tsum`, hence
  total: a non-summable family would make both sides `0` and the identity vacuously true in a way
  that silently breaks the five-term regrouping. That is why every statement here is pointwise in
  `(k, eta)` and why `shearTerm` exists — so that no hypothesis hides a vacuous case behind an
  unfolded `tsum` body.
- `diffLin` drops the blueprint's `eps'` parameter: `Lin(t)[h]`'s three terms are
  `F_eps[h].grad_v f^0`, `F_eps[f_eps].D_t S_eps h` and `F_eps[h].D_t S_eps f_{eps'}`, and the
  regularizer index on every `S_eps` is `eps`. Carrying an unused parameter would have been the only
  alternative.
- `diff_hasDerivAt` uses `regQuadMoment_zero`, which is unconditional, so the `alpha = 0`
  difference equation does **not** inherit `GATE-E`'s license.

## Deferred tasks

- ~~The general-`alpha` five-term regrouping.~~ **Done 2026-08-21**, as this module predicted, in
  `LandauDamping/Limit/Profile/AlgebraMoment.lean` (P15a Layer H-E items 47–48):
  `regQuadMoment_sub_regQuadMoment`, `diffLinMoment` / `diffRemMoment` and
  `diff_hasDerivAt_moment` are the general-`alpha` forms, and `diffLinMoment_zero` /
  `diffRemMoment_zero` check them against the `alpha = 0` declarations here. `regBg_sub_regBg`
  needed no extension — it was already general in `g`. Nothing on this page changed.
