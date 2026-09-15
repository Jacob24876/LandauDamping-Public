---
module_path: LandauDamping/Limit/Existence/MomentEqn.lean
import_path: LandauDamping.Limit.Existence.MomentEqn
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:P10-D-duhamel
    declaration: momentOf_picardLimitZero_duhamel
    source: p10-density-volterra-reduction
    status: proved
  - label: eq:reg-profile
    declaration: momentOf_picardLimitZero_hasDerivAt
    status: partial
    divergence: "The moment equation is delivered on the bounded two-sided window
      `(t0 - r, t0 + r)` rather than on `[0, infinity)`. It holds at EVERY multi-index, not only the
      truncated range the solution concept asks for; the weakening is in the time interval alone,
      and at `(t0, r) = (0, T)` it is the interval the landed order-`0` result already had."
  - label: prop:P00-local
    declaration: exists_regProfileSolutionOn
    status: partial
    divergence: "The solution is produced on the bounded interval `[0, T')` rather than on
      `[0, infinity)`; the global interval needs the a-priori barrier of `MATH-P20-apriori-barrier`
      and the exhausting family of `MATH-P20-basetime-picard`. The caller additionally supplies
      `Set.Ico 0 T' subset Set.Ioo (t0 - r) (t0 + r)`, which the solution concept's anchoring at
      time `0` forces at a nonzero base time and which reduces to `T' <= T` at
      `(t0, r) = (0, T)`."
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - moment-hierarchy
---

# `LandauDamping/Limit/Existence/MomentEqn.lean`

P20b **Layer I7** — `eq:reg-profile` at every truncated `alpha`, and the headline. Blueprint items
35–38.

## What closes here

`Limit/Existence/SolutionOn.lean`'s module docstring lists exactly **one** open field of the local
solution concept at the constructed family: *`heqn` at `alpha != 0`*, recorded as
`DEC-P20-moment-construction`. `momentOf_picardLimitZero_hasDerivAt` supplies it, at every
multi-index — not merely at the truncated ones the structure asks for.

## Main definitions

- `windowClamp` — the nearest point of the window `[t0 - r, t0 + r]`. Used only to extend the
  constructed field off the window; see the compatibility note.

## Main theorems

- `windowClamp_mem`, `windowClamp_eq_self` — the two facts the clamp is used through.
- `momentOf_picardLimitZero_duhamel` — **item 35.** Item 26 at `c := picardLimitZero` — legitimate
  because item 34 puts the limit in the graded class — combined with the landed
  `Limit.picardLimitZero_duhamel`, which says the limit is a fixed point of `Limit.duhamelMapZero`
  at every window time. `Limit.momentOf` sees a field only through its value at the given time, so
  the fixed-point identity transfers to every moment.
- `momentOf_picardLimitZero_hasDerivAt` — **item 36**, and the field that closes
  `DEC-P20-moment-construction`: `eq:reg-profile` at every velocity moment, as a two-sided
  `HasDerivAt` on the open window. `intervalIntegral.integral_hasDerivAt_right` on item 35, with
  interval-integrability and endpoint continuity from the order-`beta` half of item 23's package.
- `exists_regProfileSolutionOn` — **item 37.** All seven components of `RegProfileSolutionOn` at the
  constructed family, plus the pinning `D.a t0 = f^in` and the per-order envelope.
- `exists_regProfileSolutionOn_nondegenerate` — **item 38.** The same with the two nondegeneracy
  conjuncts of the landed `Limit.exists_regProfileRhsZeroSolution_nondegenerate`, at `c t0` rather
  than `c 0` (the datum sits at the base time), read on the bundle's zeroth moment.
  `run_acceleration.md` §7: an inhabitation claim ships with a nondegeneracy theorem or it closes
  nothing.

## Compatibility notes

- ⚠ **A defect in blueprint item 37, disclosed rather than patched.**
  `RegProfileSolutionOn.hvel` and `.hmeas` are quantified over **every real** `t`, while the
  constructed field `Limit.picardLimitZero` is a `Filter.limUnder` whose value outside the window
  `[t0 - r, t0 + r]` is Mathlib's junk limit of a sequence that need not converge — nothing about it
  is measurable. The item's `a := momentOf (picardLimitZero ...)` therefore does **not** satisfy
  `hmeas`. The field landed here is `a s := momentOf (picardLimitZero ...) (windowClamp t0 r s)`,
  the constructed family read at the window's nearest point. On the window — hence on all of
  `Set.Ico 0 T'` under `hcover`, and on a whole neighbourhood of each of its points — the clamp is
  the identity, so `heqn` is unaffected (`HasDerivAt` is local); off the window the field is the
  constant extension, which is measurable and satisfies the naming predicate because it is still a
  value of `momentOf`. **Nothing is weakened:** the conclusion is strictly stronger than the item's
  text on `hvel`/`hmeas` and identical on `heqn`. Same species as item 17's `hzero`.
- **The pinning conjunct is at `t0`, not at `0`** — as blueprint item 37 already records. At
  `t0 != 0` the constructed field's value at `0` is not the datum; the datum sits at `t0`
  (`Limit.picardLimitZero_base_time`). The conjunct delivered is `D.a t0 = f^in`, which is item 34's
  addendum, and at `t0 = 0` it is the original.
- **The covering hypothesis `hcover` is GATE P20b-E's cost 2**, and it is not this development's
  invention: `Existence/SolutionOn.lean` states it verbatim as what the caller must supply, because
  the solution concept is anchored at time `0` by the source. It is satisfiable (`t0 = 0`,
  `0 < T' <= r`) and at `(t0, r) = (0, T)` reduces to `T' <= T`.
- **`hf0hom` is a hypothesis** of items 37 and 38: it is `Limit.EquilibriumClass.hf0hom`, which
  `Limit.MomentData` does not carry. Items 37/38 take it directly rather than requiring a full
  `EquilibriumClass`.

## Downstream users

None yet. Part B (the Gevrey upgrade) consumes item 32's `ContDiff` output and item 33's per-order
envelopes, both from `HiLimit.lean`, rather than this file's bundle.

## Deferred tasks

`MATH-P20-apriori-barrier` and `MATH-P20-basetime-picard` (the exhausting family) remain open and
are what the two `partial` rows above name; `DEC-P20-moment-construction` is closed by
`momentOf_picardLimitZero_hasDerivAt`.
