---
module_path: LandauDamping/Limit/Existence/HiContract.lean
import_path: LandauDamping.Limit.Existence.HiContract
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - picard
  - moment-hierarchy
---

# `LandauDamping/Limit/Existence/HiContract.lean`

P20b **Layer I5, part 2** — the graded contraction. Blueprint item 30 and the two constants it needs:
the Picard increments' moments contract geometrically at **every** velocity-moment order, with a
ratio that does not depend on the order.

## Main definitions

- `rhsMomentLipLow` — the collected coefficient of `Shat_delta(n - 1)` in `rhsMomentLipConst`'s
  collapse: the background leg, the quadratic leg with differenced data at its own lower-order
  coefficient, and — the term that matters — the quadratic leg with differenced *field*, whose whole
  constant `dtTop . Shat(n) + quadLow(n) . Shat(n-1)` lands here. It is that term, growing with the
  order through the solution budget `Shat`, that makes blueprint item 30's per-order ratio unbounded.
- `rhsMomentLipLow_nonneg` — nonnegativity of the above, from the four summands' own nonnegativity.
- `diffBudget` — **a bare name declared twice in this file, deliberately** (the same convention as
  `GevBound`/`EnvBound`'s short-name twins): once free-standing (a second plain `Nat.rec` on the
  total order beside `Limit.momentBudget`, same `max` construction, hence the same two free facts —
  monotone, nonnegative — with three arms: dominate the previous order; dominate `r . Bmom(n+1)` (the
  first increment); dominate `4 . r . LipLow(n+1) . Shat_delta(n)` (the recursion step)), and once as
  `PicardSetupHi.diffBudget`, the free-standing one at the setup's own parameters, seeded at the
  larger of the landed order-`0` increment constant `C_ball . r` and the first graded increment
  `r . Bmom(0)`. One bullet covers both; each is the right declaration for its own namespace.
- `diffBudget_zero`, `diffBudget_succ` — the recursion's defining equations (`rfl`).
- `diffBudget_monotone` — monotone by construction, from the `max`; no hypothesis at all. Declared
  twice (free-standing and as `PicardSetupHi.diffBudget_monotone`), the same convention as `diffBudget`.
- `diffBudget_nonneg` — nonnegative given a nonnegative seed. Declared twice
  (free-standing and as `PicardSetupHi.diffBudget_nonneg`), same convention.
- `diffBudget_first` — the first-increment arm at every order: `r . Bmom(n) <= Shat_delta(n)`.
  Declared twice (free-standing and as `PicardSetupHi.diffBudget_first`), same convention.
- `diffBudget_step` — the recursion arm: `4 . r . LipLow(n+1) . Shat_delta(n) <= Shat_delta(n+1)`,
  stated only at a successor because the recursion does not descend at order `0`.
- `ballConst_mul_le_diffBudget` — `C_ball . r <= diffBudget n` at every order, from the seed and
  monotonicity; the fact that lets the order-`0` ball constant travel to every graded order.

## Main theorems

- `rhsMomentLipConst_le_of_order` — the collapse `L(beta) <= Top . Shat_delta(|beta|) +
  LipLow(|beta|) . Shat_delta(|beta| - 1)`, **with the same `Limit.rhsMomentTop` as the ball
  estimate**: the only term whose differenced factor is the *data* at the top order is the quadratic
  leg with un-differenced field, whose top coefficient is item 15's `Top` verbatim. Everything else
  carries `Shat_delta(0)`, which monotonicity sends to `Shat_delta(|beta| - 1)`.
- `envBound_regProfileRhs_momentOf_sub` — item 11 at the graded class's data, then that collapse.
- `envBound_momentOf_picardIterZero_diff` — **item 30.** Induction on the iterate index, uniformly
  in the multi-index.

## Mathematical role — risk R-A4 fired, and this is the pre-approved repair

The blueprint states item 30 with a per-order ratio `thetaMom n := r . (Top + Low n)`, and its own
risk note R-A4 says: *if `thetaMom n >= 1` for large `n`, this item fails as stated.* **Measured
here: it does.** The Lipschitz constant at order `n` contains the solution budget `Shat(n)` (the
differenced *field* multiplies the un-differenced *data*, and the data's budget is read at order
`n`), and `Shat` grows with the order by construction. At a fixed elapsed radius `r` the product
therefore exceeds `1` for all large `n`, and `D(n) . theta(n)^i` is then not summable in `i` — which
is precisely what item 32 needs it for.

The repair is the one the blueprint pre-approved, verbatim in intent: *"absorb the growth into the
budget instead of the ratio … The budget is not required to be sharp; it is required to be finite at
each order and to give a ratio <= 1/2 at each order."* Here the ratio is the **constant** `3/4`, the
same at every order, and the growth is absorbed by `diffBudget`.

## Compatibility notes

- ⚠ **One deviation from the repair note's own arithmetic, disclosed.** The note writes the ratio as
  `1/2`. A ratio of `1/2` needs `r . Top <= 1/4`; the landed `Limit.PicardSetupHi.htop` — blueprint
  item 24's field verbatim — gives `r . Top <= 1/2`, leaving exactly `1/4` of headroom for the
  lower-order term, hence a realized ratio of `3/4`. Nothing downstream can tell the difference:
  item 32 needs only summability in the iterate index at each fixed order, and both `(1/2)^i` and
  `(3/4)^i` are summable. Choosing `3/4` keeps item 24's field at the constant the blueprint states
  rather than silently tightening a smallness condition.
- **The order-`0` case is the landed contraction, not a special case of this one.** At total order
  `0` the lower-order slot does not descend, so a uniform step would need its own smallness
  condition at order `0`. It needs none, because at order `0` the moments *are* the field
  (`Limit.momentOf_zero`) and the landed `Limit.picardIterZero_diff_env` is exactly the statement,
  with ratio `P.hbase.theta <= 1/2 <= 3/4`. The induction splits on `sum_j beta j = 0` and defers
  that branch. This is why no third smallness field appears on `Limit.PicardSetupHi`.
- **Role check (blueprint §2).** The two elapsed factors are `envBound_intervalIntegral`'s
  `|t - t0| <= r` and the `r` in `diffBudget`'s recursion; both are the elapsed radius. Every
  constant inside `rhsMomentLipLow` sits at the absolute horizon `T`.
- No `alignment:` rows: blueprint item 30 carries `label:—`. The contraction is a construct of the
  existence proof.

## Downstream users

`Limit/Existence/HiLimit.lean` — item 30 is the per-order majorant keystone 1 and its evaluation
companion consume.

## Deferred tasks

None of its own.
