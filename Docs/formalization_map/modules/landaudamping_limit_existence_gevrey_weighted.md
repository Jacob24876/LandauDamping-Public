---
module_path: LandauDamping/Limit/Existence/Gevrey/Weighted.lean
import_path: LandauDamping.Limit.Existence.Gevrey.Weighted
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - gevrey
  - envelope
  - sobolev-gevrey-weight
---

# `LandauDamping/Limit/Existence/Gevrey/Weighted.lean`

P20b **Layer G4a** — the Sobolev–Gevrey weight that `GlobalData13` is stated at is strictly beaten
by the constructed limit's Gevrey envelope. Blueprint item 52 and the constants it needs. This is
the single estimate `Gevrey/Fields.lean` reads all three of `GlobalData13`'s solution-side fields
off, so it is stated once here and spent three times there.

## Main definitions

- `gevUpgradeGap` — `delta(tau) = (Pp.lam1 - lam Pp tau)/2`, the decay rate item 52 delivers. This
  is the blueprint's literal stated constant, unchanged.
- `gevUpgradeRadius` — `lam'(tau) = (3 . Pp.lam1 + lam Pp tau)/4`, the radius this module
  instantiates `Gevrey/Closure.lean` (item 50) at. Its surplus over the weight's own radius is
  `3 delta(tau)/2`: one `delta(tau)` for the conclusion and a spare `delta(tau)/2` for the Sobolev
  factor. See "The radius" below.
- The polynomial absorption constant is imported from the low-dependency `Limit/PolyGevAbsorb.lean`; item 52's
  constants reuse it unchanged.
- `gevLimitMomentConst` — item 50's Gevrey constant at the working radius and order `alpha`:
  `G_in + |t - t0| . C_gev(lam'(tau), T, alpha)`. Affine in the **elapsed** time against an
  **absolute**-horizon constant, inherited verbatim from `Gevrey/Closure.lean`.
- `gevWeightedMomentConst` — the constant of the pointwise weighted-moment bound: the previous one
  times `polyGevAbsorbConst` at rate `delta(tau)/2`.
- `gevWeightedDerivConst` — item 52's `C_w`: the Leibniz constant of the landed
  `FieldTrace.norm_iteratedCoordDerivX_weightMul_le` (`#Iic . 2^q . symbolDerivConst q`) against the
  full truncated sum of `gevWeightedMomentConst`. **Uniform in the mode `k` and in the fibre point**,
  which is the shape all three `GlobalData13` fields need.
- `gevAbsWeightedMomentConst`, `gevAbsWeightedDerivConst` — the same two at a **hypothesized**
  Gevrey envelope `Ghat` in place of item 50's `gevLimitMomentConst`. `gevWeightedMomentConst` is by
  definition `gevAbsWeightedMomentConst` at `Ghat := gevLimitMomentConst ... alpha`; the derivative
  constants differ, because a hypothesized envelope is uniform in `alpha` and so the truncated sum
  collapses to `#{|alpha| <= floor Pp.m}` times it rather than staying a sum.

## Main theorems

- `gevUpgradeGap_pos`, `gevUpgradeRadius_nonneg`, `gevUpgradeRadius_lt_lam1` — the two radius
  hypotheses `Gevrey/Closure.lean` asks for, at `0 <= tau`, from the landed
  `LandauDamping.lam_pos` and `LandauDamping.lam_lt_lam1`.
- `gevUpgradeRadius_sub_gap` — the bookkeeping identity the whole absorption runs on:
  `lam'(tau) - delta(tau) - lam Pp tau = delta(tau)/2`.
- Imported `polyGevAbsorbConst_nonneg`, together with `gevLimitMomentConst_nonneg`,
  `gevWeightedMomentConst_nonneg`, and `gevWeightedDerivConst_nonneg`, supplies the constants'
  nonnegativity.
- `gevAbsWeightedMomentConst_nonneg`, `gevAbsWeightedDerivConst_nonneg` — the abstract constants'
  positivity lemmas, at `0 <= Ghat`.
- `weighted_gevBound_le` — **the workhorse**, item 52's `alpha`-wise content, stated at a free field
  carrying the Gevrey envelope at the working radius as a hypothesis:
  `Psi_{sigma+1,lam(tau),s}(k,eta) . ||b(k,eta)|| <= Ghat . K . e^{-delta(tau)<k,eta>^{s}}`.
- `weighted_momentOf_picardLimitZero_le` — the same at the constructed limit, with item 50 supplying
  the envelope. One line: the concrete constant is the abstract one at item 50's constant.
- `pointwise_weighted_moment_le` — **blueprint item 52**: the same bound after a Leibniz step, for
  every coordinate multi-derivative `d_eta^beta` of total order at most `floor Pp.m`, with a
  constant independent of the mode and the fibre point.
- `pointwise_weighted_gevBound_le` — **blueprint item 52 at a free field**, at a Gevrey envelope
  uniform in the multi-index; the form GATE P20b-F branch (F-iii) instantiates at the glued global
  solution. Not an instance of the line above, nor vice versa — see the constants above.

## Mathematical role

This is the step that turns Part B's Gevrey envelope into `S3RegX`'s decay conjuncts. Item 50 gives
`||a_alpha(t,k,eta)|| <= G_alpha e^{-lam'<k,eta>^{s}}`; `GlobalData13`'s weight contributes
`<k,eta>^{sigma+1} e^{lam Pp tau . <k,eta>^{s}}`. Two `LDParameters` facts make the product decay:

1. the two exponentials are at the SAME exponent `Pp.s`, so they combine directly and the surviving
   exponent is `-(lam' - lam Pp tau)<k,eta>^{s}` -- a pure RADIUS gap, with no exponent traded
   (`MATH-MAIN-same-exponent`; before that repair this step read
   `<k,eta>^{Pp.s} <= <k,eta>^{Pp.sstar}` and cost the exponent gap, and it now closes by
   `le_rfl`);
2. `0 < lam Pp tau < Pp.lam1` at `0 <= tau` makes that surplus positive;
3. `Pp.s <= 1` (`LandauDamping.s_le_one`) is what the landed weight derivative bound
   `FieldTrace.norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le` asks for, so the Leibniz
   step is available at every order.

The Leibniz step itself is **not** re-proved here: `FieldTrace.norm_iteratedCoordDerivX_weightMul_le`
is landed, and its two hypotheses are free at the constructed limit —
`Limit.isVelocityMomentFamily_momentOf` for the naming predicate and Part A's item 32
`Limit.contDiff_picardLimitZero_fibre` for the smoothness.

## The radius: what this module instantiates, and the correction it made

`Gevrey/Closure.lean` proves items 50 and 51 at **every** `0 <= lam' < Pp.lam1`, quantified rather
than chosen, and its docstring predicted that Layer G4 would instantiate at the **midpoint**
`(Pp.lam1 + lam Pp tau)/2`, for which the surviving gap is exactly item 52's stated
`(Pp.lam1 - lam Pp tau)/2`.

**That prediction was measured short here.** It was computed against the weight's *exponential* leg
alone; `GlobalData13`'s weight is `sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s`, i.e. that
exponential **times the Sobolev factor** `<k,eta>^{Pp.sigma+1}`, with `Pp.sigma > b + d + 10`. At
the midpoint the entire radius surplus is already committed to the stated gap, so nothing is left
to bound the polynomial and the estimate fails. `gevUpgradeRadius` is the **three-quarter point**
instead: surplus `3/2` times the gap, of which `delta(tau)/2` absorbs `<k,eta>^{Pp.sigma+1}` through
`Analysis.rpow_mul_exp_neg_rpow_le`.

**Item 52's stated conclusion is unchanged** — only the internal radius moved, and it moved inside
the range items 50–51 already cover, so nothing landed had to be restated. That is exactly the
benefit `Gevrey/Closure.lean`'s parametric statement was chosen for. Register entry
`DEC-P20b-gevrey-gradient-radius` is **closed** on this measurement, on its trigger's second branch
("or lands at some other radius, in which case that radius and its reason are recorded here").

## Two times, not one

The statements carry a **field time** `t`, constrained to the Picard window `[t0 - r, t0 + r]`
because that is what item 50 needs, and a **radius time** `tau`, constrained only by `0 <= tau`
because that is what `lam_lt_lam1` needs. The blueprint states item 52 at the diagonal `t = tau`;
this is a conservative generalization, and it is what blueprint item 56 consumes — under GATE
P20b-F's decided branch (F-i) the field is read at the clamped time `windowClamp t0 r tau` while
the weight is read at `tau` itself, so the two times genuinely differ at the interval's right
endpoint. No hypothesis is added: the blueprint's single `tau` had to satisfy both constraints
already.

## Interval and regime

Every `d`; the graded Picard setup's window `[t0 - r, t0 + r]` about an arbitrary base time `t0` for
the field time; `[0, infinity)` for the radius time; the truncated multi-index range
`multiIndexLeDeg d floor(Pp.m)`; the Gevrey exponent of both the envelope and the weight is
`Pp.s`, which `LDParameters` pins to `(1/3, 1]`; the Sobolev order is `Pp.sigma + 1`, matching
`GlobalData13.hreg` exactly.

## Downstream users

`Gevrey/Fields.lean` (blueprint items 53–56), which spends this estimate once per `GlobalData13`
field — the concrete forms at `Limit.picardLimitZero`, the `..._gevBound_le` forms at a free field.
`Gevrey/FieldsGlobal.lean` (GATE P20b-F branch (F-iii)) reaches the latter at the glued global
solution.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **No `alignment:` rows are owed.** Blueprint item 52 carries `label: —`; it is an estimate about
  the weight `GlobalData13` is stated at, not a restatement of a labelled source statement. The
  labelled statements it serves are P13's H34/H35/H36, and those are *field positions in
  `GlobalData13`'s Lean signature rather than labels in the source tex* — the precedent recorded on
  `landaudamping_limit_admissible.md` and applied again at
  `landaudamping_limit_existence_gevrey_envelope.md` for item 44's "P13 H31".

## R2 — the same-exponent datum migration (`MATH-MAIN-same-exponent`, closed 2026-09-04)

Every Gevrey exponent this module used to state at `P.sstar` is now `P.s`, the exponent
`cleanLD.tex` `thm:MV` measures the datum at and states scattering at. The change is a **retype,
not a re-derivation**: the proofs here spend only `0 < exponent` (`LandauDamping.s_pos`) and
`exponent <= 1` (`LandauDamping.s_le_one`), both of which `P.s` satisfies, and no step compares the
two exponents. The equilibrium's own envelope stays at `P.sstar` -- that exponent is the source's
(`ass:P07-f0`) -- and enters the `P.s`-typed chain through `Limit.GevBound.mono_exponent_down`,
which lowers a Gevrey exponent at the same radius and the same constant because `1 <= <k,eta>`.

No statement weakened: at a fixed radius the `P.s` weight is pointwise SMALLER than the `P.sstar`
one, so a `P.s` envelope on a datum is a weaker hypothesis and a `P.s` bound on a constructed
object is a weaker conclusion -- but the datum-side hypotheses and the carrier-side conclusions
move together, and the headline that consumes them is stated at the source's exponent throughout.
