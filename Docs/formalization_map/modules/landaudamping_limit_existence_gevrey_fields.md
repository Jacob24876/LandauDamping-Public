---
module_path: LandauDamping/Limit/Existence/Gevrey/Fields.lean
import_path: LandauDamping.Limit.Existence.Gevrey.Fields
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
  - s3reg
  - global-data
---

# `LandauDamping/Limit/Existence/Gevrey/Fields.lean`

P20b **Layer G4b** — `GlobalData13`'s three solution-side fields, produced from the constructed
limit. Blueprint items 53–56. `Gevrey/Weighted.lean` (item 52) delivers the single estimate all
three are read off; this module spends it three times and packages the result.

## Main theorems

- `contDiff_momentOf_fibre` — every velocity moment of a smooth fibre is itself a smooth fibre, at
  a free field: `Limit.iteratedCoordDerivX_momentOf_chart` and
  `CoordSobolev.contDiff_iteratedCoordDerivX`, moved off the `X d` chart by
  `Limit.contDiff_of_contDiff_chart`.
- `contDiff_momentOf_picardLimitZero_fibre` — the same at the constructed limit, with Part A's
  item 32 supplying the hypothesis. Supplies the measurability side of item 53.
- `integrable_exp_neg_mixedBracket_rpow_chart` — item 41's stretched-exponential majorant read on
  the `X d` chart that `S3RegX` lives on, along `FieldTrace.xToEuclidean_measurePreserving`.
- `integrable_gevrey_of_gevBound` — **blueprint item 53 at a free field** carrying the Gevrey
  envelope as a hypothesis; the form branch (F-iii) instantiates at the glued global solution.
- `integrable_gevrey_picardLimit` — **blueprint item 53**, `GlobalData13.hL2`: the squared weighted
  moment is integrable on the velocity fibre, at every mode and every truncated multi-index. Item
  52's bound squared, dominated by item 41. Stated per mode, so no lattice sum enters.
- `S3RegX_gevrey_picardLimit` — **blueprint item 54**, `GlobalData13.hreg`: the full `S3RegX` bundle
  of the weighted fibre at order `floor Pp.m`. **The first from-scratch `S3RegX` producer in either
  repository** (register entry `MATH-P20-s3regx-no-producer`).
- `S3RegX_gevrey_of_gevBound` — **blueprint item 54 at a free field**, at a Gevrey envelope uniform
  in the multi-index. Not an instance of the line above, nor vice versa: see the note below.
- `weightedCoeffSq_gevrey_of_gevBound_ne_top` — **blueprint item 55 at a free field**, likewise.
- `weightedCoeffSq_gevrey_picardLimit_ne_top` — **blueprint item 55**, `GlobalData13.hfinA`: the
  weighted coefficient functional is finite at every truncated multi-index. **This is where item 40
  is spent.**
- `globalData13_solution_fields` — **blueprint item 56**, GATE P20b-F branch (F-i): the three
  clauses in `GlobalData13`'s own spelling, on `Set.Icc 0 T'`, at the window-clamped family, plus
  the fourth conjunct identifying that family with the constructed solution on `Set.Ico 0 T'`.

## Each of items 53–55 is stated twice, and neither copy is a wrapper

GATE P20b-F branch (F-iii) (`Gevrey/FieldsGlobal.lean`) needs items 53–55 at a field that is **not**
`Limit.picardLimitZero`, so each is additionally stated at a free field carrying the Gevrey envelope
as a hypothesis (`…_of_gevBound`). For `hL2` and `hfinA` the constructed-limit form is then a
one-liner, item 50 supplying the hypothesis. For `hreg` the two are **independent proofs**, and the
reason is the constant: item 50's Gevrey constant is `alpha`-graded, so item 52
(`Limit.pointwise_weighted_moment_le`) carries a *sum* over the truncated range, while a
hypothesized envelope is uniform in `alpha` and `Limit.pointwise_weighted_gevBound_le` carries
`#{|alpha| <= floor Pp.m}` times it.

This is the structural move §−2.5 of the blueprint asked for — state items 52–55 against an abstract
field — **retrofitted after the fact**, at the ~200 lines §−2.7 priced for exactly that. Writing it
first would have cost nothing. The lesson is `run_acceleration.md` §1.1's, one level down.

## Mathematical role

`Gevrey/Weighted.lean` bounds `||d_eta^beta(Psi . fhat)(zeta)||` by
`C_w e^{-delta(tau)<k,zeta>^{s}}`, uniformly in the mode and the fibre point. The three fields are
three different ways of consuming that decay:

- **`hL2` (item 53)** squares it and integrates one fibre, so it needs only item 41
  (`Limit.integrable_exp_neg_mixedBracket_rpow`).
- **`hreg` (item 54)** is the `S3RegX` triple. Its `C^infinity` conjunct is where the two halves of
  P20b meet: the weight's smoothness times **Part A's item 32**
  (`Limit.contDiff_picardLimitZero_fibre`), which is the single fact register entry
  `DEC-P20-moment-construction` identified as missing. `Integrable` and `MemLp . 2` of every
  `d_eta^beta` of order at most `floor Pp.m` are item 52 dominated by item 41, once directly and
  once squared; `MeasureTheory.memLp_two_iff_integrable_sq_norm` is what turns the squared bound
  into the `L^2` conjunct without a separate `eLpNorm` computation.
- **`hfinA` (item 55)** is the only clause that sums over the lattice. The bracket split
  `Limit.half_add_le_mixedBracket_rpow` turns the single decay `e^{-2 delta <k,eta>^{s}}` into the
  **product** `e^{-delta |k|^{s}} . e^{-delta <eta>^{s}}`, after which item 40
  (`Limit.summable_exp_neg_latticeNorm_rpow`) sums the lattice and item 41 integrates the fibre.
  This is item 40's only consumer in the packet.

## GATE P20b-F: which field, on which time set (branch (F-i))

Item 56 states the three fields **only** in the local, clamped-field form on `Set.Icc 0 T'` under
`hcover : Set.Ico 0 T' subset Set.Ioo (t0 - r) (t0 + r)`. The family is
`A tau = momentOf (picardLimitZero ...) (windowClamp t0 r tau)` — the constructed solution read at
the window's nearest point. It is **total**, which is why the three clauses hold at every
`tau in [0, T']` including the right endpoint where the clamp actually bites, and it is why item 52
had to be stated at two independent times.

**Branch (F-ii) is deliberately absent, and that is the gate's decision, not an omission.** (F-ii) —
the same three clauses on all of `Set.Ici 0`, which the clamp genuinely makes available and
unconditionally true — was **refused**: it reads as a global regularity claim for a family that is a
constant extension of the solution outside the window, which is precisely the shape register entry
`MATH-P20a-global-headline-vacuous` exists to flag.

**Branch (F-iii) landed, in `Gevrey/FieldsGlobal.lean`**, once `DEC-P20a-partC-checkpoint` closed on
P20a Part C. It reaches all of `Set.Ici 0` at the *glued* global solution — a field that genuinely
solves `eq:reg-profile` at `alpha = 0` everywhere — and pays for the time set with two graded
hypotheses on the exhausting family that it does not discharge. The two branches are complementary:
this module's item 56 is the unconditional one, on a bounded interval. See
`DEC-P20b-gevrey-fieldset`.

**The fourth conjunct is the disclosure made checkable.** Rather than leaving "the clamped family is
the solution on `[0, T')`" as prose, item 56 concludes it: on `Set.Ico 0 T'`, `hcover` and
`Limit.windowClamp_eq_self` give `A tau = momentOf (picardLimitZero ...) tau` on the nose. That is
also what makes `hcover` load-bearing rather than decorative.

## Interval and regime

Every `d`; the graded Picard setup's window `[t0 - r, t0 + r]` for the field time and
`[0, infinity)` for the radius time (items 53–55); `Set.Icc 0 T'` under `hcover` for item 56; the
truncated multi-index range `multiIndexLeDeg d floor(Pp.m)`; the weight is
`sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s`, matching `GlobalData13.hreg`/`hL2`/`hfinA`
exactly.

## Compatibility notes

- **P13's H34–H36 are field positions in `GlobalData13`'s Lean signature, not labels in the source
  tex.** Blueprint items 53–56 cite them as `label:` values; resolving them against
  `IntakeTex/P13_density_bootstrap_improvement_pedantic.tex` finds no such labels, and the precedent
  is already recorded on `landaudamping_limit_admissible.md` (for H27–H31) and applied again on
  `landaudamping_limit_existence_gevrey_envelope.md` (item 44's "P13 H31"). **No `alignment:` rows
  are therefore owed by this page.** Correction: `landaudamping_gevrey_globalclosure_data.md`'s own
  `alignment:` block carries exactly one row, for `declaration: GlobalData` (the wrapper bundling
  `GlobalData13` with `GlobalDataEner`) at `label: sec:P14-conv` — **not** a per-field row for
  `GlobalData13.hreg`/`hL2`/`hfinA` individually. No page in this repository carries such rows;
  they are not owed anywhere, not merely "elsewhere." Blueprint item 52's `label:` is `—` in any
  case.
- **`GlobalData13` is not constructed here.** These are the three fields' *propositions*, at the
  constructed family, in the structure's own spelling — not a `GlobalData13` term. Building one
  additionally needs P13's other thirty-odd fields, which are a different packet
  (`MATH-P14-improvement-plumbing`).
- **`MATH-P20-gevrey-upgrade` is restated, not closed, by this module.** Its trigger names the three
  fields "produced from a constructed solution" on `Set.Ici 0`; branch (F-i) delivers them on a
  bounded interval, which is the cost the gate priced when it refused (F-ii).
  `Gevrey/FieldsGlobal.lean` (branch (F-iii)) reaches the time set but hypothesizes the family's
  graded regularity, so that entry is restated a second time rather than closed.
- **The entry's advice that "landed items 53–55 can be instantiated at the glued field without
  re-proving anything" was wrong when written, and is now true.** Items 53–55 landed at
  `Limit.picardLimitZero`, not at a free field; substituting a different family needed the abstract
  siblings above. The correction is recorded on `MATH-P20-gevrey-upgrade`.

## Downstream users

- `LandauDamping/Limit/Existence/Gevrey/FieldsGlobal.lean` — GATE P20b-F branch (F-iii) instantiates
  the three `…_of_gevBound` forms at the glued global solution.

The eventual consumer of item 56 itself is whichever packet assembles a `GlobalData13`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Blueprint item 57 (`Limit.enerModulus_picardLimit`, `GlobalDataEner.hmod`) is not written.** It
  was optional at the Part B gate and was skipped by the human running the packet; register entry
  `DEC-P19-ener-modulus` still owns it, and `Limit.gevBound_intervalIntegral_sub`
  (`Gevrey/Closure.lean`) remains its only unconsumed prerequisite.
- **Branch (F-ii) of GATE P20b-F is not written**, deliberately (refused at the gate); branch
  (F-iii) landed separately in `Gevrey/FieldsGlobal.lean`. See `DEC-P20b-gevrey-fieldset`.
- **Discharging branch (F-iii)'s two graded hypotheses is not attempted anywhere**, and is a graded
  continuation of P20a Part C rather than a Gevrey question: `MATH-P20-gevrey-upgrade`.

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
