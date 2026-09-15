---
module_path: LandauDamping/Limit/GlobalData/GevWindowRhs.lean
import_path: LandauDamping.Limit.GlobalData.GevWindowRhs
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p23
  - global-data
  - gevrey
  - reg-profile
  - uniformity
---

# `LandauDamping/Limit/GlobalData/GevWindowRhs.lean`

P23 **Layer J**, the enabler the blueprint's item list does not name: the **window-uniform** Gevrey
envelope of `eq:reg-profile`'s *vector field*, paired with the solution's own under one radius and
one constant.

## Main definitions

- `rhsWindowConst` — the window constant: the `Finset.sup'` of `Limit.gevRhsConst`'s values over
  the finitely many covering indices `Finset.range (⌈T⌉₊ + 1)` that `Set.Icc 0 T` can produce
  **and** the finitely many multi-indices of the truncated range, each read at the window's right
  endpoint `T` in the horizon slot.

## Main theorems

- `nonempty_multiIndexLeDeg` — the truncated multi-index range contains `0`. Named because
  `rhsWindowConst` is a `Finset.sup'` over it and `Finset.sup'` takes nonemptiness explicitly.
- `le_rhsWindowConst` — the defining property: every covering index below `⌈T⌉₊` and every
  multi-index of the range is dominated. Two nested `Finset.le_sup'`s.
- `rhsWindowConst_nonneg` — the positivity lemma the house style asks of every named constant:
  `Limit.gevRhsConst_nonneg` at the index `(0, 0)`, carried up by `le_rhsWindowConst`.
- `gevWindowRhs_of_solution` — the deliverable: `∀ T, ∃ lam' G, 0 < lam' ∧ ∀ t ∈ Set.Icc 0 T,
  ∀ α ∈ multiIndexLeDeg d ⌊P.m⌋, GevBound lam' P.sstar G (S.a t α) ∧
  GevBound lam' P.sstar G (regProfileRhs ε W S.f0 t (S.a t) α)`. This is
  `Limit.energy_inequality_of_solution`'s `hgev` slot character for character.

## Mathematical role, and why this module exists at all

`Limit.energy_inequality_of_solution` is `LandauDamping.GlobalData09.energy`'s only supplier, and
it takes its Gevrey slot in a **two-conjunct** form: one radius `lam'` and one constant `G`
bounding, on a whole window `Set.Icc 0 T`, both the solution `S.a t α` *and* the right-hand side
`Limit.regProfileRhs ε W S.f0 t (S.a t) α`. P23 item G2 (`Limit.gevWindow_of_solution`) supplies
the first conjunct.

**Nothing in the tree supplied the second.** Verified by grep before writing: the shape
`GevBound lam' P.sstar G (regProfileRhs ε W S.f0 …)` occurs exactly twice, both times as a binder
of `Limit/GlobalData/Energy.lean`. Without it item J3 cannot inhabit `GlobalData09` at all, so the
blueprint's Layer J is not executable as printed and this module is the repair — an added enabler,
not a weakened statement.

## Why it is not `gevBound_regProfileRhs_of_envBound` applied pointwise

`Limit.gevBound_regProfileRhs_of_envBound` produces, at one time `t` with `|t| ≤ T`, the constant
`Limit.gevRhsConst … (B 0) (gevGradConst … (∑ i, α i) Gf0) B α`, where `B` is the *horizon-graded*
budget `Limit.barrierHi … (glueIndex t) ·`. That constant moves with `t` through the covering index
and with `α` through the multi-index — a `∀ t, ∃ G`, which is the shape `AGENTS.md`'s
constants-uniform-by-type rule forbids and which the energy identity cannot integrate.

Both dependencies are **finite**, which is what makes a uniform constant exist with no monotonicity
input at all:

- the covering index `Limit.glueIndex t = ⌈|t|⌉₊` ranges over `Finset.range (⌈T⌉₊ + 1)` on the
  window — the same observation `Limit.gevWindowConst` runs on;
- the multi-index ranges over the finite `MultiIndex.multiIndexLeDeg d ⌊P.m⌋`.

So `rhsWindowConst` is a `Finset.sup'` over the product of the two, at a **fixed** horizon slot `T`
(`gevBound_regProfileRhs_of_envBound` asks only for `|t| ≤ T`, so the horizon slot does not move
with `t` the way `gevFamilyConst`'s time slot does — there is no residual estimate to make here,
unlike in `Limit.gevWindow_of_solution`). **No monotonicity of `Limit.barrierHi` in the horizon is
used, and none is landed** (`DEC-P22-layerA-gevrey-constant-graded`).

## The radius

`lam' := Limit.gevUpgradeRadius P (max T 0)`, chosen once for the window exactly as in
`Limit.gevWindow_of_solution`, and admissible for both conjuncts because neither `hgrad`'s
constraint `0 ≤ lam' < P.lam1` nor `gevBound_regProfileRhs_of_envBound`'s mentions the time. The
first conjunct's proof is `gevWindow_of_solution`'s content, reproved here rather than quoted,
because the shared constant `max` has to be built against a radius **both** conjuncts are stated at
and that theorem hides its radius behind an `∃`.

The vector field's envelope runs on the *polynomial* envelope `henv` plus the fixed equilibrium's
gradient envelope `GD.hf0gev` — **the solution's own Gevrey envelope is not an input to it**, which
is what makes the whole Tier-3 chain affine rather than a fixed point.

## Interval and regime

Every real `T`, on `Set.Icc (0 : ℝ) T` (vacuous for `T < 0`); the truncated range
`multiIndexLeDeg d ⌊P.m⌋`; the Gevrey exponent `P.sstar`; `0 < ε`, `(d : ℝ) < q₀`, `0 < C_W`,
`γ_W ≥ 1` and `ass:P00-potential`'s decay.

## Page status: `production`, and why

`scripts/check_page_status.py`'s criterion is `production` iff the module assumes nothing open.
`gevWindowRhs_of_solution` takes `henv` and `hgrad`; both are **conclusions** of
`Limit.exists_regProfileSolution_globalData13_unconditional` (its third and tenth), at every
admissible radius and every `tau ≥ 0`, so they are reuse interfaces rather than open
conditionalities — the same test the sibling page
`landaudamping_limit_globaldata_gevwindow.md` applies to its own `hgrad`.

## Compatibility notes

- **No `alignment:` row.** This is a uniformization step over two landed envelopes, not a
  transcription of a source statement, and it is `faithfulness: exact`. The page's `source:` names
  the paper whose `eq:reg-profile` defines the vector field being bounded.
- **`_D` carries a leading underscore**, as in `Limit.gevWindow_of_solution`: the `MomentData`
  bundle is not read, and the binder is kept only so the two theorems take the same argument list.
- **`hSf0` is what lets the conclusion be stated at `S.f0`**, which is the spelling
  `Limit/GlobalData/Energy.lean` uses, rather than at the class's `f0`.

## Downstream users

- `Limit.exists_globalData_of_classes` (`Limit/GlobalData/Assembly.lean`), which feeds
  `gevWindowRhs_of_solution` to `Limit.energy_inequality_of_solution` to obtain
  `GlobalData09.energy`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`; all four declarations are probed in
  `Meta/AxiomsAudit/GlobalData.lean`.
- **Not in the blueprint's item list.** This module is an addition made during execution, recorded
  here and in the P23 report rather than folded in silently. It is an enabler; no statement of the
  blueprint was weakened to accommodate it.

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
