---
module_path: LandauDamping/Limit/GlobalData/GevWindow.lean
import_path: LandauDamping.Limit.GlobalData.GevWindow
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p13-density-bootstrap-improvement
tags:
  - landau-damping
  - p23
  - global-data
  - gevrey
  - reg-profile
  - uniformity
---

# `LandauDamping/Limit/GlobalData/GevWindow.lean`

P23 **Layer G**, items G2 and G2': the two **window-uniform** budgets the `GlobalData` assembly
needs and no earlier layer produced.

## Main definitions

- `gevWindowConst` — the window-uniform Gevrey constant: the `Finset.sup'` of the horizon-graded
  constants over the finitely many covering indices `Finset.range (ceil T + 1)` that `Set.Icc 0 T`
  can produce, each read at the window's right endpoint `T` in the time slot.
- `envWindowConst` — the same for the order-`0` polynomial budget: the `Finset.sup'` of
  `Limit.barrierHi ... (n : R) 0` over that same range.

## Main theorems

- `nonempty_range_ceil_succ` — the covering-index range contains `0`. Named because both window
  constants are `Finset.sup'`s over it and `Finset.sup'` takes the nonemptiness explicitly.
- `gevFamilyConst_mono_time` — the module's only estimate: `Limit.gevFamilyConst` is monotone in
  `|t|`, because it is `sum_alpha (G_in + |t| . gevRhsConst ... alpha)` and every `gevRhsConst` in
  that sum is nonnegative (`Limit.gevRhsConst_nonneg`).
- `le_gevWindowConst`, `gevWindowConst_nonneg` — the Gevrey window constant's defining property and
  its positivity lemma. The latter is `Limit.gevFamilyConst_nonneg` at index `0`, carried up.
- `le_envWindowConst`, `one_le_envWindowConst` — the same two for the budget. Its positivity is
  `1 <= .`, inherited from the `max 1` clamp `Limit.barrierHi` carries at order `0`
  (`DEC-P20-graded-order0-clamp`), and it needs no hypothesis at all.
- `gevWindow_of_solution` — **item G2**. One Gevrey radius and one Gevrey constant for a whole
  window: `forall T, exists lam' G, 0 < lam' and forall t in Set.Icc 0 T, forall alpha in
  multiIndexLeDeg d floor(P.m), GevBound lam' P.sstar G (S.a t alpha)`. This is
  `Limit.enerModulus_of_solution`'s `hgev` slot character for character.
- `envWindow_of_solution` — **item G2'**. `forall T, exists M, forall s, |s| <= T ->
  barrierHi ... (glueIndex s : R) 0 <= M`. This is
  `Limit.volterra_hprofile_of_solution_of_envBound`'s `hSloc` slot at order `0`.

## Mathematical role

`Limit.exists_regProfileSolution_globalData13_unconditional` carries two envelopes whose constants
move with the time: the Gevrey one through `Limit.gevUpgradeRadius P tau` **and**
`Limit.gevFamilyConst ... tau ...`, the polynomial one through
`Limit.barrierHi ... (glueIndex t) ...`. Every consumer that integrates in time needs one constant
for a whole compact window, with the constant bound *outside* the time quantifier
(`AGENTS.md`'s constants-uniform-by-type rule). This module performs that uniformization once for
each envelope.

## Why this is not a monotonicity argument, and why that matters

The obvious route bounds the horizon-graded constant by its value at the largest horizon, which
needs `Limit.barrierHi` to be monotone in `sigma`. **No such theorem is landed** — only
`Limit.barrierHiConst_monotone`, which is monotonicity in the **order** — and none is needed. The
horizon slot is not a real: it is the covering *index* `Limit.glueIndex t = ceil |t|`, a natural
number, and on `Set.Icc 0 T` it ranges over the finite `Finset.range (ceil T + 1)`. A `Finset.sup'`
over a finite range dominates every value the range can take, with no order structure on the
horizon assumed anywhere.

The only genuine estimate that survives is in the **time** slot, which is not finite:
`Limit.gevFamilyConst` is affine in `|tau|` with a nonnegative slope, so evaluating it at the
window's right endpoint dominates it on the window. That is `gevFamilyConst_mono_time`, and it is
four lines.

`DEC-P22-layerA-gevrey-constant-graded` priced the other route ("a local upper bound for
`gevFamilyConst ... tau ...` ... monotonicity bookkeeping", plus a positive lower bound for
`Limit.gevUpgradeRadius P tau` on `[0, T]`). **Neither of those two declarations exists and neither
is needed**; the entry is closed by this module, with the substitution recorded on it.

## Why the radius had to be freed first (P23 item G1)

`Limit.gevUpgradeRadius P tau = (3 . lam1 + lam P tau) / 4` **moves with `tau`**. So the landed
Gevrey clause is a `Limit.GevBound` at a *different radius at every time*, and no single `GevBound`
covers a window — for **radius** reasons, not constant reasons. No amount of constant-bounding
repairs that.

Item G1 (`Limit.gevBound_momentOf_glue_graded_at`,
`Limit/Existence/Gevrey/ClosureGlobalHi.lean`) frees the radius into a bound variable
`0 <= lam' < Pp.lam1`. The chain underneath — `Limit.gevBound_momentOf_of_duhamel` and
`Limit.GevBound.mono_radius` — never mentioned `gevUpgradeRadius`, which entered the landed
statement at exactly three places, so the generalization is strict and costs no new proof line, and
`Limit.gevBound_momentOf_glue_graded` is now its instance. The radius-free clause was propagated as
a further **conclusion** (a strengthening; no hypothesis moved) through
`Limit.globalData13_solution_fields_glued_of_family_gev`,
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev`, its `_unconditional` discharge,
and `Limit.exists_regProfileSolution_globalData13_unconditional` — whose tenth conclusion it is, and
which is exactly this module's `hgrad` hypothesis.

The window then fixes **one** radius, `gevUpgradeRadius P (max T 0)`: admissible because `hgrad`'s
constraint `0 <= lam' < P.lam1` does not mention `tau` at all, positive by `Limit.lam_pos` together
with `Limit.lam_lt_lam1`, and strictly below `P.lam1` by `Limit.gevUpgradeRadius_lt_lam1` at the
clamped horizon `max T 0 >= 0`.

## Interval and regime

`Set.Icc 0 T` for the Gevrey envelope and `{s : |s| <= T}` for the budget, at **every** real `T`.
Negative `T` is admitted: the Gevrey statement is then vacuous (`Set.Icc 0 T` is empty) and the
budget statement is still true (`ceil T = 0`, and `|s| <= T` is unsatisfiable). Every `d`, every
`0 < eps`, every `q0`, `C_W`, `gamma`, `N_in`, every budget pair `S_{f0}`, `S_in`; the truncated
range `multiIndexLeDeg d floor(P.m)`; the Gevrey exponent `P.sstar`, positive by
`LDParameters.hs_lo` and `LDParameters.hs`.

## Page status: `production`, and why

`scripts/check_page_status.py`'s criterion is `production` iff the module assumes nothing. Both
headlines take a hypothesis — `hgrad` for G2, nothing at all for G2' — and `hgrad` passes the
sharpened *reusability* test the sibling page
`landaudamping_limit_globaldata_modulus.md` states for its own item C1: the repository proves it at
a concrete, nondegenerate instance, namely the tenth conclusion of
`Limit.exists_regProfileSolution_globalData13_unconditional`, at every admissible radius and every
`tau >= 0`. So the hypothesis is a reuse interface, not an open conditionality, and no clause of
either conclusion rests on something nothing in the tree supplies.

## Compatibility notes

- **No `alignment:` row.** The blueprint assigns items G2 and G2' no `label:` — they are
  uniformization steps over a landed envelope, not transcriptions of a source statement — and both
  are `faithfulness: exact`. The page's `source:` names the paper whose hypotheses H34/H35/H36 fix
  the *shape* the consumers ask of a Gevrey envelope.
- **Four of `gevWindow_of_solution`'s printed binders are unused and carry a leading underscore**
  (`_hd`, `_hgam`, `_hW`, `_D`). They are kept because the blueprint prints them and every intended
  caller has them to hand; underscoring them keeps `linter.unusedVariables` quiet without changing
  the statement. `GD` **is** used — `GevData.Gf0_nonneg` and `GevData.Gin_nonneg` feed
  `gevFamilyConst_mono_time`'s and `gevWindowConst_nonneg`'s nonnegativity slots — and `S` is used
  in the conclusion.
- **`Finset.nonempty_range_succ` does not exist in this Mathlib.** The nonemptiness is the named
  `nonempty_range_ceil_succ` above rather than an anonymous term, so both `Finset.sup'`s quote the
  same proof and `Finset.le_sup'` unifies against them without a `Nonempty` mismatch.
- **`Finset.le_sup'` needs its `f` given explicitly here.** Left as `_`, the elaborator gets stuck
  on `SemilatticeSup ?m` before it unifies with the goal; both `le_*WindowConst` proofs pass
  `(f := ...)`.
- **`envWindow_of_solution` takes no solution**, despite its name. The name is the blueprint's and
  is kept: what it bounds is the budget a `Limit.RegProfileSolution` carries through
  `Limit.exists_regProfileSolution_globalData13_unconditional`'s third conclusion, and it is stated
  about `Limit.barrierHi` alone because nothing about the solution enters the argument.

## Downstream users

None yet, by declaration. The two intended consumers are:

- `Limit.enerModulus_of_solution` (`Limit/GlobalData/Modulus.lean`), whose `hgev` slot
  `gevWindow_of_solution` fills character for character; the composition itself belongs to the
  `GlobalDataEner` assembly (`MATH-P21-globaldata09-inhabitation`).
- `Limit.volterra_hprofile_of_solution_of_envBound`
  (`Limit/Profile/VolterraIntegrability/*`), whose `hSloc` slot `envWindow_of_solution` fills at
  order `0`.

**UPDATED at the P23 Layer J landing (2026-08-30).** This section's "none yet" is no longer
true: `Limit.globalData13_of_solution` (`Limit/GlobalData/Data13.lean`),
`Limit.exists_globalData_of_classes` (`.../Assembly.lean`) and
`Limit.global_bound_of_classes` (`.../Headline.lean`) are live consumers of this module,
directly or through one hop. `thm:P14-main` now holds at a constructed solution with no
`GlobalData` hypothesis; what it still carries is the four analytic licences of
`DEC-P23-headline-licences` and the fixed regularization parameter.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`DEC-P22-layerA-gevrey-constant-graded` is CLOSED by this module** — by a different route from
  the one it priced, which is recorded on the entry itself. Do not go looking for a horizon
  monotonicity of `Limit.barrierHi` or a lower bound for `Limit.gevUpgradeRadius P tau` on a
  window: neither exists and neither is needed.
- **The composition is not written here.** No declaration yet applies
  `Limit.enerModulus_of_solution` to `gevWindow_of_solution`; that is the `GlobalDataEner`
  assembly's, and after this landing nothing mathematical stands in its way.
- **`HYG-axioms-audit-hard-cap` is CLOSED.** The P23 Layer J landing split the audit into
  `Meta/AxiomsAudit/{Core,Limit,GlobalData}.lean` behind a re-export shell
  (`DEC-P23-audit-file-split`, GATE P23-D branch (D-i)). `gevWindow_of_solution` and
  `envWindow_of_solution` were already probed at the Layer G landing and remain so, in the
  `GlobalData` part.

## R2 — the same-exponent datum migration (`MATH-MAIN-same-exponent`, closed 2026-09-04)

`gevWindow_of_solution`'s envelope is at `P.s`, and its conclusion now records a **radius gap**
`lam P 0 < lam'` rather than the bare `0 < lam'`. Three new declarations pin the radius:

- `gevWindowRadius` -- `(lam P 0 + P.lam1)/2`, the window-uniform Gevrey radius.
- `lam_zero_lt_gevWindowRadius`, `gevWindowRadius_lt_lam1` (and `gevWindowRadius_pos`).

Both halves are needed and neither is free-standing. `gevWindowRadius P < P.lam1` is `hgrad`'s own
admissibility constraint, so the carrier has an envelope there. `lam P 0 < gevWindowRadius P` is
what every downstream weight -- all of them at `lam P t <= lam P 0`
(`LandauDamping.lam_le_lam_zero`) -- needs against that envelope now that the two carry the same
exponent: at one exponent a Gevrey envelope beats a Sobolev-Gevrey weight only when its radius is
strictly larger.

The earlier choice `Limit.gevUpgradeRadius P (max T 0) = (3 lambda_1 + lambda(max T 0))/4` supplies
the first half but **not** the second -- it can fall below `lam P 0` -- which is why the radius is
named here rather than reused. `LandauDamping.lam_zero_lt_lam1` is the only fact the new lemmas
spend, and no `LDParameters` field changed.
