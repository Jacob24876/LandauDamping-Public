---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/Uniqueness.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.Uniqueness
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: hkm_uniqueness_pointwise
    status: partial
    divergence: >-
      uniqueness is asserted inside the explicit class `Limit.HkmSolution` (locked decision 12's
      disclosed specialisation of the bare-`C¹` uniqueness clause), stated on the coefficient side
      rather than as a physical-space norm, and the pair-level analytic licences
      `Limit.UnregDiffLicense` and the energy identity `henergy` remain hypotheses exactly as on
      `Limit.unreg_uniqueness_pointwise`.
  - label: thm:MV
    declaration: hkm_profileReconstruction_eq
    status: partial
    divergence: >-
      same class and same two disclosed hypotheses as `Limit.hkm_uniqueness_pointwise`; the
      conclusion is equality of the reconstructions of two class members rather than a statement
      quantified over all classical solutions, and it is not yet known that the solution this
      project constructs lies in the class (`MATH-R9-limit-class-membership`).
tags:
  - uniqueness
  - regularity-class
  - epsilon-limit
---

# Uniqueness inside an explicit `H^k_m` class

## Main definitions

- `HkmSolution` — **the `H^k_m` uniqueness class of locked decision 12**: a solution of `eq:unreg-profile` together with the landed size/regularity class `UnregClass`.

## Main theorems

- `UnregClass.continuous_fibre` — every retained moment fibre of a class member is continuous in the velocity frequency; `UnregClass.hareg` is stated at `α = 0` only, and `Limit.contDiff_moment_fibre_of_le` propagates it. (Since 2026-09-06 `hareg` is the finite `C^{⌊m⌋+2}`, so the propagation runs at a budget rather than at `C^∞`; a retained `α` spends at most `⌊m⌋` of it, leaving `C^2` — more than the `C^0` this statement needs.)
- `HkmSolution.momentOrder_gt` — `m > d/2`, the class's own field `UnregClass.hq`.
- `HkmSolution.sobolevOrder_gt` — `q₀ > d`, the class's own field `UnregClass.hq0`.
- `hkm_uniqueness_pointwise` — **uniqueness in the class, pointwise**: two members with the same equilibrium and the same retained datum agree at every retained multi-index, horizon time, lattice mode and velocity frequency.
- `hkm_profileReconstruction_eq` — the physical corollary: their reconstructions coincide at every `(x, v)`.

## Mathematical role

`_formalization/main_theorem_repairs_handoff.md`'s locked semantic decision 12 specialises
`thm:MV`'s uniqueness clause to a concrete regularity class rather than leaving it at bare `C¹`.
This module names that class and states uniqueness within it.

In the mixed-Fourier representation this repository works in, the two indices of decision 12's
`H^k_m` are:

* **`m = ⌊P.m⌋` velocity moments** — the retained range, with `UnregClass.hq : d < 2⌊P.m⌋`, i.e.
  literally `m > d/2`. The moments are *named*, through `UnregProfileSolution.hvel`, as the
  `η`-derivatives of the zeroth moment, which is what makes "`m` velocity moments" and "`m` velocity
  derivatives of `f̂`" the same statement.
* **`k = p_mid = q₀ + d + 1` Sobolev derivatives** — the order at which `UnregClass.hbound` asks for
  a uniform size bound on the horizon, with `q₀ > d`. So `k > 2d + 1`, comfortably above decision
  12's `k > d/2 + 1`.

Neither index is new; both are the orders the landed uniqueness machine already runs at. Making
them the *class* is the point — it turns "uniqueness among all conceivable weak solutions" into the
standard PDE statement "uniqueness in `H^k_m`".

## What this module removes, and what it does not

`Limit.unreg_uniqueness_pointwise` asks for fibrewise continuity of **every** retained moment of
both solutions, because `UnregClass.hareg` supplies smoothness only at `α = 0`. That gap is closed
for free by `Limit.contDiff_moment_fibre_of_le`, so `hkm_uniqueness_pointwise` carries two fewer
hypotheses than the statement it specialises.

What remains a hypothesis is exactly what `CauchyRepair/UniqClass.lean` already discloses for
`thm:P15a-uniqueness`: the pair-level analytic licences `UnregDiffLicense` (they mix the field of
one solution with the data of the other and so cannot be fields of a single-solution class) and the
energy identity `henergy` (`GATE-H1`). This module adds none of its own.

## Interval and regime

The horizon `[0, T]`, every retained multi-index `|α| ≤ ⌊P.m⌋`, every lattice mode and every
velocity frequency; the physical corollary is at every position and every velocity.

## Deferred tasks

- ⚠ **The constructed `ε`-limit solution is not yet known to inhabit `HkmSolution`**, so R9's
  headline "there exists a *unique* global classical solution" does not follow from this module
  alone. `HkmClass/Naming.lean` discharges the first of the four facts
  `MATH-R9-order-zero-gronwall` records as missing at the limit (the naming identity); the
  per-moment equation `UnregProfileSolution.heqn` at `α ≠ 0`, the `p_mid`-order size data
  `UnregClass.hbound`/`hfin`/`hL2`, and the `S3` bundles remain open at the limit. Registered as
  `MATH-R9-limit-class-membership`.
- **Updated 2026-09-05.** The size data are now landed
  (`HkmClass/MomentGevrey.lean`, `HkmClass/MomentL2.lean`): they follow from the joint Gevrey
  bound at every retained moment by domination, at every Sobolev order at once. Two *other* gaps
  were measured in the same pass and are now the register's condition instead: `UnregClass.hareg`
  at the limit (`ContDiff ℝ ∞` of the limiting zeroth fibre, which the first conjunct of
  `FieldTrace.S3RegX` demands and which a finitely differentiable limit cannot supply), and the
  **moment-range mismatch** — the `ε` limit is controlled only on `|β| + q ≤ ⌊P.m⌋` with
  `d < 2q`, while `UnregClass` pins its range at `⌊P.m⌋`. See
  `HkmClass/LimitData.lean`, which states items (i)–(iv) with both gaps visible in its signature.
- **Updated 2026-09-06 (R9 item (b3), the pair-level licences).** `Limit.hkm_uniqueness_pointwise`
  carries `Limit.UnregDiffLicense` and the `GATE-H1` energy identity `henergy` as hypotheses, so
  class membership at the `ε` limit makes uniqueness there *applicable*, not unconditional. Of
  those two, the first is now **partly a consequence**: `Limit.unregDiffLicense_of_class`
  (`HkmClass/PairLicense.lean`) derives all ten `Limit.ShearSummable` fields from two
  `Limit.UnregClass` memberships, plus two of `Limit.CancelLicense`'s nine slots, leaving
  `hcancel`'s other seven and `henergy` open. Two consequences of that measurement belong here
  because they are easy to mis-read:
  - the derivation runs on the **class's own** `p_mid = q₀ + d + 1` margin and the Sobolev sup
    embedding, **not** on the `ε` limit's Gevrey data. The licences are *pair-level*: only one of
    the two solutions compared can be the limit, and every open slot reads either the other
    solution's field or the difference of the two, neither of which carries a Gevrey bound;
  - the trace costs `q > d/2` velocity moments, so the licences hold at the reduced bundle
    `Limit.momentOrderParameters P n hn` with `n + q ≤ ⌊P.m⌋` — the same shortening this entry
    already records for the size data, and physically free because
    `Limit.hkm_profileReconstruction_eq` reads the conclusion at `α = 0`.
