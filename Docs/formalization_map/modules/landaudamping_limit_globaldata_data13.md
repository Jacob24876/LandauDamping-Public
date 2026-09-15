---
module_path: LandauDamping/Limit/GlobalData/Data13.lean
import_path: LandauDamping.Limit.GlobalData.Data13
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p13-density-bootstrap-improvement
alignment:
  - label: thm:P13-main
    declaration: globalData13_of_solution
    status: partial
    chapter: P23 Layer I
    divergence: >-
      The bundle is inhabited at a solution of the REGULARIZED profile equation, and
      eleven of its fifty-two fields are supplied by binders rather than proved here
      -- the `eq:P13-eps0` smallness regime `heps_le`, the two `ass:P00-potential`
      transcriptions `hW` and `hW'`, and the eight solution-side clauses (`hvel`,
      `hreg`, `hL2`, `hfinA`, the datum pinning at t = 0, the pointwise envelope with
      its window-bounded budget, the smooth velocity fibres, the two-sided equation
      and the window-uniform Gevrey envelope), each of which is a conclusion of
      `Limit.exists_regProfileSolution_globalData13_unconditional` or of
      `Limit.gevWindow_of_solution` and therefore inherits
      `Limit.barrier_regProfileHi`'s five disclosed departures.
tags:
  - landau-damping
  - p23
  - global-data
  - density
  - bundle
---

# `LandauDamping/Limit/GlobalData/Data13.lean`

P23 **Layer I**, item I8: `LandauDamping.GlobalData13` is inhabited at a regularized-profile
solution — all fifty-two fields, one structure instance.

## Main theorems

- `globalData13_of_solution` — **item I8**, the `GlobalData13` term, with the six pinning
  equations (`eps`, `W`, `G_0`, `fin`, `A`, and the density) that keep it non-degenerate.

The `G_0` pinning `GD.G0 = EC.G0` was added by R10's field-damping carrier packet (2026-09-06). It
is `rfl` at the construction — the field is literally `G0 := EC.G0` — and it is exposed because
every eps-uniform reading of the pointwise constants needs it: `Density.CdefFlat` and
`Density.KdefPt` are read at the bundle's `G_0`, and without the equation there is no scale-free
name for them. See `Limit/GlobalData/PtwiseUniform.lean`.

## Mathematical role

Counting the live `Gevrey/GlobalClosure/Data.lean` (15 objects + 37 hypotheses = 52), the fields
come from four places:

- **12 pinned.** `eps`, `W`, `fin`, `A`, `rho` and the five source fields `H`, `Hin`, `THLf`,
  `Tnlf`, `Hdeff` are given by this theorem's own binders and by the four defining right-hand
  sides, so `hHsplit`, `hHinf`, `hTHLf_eq`, `hHdeff_eq` are `rfl` and `hTnlf_eq` is
  `Density.Tnl_eq_hsplit_rhs`, the landed transcription check. This is GATE P23-A branch (A-i),
  `DEC-P23-source-split`.
- **12 from the two admissibility classes.** `G0`, `Mbd`, `f0hat`, `gradf0hat` and the hypotheses
  `hgrad`, `hG0bd`, `hf0meas`, `hf0bd` from `Limit.EquilibriumClass`; `hvelin`, `hregin`, `hL2in`,
  `hintin`, `hbddin` from `Limit.InitialClass`.
- **4 from the resolvent.** The object `Res` and `hres`, `hRmeas`, `hid`, all three at once from
  `Limit.resolvent_fields_of_equilibriumClass`.
- **13 from Layers H and I of this packet.** `hrhomeas` (H2), `hfinRho` (H4), `hHinmeas` (I3),
  `hTHLmeas`/`hTnlmeas` (I4), `hHmeas`/`hHdefmeas` (I5), `hrhoint`/`hHint` (I6), `hV` (I7),
  `hvolt` (I2), plus `hHsplit` and `hHinf` counted above.

`hinit` is **not** a binder: it is `congrArg mixedCoeffUncurry` of the datum pinning
`S.a 0 beta = f_in beta`, so the blueprint's item J1(d) is already discharged here.

**Why the field list is checked and not asserted.** A hypothesis-bundle's field list is a citation
that typechecks against nothing until the constructor is applied (`AGENTS.md`'s known-issue list;
`_formalization/run_acceleration.md` section 8.1). This theorem *is* that application, so every
claim the P23 blueprint's section 2 makes about `Data.lean` is machine-checked here or the file
does not build.

**The five pinning equations are load-bearing.** Without them the all-zero bundle inhabits the
type; `run_acceleration.md` section 7 records that failure twice, and `Limit.scatteringData_zero`
is the live precedent in this tree.

## Downstream users

Blueprint item **J3** (`Limit.exists_globalData_of_classes`), which is not yet built: this is the
`data13` component of that bundle, and the pinning equations are what its non-degeneracy conjuncts
are read from.

## Compatibility notes

Page status is `partial`: eleven of the fifty-two fields are binders here. Every one of them has a
producer in the tree — `Limit.exists_regProfileSolution_globalData13_unconditional` (clauses 2-7,
9, 11), `Limit.gevWindow_of_solution` and `Limit.envWindow_of_solution` (Layer G), and item J1 for
the two `ass:P00-potential` transcriptions — but no declaration composes them yet: that
composition is item **J3**, and until it lands this module's content is conditional in the sense
`scripts/check_page_status.py` measures. `heps_le` is a disclosed regime of the headline and travels
with its `forall eps` binder, exactly as `eq:P13-eps0` does in the source.

The `f0hat`/`Kflat`/`Kern` slots are pinned at `EquilibriumClass.f0hat`, which the proof identifies
with `S.f0 0 0` through `hSf0` and `EquilibriumClass.hf0hat`; the joint fibre continuity `hcont`
that items I2, I4, I5, I6 and I7 all consume is **derived** here from item H1
(`Limit.continuous_solution_in_time`), not assumed.

## Deferred tasks

`DEC-P22-volterra-integrability-needs-E6` **closes here.** Item I2 threaded
`Limit.volterra_integrability_of_solution`'s two named analytic slots `hcont` and `hf0cont` through
as its own binders because `heqnR` — which `Limit.continuous_solution_in_time` needs — is not
available until a solution is obtained rather than assumed. This item supplies both: `hcont` from
`Limit.continuous_solution_in_time` at its own envelope package and `heqnR` binder, and `hf0cont`
from `Limit.EquilibriumClass.differentiable_f0hat` through the class's naming equation and
`hSf0`, which is cheaper than the `Limit.MomentData.hf0sm` route the entry anticipated and needs no
chart reconciliation.

What remains a binder here is `heqnR` itself, with `hsm`, `henv` and `hSloc`; those are conclusions
11, 4 and 3 of `Limit.exists_regProfileSolution_globalData13_unconditional` and
`Limit.envWindow_of_solution`, and composing them is item J3. That residual is tracked by
`DEC-P23-regprofilesolution-heqn-one-sided`, which stays open.

Otherwise none: the eleven binders are the divergence row above, and their producers are named
there.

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

## R11 Part A -- forwarding the datum radius (2026-09-11)

`globalData13_of_solution` takes `{lam' : R} (IC : Limit.InitialClassAt P lam' f_in)` and supplies
`LandauDamping.GlobalData13`'s three new fields `lamin := lam'`, `hlaminlo := IC.hlamlo`,
`hlaminhi := IC.hlamhi` alongside the three analytic ones it already forwarded. It remains the
only constructor of `GlobalData13`, and the forwarding is still three lines.

## R12 Packet B constructor pin (2026-09-13)

globalData13_of_solution now returns the explicit equality GD.lamin = lam', proved by reflexivity, so generic downstream radius bounds can use the constructed carrier radius.
