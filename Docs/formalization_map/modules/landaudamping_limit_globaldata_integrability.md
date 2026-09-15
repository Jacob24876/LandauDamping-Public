---
module_path: LandauDamping/Limit/GlobalData/Integrability.lean
import_path: LandauDamping.Limit.GlobalData.Integrability
namespace: LandauDamping
dependency_layer: Asymptotics
status: partial
source: p09-energy-bootstrap-improvement
alignment:
  - label: ass:P09-M
    declaration: integrable_of_solution_scalars
    status: partial
    divergence: "The source's (M) asks for Lebesgue measurability of `E`, `Q`, `D`, `R` on `[0,T]`
      plus two finiteness integrals; the Lean bundle spells the same content as six `IntegrableOn`
      clauses on `Set.Ioc 0 T`, and this declaration proves all six at the constructed solution --
      but narrower than the source in three recorded ways. (a) The time-measurability of the
      forcing `G` is an explicit hypothesis (`hGmeas`) rather than a conclusion, and it is NOT
      removable at this signature: `Limit.forcingG` is a function of an arbitrary background family
      `Bg` and an arbitrary density field `b`, so no theorem about it can be measurable-in-time
      without a hypothesis on them. Register entry `DEC-P22-forcingG-time-measurability`. (b) The
      time-measurability of the density scalar is likewise an explicit hypothesis, in the modewise
      shape `hrho`, which is the same slot item D2 (`Limit.hI_of_traceRreg`) takes; the source has
      it from the standing regularity (S,R). (c) The trace bound `hTr` and the pointwise forcing
      bound `hpre` are taken as hypotheses -- they are the sibling `GlobalData09` fields `hTr` and
      `forcingPre`, landed separately, and are what let the majorants be continuous. Three of the
      six clauses (`intER`, `intQR`, `intG`) have no counterpart in the source's (M) at all: they
      are what the Lean Bochner integrals in `eq:P09-E`'s proof need and the source's Lebesgue
      integrals do not."
  - label: ass:P09-M
    declaration: integrable_of_solution_scalars_of_forcing
    status: partial
    divergence: "The same six clauses as the row above, at an ABSTRACT forcing `G : R -> R` in
      place of the pinned `Limit.forcingG P W b Bg S.a`, so it inherits that row's three recorded
      narrowings verbatim -- with one difference in the first: at an abstract `G` the
      time-measurability slot `hGmeas` and the nonnegativity slot `hGnn` are unavoidable by
      construction rather than merely unproved. P23 item J2(a), GATE P23-C branch (C-i)
      (`DEC-P23-intG-generalization`): the generalization exists because the `GlobalData` assembly
      pins `GlobalData09.G` at `Limit.forcingGQ`, a DIFFERENT function from `Limit.forcingG` (its
      second summand pairs against `Limit.regQuadMoment`, not against
      `Limit.commCoeffW (symbolB P t) t E (A t alpha)`), so the landed form did not supply `intG`
      for the pinning the endgame uses."
tags:
  - landau-damping
  - p22
  - p23
  - global-data
  - integrability
  - dominated-convergence
  - continuity
---

# `LandauDamping/Limit/GlobalData/Integrability.lean`

P22 **Layer D item D3**: `GlobalData09`'s six `IntegrableOn` clauses — `intI1`, `intI2`, `intD`,
`intER`, `intQR`, `intG` — at the solution P22 Layer A constructs.

## Main theorems

- `tsum_eq_toReal_tsum_ofReal` — a nonnegative real `tsum` is the `toReal` of its `[0,∞]` twin,
  in **both** summability branches, with no hypothesis.
- `integrableOn_Ioc_of_le_continuousOn` — the window-integrability criterion used six times:
  nonnegative, a.e.-measurable, dominated on `Set.Ioc 0 T` by something continuous on the compact
  `Set.Icc 0 T`.
- `continuous_neg_deriv_lam` — `−λ̇` is continuous, from `LandauDamping.deriv_lam_eq`'s closed form.
- `continuousOn_weightedCoeffSq_toReal_of_solution` — the module's engine: `t ↦ 𝓜_{Ψ_{r,λ(t),s}}(a_α(t))`
  is continuous on `Set.Ici 0` at **every real Sobolev order `r`**.
- `continuousOn_enerFun_of_solution` — `𝖤` is continuous on `Set.Ici 0`, at order `σ+1`.
- `continuousOn_enerSqFun_of_solution` — `𝖰` is continuous on `Set.Ici 0`, at order `σ+1`.
- `continuousOn_dissD_of_solution` — `𝖣` is continuous on `Set.Ici 0`, at order `σ+s/2+1`.
- `measurable_traceRreg` — time-measurability of `𝖱` from the modewise hypothesis alone.
- `integrable_of_solution_scalars_of_forcing` — **P23 item J2(a)**: the six clauses with the sixth
  stated at an abstract nonnegative measurable `G` majorized by `eq:P09-pointwise`, rather than at
  the pinned `Limit.forcingG`. This is the form `GlobalData09.intG` is read at, because
  `DEC-P22-quadratic-forcing-constants` pins the bundle's forcing at `Limit.forcingGQ`.
- `integrable_of_solution_scalars` — item D3: the six clauses, **statement unchanged**, now the
  instance of the preceding at `G := Limit.forcingG P W b Bg S.a` with `Limit.forcingG_nonneg` in
  the nonnegativity slot.

## Mathematical role

`GlobalData09`'s six integrability fields are the Lean spelling of `ass:P09-M`, plus the three
extra clauses (`intER`, `intQR`, `intG`) that a Bochner-integral formalization of `eq:P09-E` needs
and a Lebesgue one does not. Every one of the six integrands is nonnegative on the window and
dominated there by a function continuous on the compact `Set.Icc 0 T`, so each clause is one
measurability fact plus one pointwise inequality:

```
intI1  ⟨τ⟩𝖱      ≤ ⟨τ⟩·C_T𝖤            intI2  ⟨τ⟩²𝖱     ≤ ⟨τ⟩²·C_T𝖤
intD   (−λ̇)𝖣     is itself continuous   intER  ⟨τ⟩𝖱𝖤     ≤ ⟨τ⟩·C_T𝖤·𝖤
intQR  ⟨τ⟩²𝖱𝖰    ≤ ⟨τ⟩²·C_T𝖤·𝖰         intG   𝖦        ≤ forcingPre's right side, 𝖱 → C_T𝖤
```

`𝖱` is eliminated from every majorant through `hTr : 𝖱(t) ≤ C_T𝖤(t)` — which is
`GlobalData09.hTr`, landed at Layer B4/B5 as `Limit.traceRreg_le_enerFun` — because `𝖱` is only
*measurable*, never continuous, while every other factor is continuous on the half-line.

## What this item actually needs — and what it does not

The blueprint's D3 sketch routes all six through Layer E6 (`Limit.continuous_solution_in_time`,
the joint continuity of `(t,η) ↦ S.a t 0 k η`). **Five of the six do not need it, and the sixth is
not reachable from it either.** That finding is the substance of this module.

- **`intD`, `intER`, `intQR`** need `EnergyBootstrap.enerFun`, `EnergyBootstrap.enerSqFun` and
  `LandauDamping.dissD` continuous in time. All three are finite sums of
  `(weightedCoeffSq (sobolevGevreyWeight r (lam P t) P.s) (S.a t α)).toReal` at one Sobolev order
  each, so `continuousOn_weightedCoeffSq_toReal_of_solution` at a free `r` serves all three at
  once. The proof is Layer C's dominated-convergence argument
  (`Limit.enerModulus_of_solution`) run in the **time** slot rather than the increment slot: the
  pointwise limit is `RegProfileSolution.heqn`'s `HasDerivAt.continuousAt` times the weight's
  continuity through its radius (`LandauDamping.continuous_lam`), and the majorant is
  `Limit.exists_sq_sobolevGevreyWeight_gevBound_exp_le_order` at the **fixed** weight radius
  `lam P 0`, reached from the moving `lam P t` by `LandauDamping.sobolevGevreyWeight_mono_lam` and
  `LandauDamping.lam_le_lam_zero`. No joint measurability in `(t,η)` is used anywhere.
- **`intI1`, `intI2`, `intER`, `intQR`** need `Limit.traceRreg` measurable in time. That is
  `measurable_traceRreg`, from the modewise `∀ k, Measurable fun t => densityTrace ε (A t 0) t k`
  — *the same hypothesis item D2 already takes*, and the one Layer E6's corollary
  `GlobalData13.hrhomeas` is to discharge. Taking it here keeps D3 at the dependency depth D2
  already sits at instead of pulling an unlanded Layer E item forward.
- **`intG`** needs `Limit.forcingG P W b Bg S.a` measurable in time, and **no theorem can supply
  that**: `forcingG` is a function of an arbitrary `Bg` and an arbitrary `b`, about which nothing
  is known, so its time-measurability is not a consequence of any property of the solution. It is
  an explicit slot, `hGmeas`. What is *not* assumed is `intG`'s size: that comes from
  `GlobalData09.forcingPre` itself.

## Why `EnerModulus` cannot do the continuity half

`LandauDamping.continuousOn_enerFun` derives the continuity of `𝖤` from `LandauDamping.EnerModulus`
plus the two `GlobalDataEner` side conditions, and P22 Layer C proved `EnerModulus` at this very
solution — so for `𝖤` alone the landed route exists. It does not extend:

- `EnerModulus` is a statement about the `𝖡`-surrogate norm at the **energy** order `σ + 1` alone.
  `LandauDamping.dissD` sits at `σ + P.s/2 + 1`, one half-power of `P.s` above it, so no modulus of
  continuity in the `𝖡` norm controls it and there is no landed `continuousOn_dissD`.
- Freeing the Sobolev order and running the dominated convergence directly at the solution covers
  all three orders from strictly *less* input: `S` and the window-uniform Gevrey envelope, with no
  `hmeas`/`hfin` bundle. At `r = σ + 1` it reproves what the `EnerModulus` route gives.

## Compatibility notes

- **`hgev` is the window-uniform Gevrey envelope**, character for character the shape
  `Limit.enerModulus_of_solution` takes: one radius and one constant per compact forward window,
  both bound *outside* the time quantifier. `DEC-P22-layerA-gevrey-constant-graded` records why a
  time-uniform constant is unavailable, and this module inherits that shape rather than widening it.
- **The window is the half-open `Set.Ioc 0 T`** — `GlobalData09`'s own — while the compactness that
  bounds the majorant lives on `Set.Icc 0 T`. `integrableOn_Ioc_of_le_continuousOn` is where the two
  meet.
- **`measurable_traceRreg` needs the real-`tsum` bridge.** `Measurable.ennreal_tsum` has no real
  counterpart, because the real `tsum` is discontinuous at the summability boundary;
  `tsum_eq_toReal_tsum_ofReal` routes around it by never leaving `[0,∞]` until the last step. This
  is why item D2 could avoid a measurability slot for `𝖱` (its junk-value case split makes the
  Bochner integral trivially `0`) while D3 cannot — an `IntegrableOn` claim *is* a measurability
  claim.
- **The `hTr`, `forcingPre` and `hCstar`/`hCsharp`/`hCflat` slots are sibling `GlobalData09`
  fields**, taken rather than re-derived, so that the theorem composes with the bundle by
  construction. The fit was checked by applying `GlobalData09`'s anonymous constructor to the six
  clauses in a scratch probe at `R := Limit.traceRreg P ε S.a`,
  `G := Limit.forcingG P W b Bg S.a`, `fcoeff := fun τ α => mixedCoeffUncurry (S.a τ α)`,
  `rhohat := fun t k => FieldTrace.densityTrace ε (S.a t 0) t k`, `kap := Limit.kapOf P`, and it
  elaborated.
- **`lam P τ ≥ 0` is used in `intG`'s majorant** (the dissipation term of `forcingPre` carries a
  bare `lam P t` factor), and it is `LandauDamping.lam_pos`, true at every real `t`.

## The P23 item J2(a) edit — GATE P23-C branch (C-i)

`Limit.exists_globalData_of_classes` pins `GlobalData09.G` at `Limit.forcingGQ`, not at
`Limit.forcingG` (`DEC-P22-quadratic-forcing-constants`). The two are **different functions** — the
second summand of `forcingG` pairs against `Limit.commCoeffW (symbolB P t) t E (A t α)`, that of
`forcingGQ` against `Limit.regQuadMoment ε W t (A t) α` — so before this edit `intG` had no
supplier at the pinning the endgame uses, while the other five clauses did (they do not mention the
forcing).

The proof body was read before the edit was priced (`run_acceleration.md` §8.1; the blueprint's
Risk 3 names this exact hazard). It reads the forcing at **two** places and nowhere else:
`Limit.forcingG_nonneg`, for `integrableOn_Ioc_of_le_continuousOn`'s nonnegativity slot, and the
hypothesis `hpre`. So the generalization is a binder change plus one hypothesis `hGnn`, and the
two explicit `b`/`Bg` binders disappear from the general form.

**No landed statement moved.** `integrable_of_solution_scalars` keeps its signature and its
conclusion character for character and is now a one-line instance. The alignment block carries a
row for each form.

## Downstream users

- `Limit.exists_globalData_of_classes` (`Limit/GlobalData/Assembly.lean`) — P23 item J3, which
  applies `integrable_of_solution_scalars_of_forcing` at `G := Limit.forcingGQ …` to fill all six
  `GlobalData09` integrability fields, `hrho` from `Limit.measurable_densityTrace_of_solution`,
  `hTr` from `Limit.traceRreg_le_enerFun`, `hpre` from `Limit.forcingPreQ_of_solution`, and
  `hGmeas` from the headline's disclosed licence (`DEC-P22-forcingG-time-measurability`, still
  open).

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`DEC-P22-forcingG-time-measurability`** — `intG`'s measurability slot `hGmeas` is owed by
  whoever pins `Bg` and `b` at the constructed solution. It is *not* a gap in this module: at an
  arbitrary background family the fact is false-by-underdetermination, so the slot is where it
  belongs. What is owed is the discharge at the pinned values, and Layer E6's joint continuity is
  **not** enough for it — the pairing runs over the whole moment range and over the background
  family, not over `S.a t 0`.
- **`PROM-P22-tsum-toReal`** — `tsum_eq_toReal_tsum_ofReal` mentions nothing of this project and
  belongs in `AnalysisBase` beside the other `ENNReal`/`tsum` bridges. Left here because
  `measurable_traceRreg` is its only consumer so far.
- **`DEC-P22-layerA-gevrey-constant-graded` binds here**, inherited: `hgev` is the window-uniform
  form, and a caller must still exhibit the per-horizon bounds the entry names. This landing does
  not close it.
- **`HYG-axioms-audit-hard-cap` is CLOSED at the P23 Layer J landing**, which split the audit file
  into `Meta/AxiomsAudit/{Core,Limit,GlobalData}.lean` behind a re-export shell
  (`DEC-P23-audit-file-split`, GATE P23-D branch (D-i)). Both forms of item D3 are now probed, in
  the `GlobalData` part.
- **`HYG-all-lean-hard-cap`** — this landing grows `LandauDamping/All.lean` again, and P23 grows it
  further; GATE P23-D branch (D-ii) declined to split the root import shell, so the entry is
  restated rather than closed.

## R2 — the same-exponent datum migration (`MATH-MAIN-same-exponent`, closed 2026-09-04)

`hgev`, the window-uniform Gevrey envelope every theorem here threads, moved from
`GevBound lam' P.sstar G (S.a t alpha)` with `0 < lam'` to `GevBound lam' P.s G (S.a t alpha)`
with **`lam P 0 < lam'`** -- the exponent gap the majorant used to spend is replaced by a
**radius** gap over the fixed dominating weight radius `lam P 0`.

The one estimate that changed is the dominated-convergence majorant in
`continuousOn_weightedCoeffSq_toReal_of_solution`: it now comes from
`Limit.exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class`
(`Limit/GlobalData/ModulusSameExponentClass.lean`) rather than the pinned
`Limit.exists_sq_sobolevGevreyWeight_gevBound_exp_le_order`, which is false at equal exponents. Its
margin is `(lam' - lam P 0)/2` in place of `lam'/2`; nothing else in the file moved, and the
finiteness at the base point uses `Limit.weightedCoeffSq_ne_top_of_gevBound_sameExponent` at
`lam P t0 <= lam P 0 < lam'`.

The radius gap is free: `Limit.gevWindow_of_solution` now delivers the envelope at
`Limit.gevWindowRadius P = (lam P 0 + P.lam1)/2`, and no `LDParameters` field changed.
