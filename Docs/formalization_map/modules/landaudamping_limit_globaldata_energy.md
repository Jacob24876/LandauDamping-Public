---
module_path: LandauDamping/Limit/GlobalData/Energy.lean
import_path: LandauDamping.Limit.GlobalData.Energy
namespace: LandauDamping
dependency_layer: Asymptotics
status: partial
source: p09-energy-bootstrap-improvement
alignment:
  - label: eq:P09-E
    declaration: energy_inequality_of_solution
    status: partial
    divergence: "(E), the integrated energy inequality, proved at a `Limit.RegProfileSolution`
      rather than hypothesized. The SHAPE is `GlobalData09.energy`'s character for character --
      same two sides, same `2`s, same `Set.Ioc 0 t` domain, dissipation on the left -- and, like
      the label, it is an inequality. Narrower in three recorded ways, none of which is the one
      the blueprint predicted. (a) The forcing is the structure's own binder `G` together with the
      one-line slot `hG : Re Sum_alpha <B v^alpha f, B R_eps[f0](tau, a(tau))_alpha> <= G tau` on
      the forward half-line. At `G := Limit.forcingG P W b Bg S.a` that slot is the source's own
      step `-(Lambda + N) <= |Lambda| + |N|`, PROVIDED the pairing against
      `Limit.regQuadMoment` is recognized as the label's `N`; the blueprint proposed to discharge
      that through `Limit.re_inner_symbolB_shear_eq_re_inner_comm` (P21 Bbeta5), and BBETA5 DOES
      NOT APPLY AT `alpha != 0` -- its left slot is the plain shear of a single field while
      `regQuadMoment` is a Leibniz sum over lower moments. So the blueprint's printed faithfulness
      sentence (`inherits Bbeta5's nine analytic licences verbatim`) is SUPERSEDED: Bbeta5 is not
      used here at all, and the residual gap is named as `MATH-P22-moment-cancellation` instead of
      being absorbed. (b) Two window-uniform Gevrey envelopes are assumed (`hgev`), on the solution
      and on the vector field `Limit.regProfileRhs`; they are the licence for interchanging `d/dt`
      with `Sum_alpha Sum'_k int deta`, which the source performs without comment, and the second
      is derivable from the first by `Limit.gevBound_regProfileRhs`. (c) Integrability of the
      forcing pairing on each window (`hintPair`) is an explicit slot, of the same character as the
      source's own `ass:P09-M` clauses; the fundamental theorem of calculus cannot represent
      `Q(t) - Q(0)` as an integral without it (`DEC-P22-energy-pairing-integrability`)."
tags:
  - landau-damping
  - p22
  - global-data
  - energy-identity
  - gevrey
  - fundamental-theorem-of-calculus
---

# `LandauDamping/Limit/GlobalData/Energy.lean`

P22 **Layer D item D4**: `(E)`, `eq:P09-E`, i.e. `LandauDamping.GlobalData09`'s field `energy`, at
the solution P22 Layer A constructs.

## Main theorems

- `enerSqFun_hasDerivAt_of_solution` — the energy identity `eq:P09-identity` at the solution:
  `d/dt 𝖰(t) = 2λ̇(t)𝖣(t) + 2·Re Σ_α ⟪𝖡v^αf, 𝖡R_ε⟫`, at every `t > 0`.
- `re_pairing_regProfileRhs_eq_zero` — nonvacuity: the forcing slot holds at `G = 0` whenever the
  vector field vanishes.
- `energy_inequality_of_solution` — **item D4**.

## Mathematical role

`GlobalData09.energy` is the one field of that structure `MATH-P22-energy-inequality` priced as the
endgame's largest single item. Two steps:

1. **The identity.** `Limit.weightedCoeffSq_toReal_hasDerivAt_of_gevBound`
   (`Limit/GlobalData/EnergyDeriv.lean`) differentiates each `𝓜_{Ψ_{σ+1,λ(t),s}}(a_α(t))` under
   `∑'_k ∫dη` at the moving radius. Summing over `|α| ≤ ⌊m⌋` turns the radius' contribution into
   `2λ̇(t)𝖣(t)` — the Sobolev order matches `LandauDamping.dissD`'s exactly — and the field's
   contribution into `2·Re Σ_α⟪𝖡v^αf, 𝖡∂_t v^αf⟫`, which `RegProfileSolution.heqn` identifies with
   the pairing against `Limit.regProfileRhs`.
2. **The integration.** The landed `EnergyBootstrap.integrated_of_differential` on `[0,t]`. The two
   dissipation terms `2λ̇𝖣` and `2(−λ̇)𝖣` cancel exactly, which is precisely why `(E)` carries the
   dissipation on the **left**.

## The forcing slot, and the gap it makes visible

`GlobalData09.G` is a **binder** of that structure, not a pinned expression: one and the same `G`
must serve `energy` and `forcingPre`, and `Limit.forcingPre_of_solution` (P21 Bβ9) proves the latter
at `G := Limit.forcingG P W b Bg A`. So `energy`'s honest shape is at an abstract `G` with the one
hypothesis the differential inequality needs,

```
hG : ∀ τ ≥ 0,  Re Σ_{|α| ≤ ⌊m⌋} ⟪𝖡v^αf(τ), 𝖡 R_ε[f⁰](τ, a(τ))_α⟫  ≤  G τ .
```

**Why this is not discharged at `Limit.forcingG` here, stated precisely.** The blueprint's step
(iii) proposed `Limit.re_inner_symbolB_shear_eq_re_inner_comm` (P21 Bβ5) per multi-index. That
theorem's left-hand slot is

```
⟪𝖡g , 𝖡·shearDot t E (fun j k' η' => dtSymbol t k' η' j · g k' η')⟫ ,
```

the **plain** shear of a single coefficient field. `eq:reg-profile`'s quadratic term at the `α`-th
moment is

```
regQuadMoment ε W t a α = sepsMoment ε (fun β => shearDot t 𝓕_ε[a₀] (dtMoment t (sepsMoment ε a) β)) α ,
```

a Leibniz sum over `γ ≤ α` of **lower** moments carrying `Nonlinear.sepsDerivSymbol` factors. The
two coincide only at `α = 0` (`Limit.regQuadMoment_zero`, unconditional), and reconciling them at
`α ≠ 0` is exactly the source's velocity-moment expansion `lem:P08-vSeps-norm` together with its
`S_ε`-mismatch terms `𝒮^{out}_α`, `𝒮^{in}_α` — which `Limit/Forcing/Assembly.lean`'s own
`eq:P08-main` alignment row records as having **no counterpart on this carrier**. So the gap is in
the P08 layer, not in the differentiation, and it is filed as
`MATH-P22-moment-cancellation` rather than absorbed into a weaker conclusion.

**UPDATE, 2026-08-29: that entry is now CLOSED, and one clause of the paragraph above is wrong.**
P22 moment-cancellation Layer C landed `Limit.re_coeffPairing_regQuadMoment_decomp`
(`Limit/Forcing/QuadDecomp.lean`), which is `eq:P08-decomp` at every admissible `alpha`. Bbeta5
does apply at `alpha != 0` — it is stated at an arbitrary coefficient field and an arbitrary real
weight, with no multi-index in it at all. What it does not apply to is `g := a alpha`; it applies
at `g := Limit.sepsMoment eps a alpha`, and the difference between those two instantiations is
exactly the source's three error families, which Layer A (`Limit/Forcing/MomentNorm.lean`) and
Layer B (`Limit/Forcing/ShearPairing.lean`) price. So the gap was five rewriting steps, not missing
mathematics. What remains is `MATH-P22-quad-pairing-licences`: the identity is conditional on
`Limit.RegQuadLicence`, discharged so far only at a vanishing field coefficient
(`Limit.regQuadLicence_of_field_eq_zero`), with the discharge at a constructed solution scheduled
as blueprint Layer E. Nothing on this page's own theorems changed.

**UPDATE, 2026-08-30: `MATH-P22-quad-pairing-licences` is now CLOSED too, and the sentence above
about it is stale.** P22 Layer E landed `Limit.regQuadLicence_of_solution` and
`Limit.quadEstLicence_of_solution` (`Limit/GlobalData/QuadSolution.lean`), which discharge BOTH
licence bundles at a constructed `Limit.RegProfileSolution`. Only two hypotheses survive, and both
are pre-existing registered licences of this project rather than new debt: `ass:P08-R`'s
square-summability (`hrho`, itself now free at the regularized density by
`Limit.summable_densityWeighted_Jeps`, `Limit/GlobalData/Density.lean`) and `MATH-P08-Wreal` /
`MATH-P08-conjsym-open`'s conjugate symmetry.

Two consequences worth stating plainly. (i) The theorem as landed is **stronger** than the
blueprint's printed version -- `for-all G, hG -> (E)(G)` implies `(E)(G0)` the moment `hG` is
available at `G0` -- so nothing is lost by the abstract shape. (ii) The `G` the endgame uses is
**not** `Limit.forcingG`: `DEC-P22-quadratic-forcing-constants` pins `GlobalData09` at
`Limit.forcingGQ`, whose `hG` slot is discharged by
`Limit.re_pairing_regProfileRhs_le_forcingGQ` (`Limit/Forcing/QuadRhs.lean`). `Limit.forcingG` and
`Limit.forcingPre_of_solution` remain correct and landed but are off the critical path.

## The integrability slots

- `hintD`, `hintG` are `GlobalData09.intD` and `intG`, both proved by item D3
  (`Limit.integrable_of_solution_scalars`).
- `hintPair` is the third one the FTC needs and item D3 does not carry. It is what makes
  `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` able to write `𝖰(t) − 𝖰(0)` as
  `∫₀ᵗ 𝖰'` at all, since `𝖰' = 2λ̇𝖣 + 2·(the pairing)`. Recorded as
  `DEC-P22-energy-pairing-integrability`; it is a slot for the same reason item D3 took `hGmeas`
  (`DEC-P22-forcingG-time-measurability`) — the time-measurability of a `tsum` of Bochner integrals
  is not available at an arbitrary solution.

## Compatibility notes

- **The identity is proved at `t > 0`, and `t = 0` is reached by continuity.**
  `RegProfileSolution.heqn` holds on `Set.Ici 0` while dominated differentiation needs a **two-sided**
  neighbourhood; the window `Set.Ioo (t − min t 1) (t + min t 1)` sits inside `Set.Ioo 0 (t+1)` for
  every `t > 0`. `EnergyBootstrap.integrated_of_differential`'s `ContinuousOn` slot covers `t = 0`,
  supplied by item D3's `Limit.continuousOn_enerSqFun_of_solution`.
- **`hgev` carries a second conjunct** relative to Layers C and D3 — the same window-uniform Gevrey
  envelope for `Limit.regProfileRhs`. `Limit.gevBound_regProfileRhs`
  (`Limit/Existence/Gevrey/Terms.lean`) proves it from the solution's *polynomial* envelope plus the
  equilibrium's fixed Gevrey data, so **no Gevrey fixed point is introduced**; the window-uniform
  shape is `DEC-P22-layerA-gevrey-constant-graded`'s, inherited unchanged.
- **The truncated multi-index range** `MultiIndex.multiIndexLeDeg d ⌊P.m⌋` is
  `RegProfileSolution.heqn`'s own (`GATE P20-B` branch (B-γ)), not a narrowing introduced here.
- **The dissipation order identification is a `ring` step**, `P.sigma + 1 + P.s/2 = P.sigma +
  P.s/2 + 1`, done explicitly rather than hidden behind an alias.
- **Nonvacuous**: `re_pairing_regProfileRhs_eq_zero` exhibits the whole hypothesis set at `G = 0`,
  at any time where the vector field vanishes — in particular at
  `Limit.regProfileSolution_of_zeroMode`, where `Limit.bareFieldCoeff_zero` and the equilibrium's
  spatial homogeneity kill both terms of `eq:reg-profile`.
- **⚠ Import order is load-bearing**, inherited from `Limit/GlobalData/EnergyDeriv.lean`; see that
  page and `HYG-P22-import-order-continuousSMul`.

## Downstream users

None yet. The consumer is the `GlobalData09` assembly (P23 Layer J), which supplies `hG` at
`G := Limit.forcingGQ` -- not at `Limit.forcingG`, per `DEC-P22-quadratic-forcing-constants` --
from `Limit.re_pairing_regProfileRhs_le_forcingGQ`, together with `hintPair`
(`DEC-P22-energy-pairing-integrability`, carried as a headline hypothesis under GATE P23-B).

**UPDATED at the P23 Layer J landing (2026-08-30).** This section's "none yet" is no longer
true: `Limit.globalData13_of_solution` (`Limit/GlobalData/Data13.lean`),
`Limit.exists_globalData_of_classes` (`.../Assembly.lean`) and
`Limit.global_bound_of_classes` (`.../Headline.lean`) are live consumers of this module,
directly or through one hop. `thm:P14-main` now holds at a constructed solution with no
`GlobalData` hypothesis; what it still carries is the four analytic licences of
`DEC-P23-headline-licences` and the fixed regularization parameter.

## Deferred tasks

- No `sorry`/`admit`/`axiom`; `#print axioms` probes for every declaration here are in
  `Meta/AxiomsAudit.lean`.
- **`MATH-P22-moment-cancellation` is CLOSED** (Layer C,
  `Limit.re_coeffPairing_regQuadMoment_decomp`) and so is
  **`MATH-P22-quad-pairing-licences`** (Layer E, `Limit.regQuadLicence_of_solution` /
  `Limit.quadEstLicence_of_solution`). Nothing on this page is conditional on either any
  more. Note that the cancellation is the REAL-PART form, i.e. the content of
  `lem:P08-drift`'s clause (i), not clause (ii)'s `= 0` for real-valued `u`;
  `Limit/Forcing/Commutator.lean`'s row records that.
- **`DEC-P22-energy-pairing-integrability`** — `hintPair`, the FTC's third integrability slot.
- **`MATH-P22-energy-inequality` closes with this landing**, and is restated as a self-guard.
- **`DEC-P22-layerA-gevrey-constant-graded` binds here**, inherited: `hgev` is the window-uniform
  form and a caller must still exhibit the per-horizon bounds that entry names.
- **`MATH-P00B-tdmult` is narrowed, not closed.** The time-dependent-multiplier energy identity is
  now proved on *this* carrier (`enerSqFun_hasDerivAt_of_solution`); what P00B still does not state
  is the abstract Hilbert-space version in the within-derivative form `DEC-8` wants.
- **`HYG-axioms-audit-hard-cap`** and **`HYG-all-lean-hard-cap`** — this landing grows both files.

## R2 — the same-exponent datum migration (`MATH-MAIN-same-exponent`, closed 2026-09-04)

`hgev`'s two conjuncts (the solution's envelope and the vector field's) are at `P.s`, and its
radius hypothesis strengthened from `0 < lam'` to `lam P 0 < lam'`. That is exactly the argument
`weightedCoeffSq_toReal_hasDerivAt_of_gevBound` now takes in place of its former pair
`(0 <= mu, 0 < lam')`: the call site here already instantiated `mu := lam P 0`, so the change is
one deleted argument and no new obligation. `Limit.gevWindowRhs_of_solution` supplies the
strengthened form at `Limit.gevWindowRadius P`, free.
