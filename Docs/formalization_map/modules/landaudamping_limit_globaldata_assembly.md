---
module_path: LandauDamping/Limit/GlobalData/Assembly.lean
import_path: LandauDamping.Limit.GlobalData.Assembly
namespace: LandauDamping
dependency_layer: Asymptotics
status: partial
source: p14-global-bootstrap-closure
alignment:
  - label: sec:P14-conv
    declaration: exists_globalData_of_classes
    status: partial
    divergence: "The bundle is inhabited at a solution of the REGULARIZED profile equation whose
      construction inherits `Limit.barrier_regProfileHi`'s five disclosed departures (the
      pointwise-envelope carrier `Limit.EnvBound` in place of `X_*` with a horizon-graded constant,
      the two-sided window where the source states `[0,T]`, `MATH-P08-Wreal`'s three conjugate
      symmetries plus the datum's `L^2` size, `(d : R) < q_0`, and the order-`0` `max 1` clamp)
      together with `Limit.GevData`'s mode-uniform datum half and
      `Limit.EquilibriumClass.hstar`'s weak-coupling threshold (`MATH-P10a-penrose-general`), and
      equilibrium fibrewise moment measurability remains explicit. Order-`0` reflection symmetry,
      forward forcing measurability, and forcing-pairing window integrability are derived at the
      constructed solution."
  - label: sec:P14-conv
    declaration: globalData_of_solution_of_classes
    status: partial
    divergence: "The same bundle assembly as `exists_globalData_of_classes`, with the solution
      taken as a HYPOTHESIS rather than constructed -- `S` together with the twelve clauses
      `Limit.exists_regProfileSolution_globalData13_unconditional` returns -- and the bundle pinned
      to it on the nose (`G.data13.A = S.a`, `G.fcoeff` its uncurried family, `G.data13.rho` its
      regularized density trace). Narrower than the source in exactly the ways
      `exists_globalData_of_classes` is, and additionally in that every departure of the supplied
      solution travels in through the hypotheses rather than being fixed by the construction; the
      solution-dependent analytic licences are derived at this `S` from its equation and local
      Gevrey envelopes."
tags:
  - landau-damping
  - p23
  - global-data
  - inhabitation
  - non-degeneracy
  - licences
---

# `LandauDamping/Limit/GlobalData/Assembly.lean`

P23 **Layer J item J3**: all **74** leaf fields of `LandauDamping.GlobalData` — 52 in
`GlobalData13`, 3 in `GlobalDataEner`, 19 in `GlobalData09` — supplied at one and the same
solution of `eq:reg-profile`, built from an equilibrium class, an initial class and the two data
bundles and from nothing else.

## Main theorems

- `globalData_of_solution_of_classes` — item J3's assembly at a **supplied**
  `Limit.RegProfileSolution` and its twelve clauses, with the bundle pinned to that solution on the
  nose (`G.data13.A = S.a`, `G.fcoeff` its uncurried family, `G.data13.rho` its regularized density
  trace). This is the form the `eps -> 0` layer needs, where the scale family is supplied rather
  than constructed.
- `exists_globalData_of_classes` — **item J3**: a term of
  `LandauDamping.GlobalData P (kappa0 …) (gammaRes …) C_W C_W (Background.Cstar …) (CsharpQ …)
  (CflatQ …) (CTreg …) (kapOf P) (Cb1Of P) (Cb2Of P)` together with six pinning conclusions.

## The three halves, and where each field comes from

`exists_globalData_of_classes` is `globalData_of_solution_of_classes` composed with
`Limit.exists_regProfileSolution_globalData13_unconditional`; its statement is unchanged apart from
the new `G.data13.G0 = EC.G0` conjunct described below.

- **`data13`** is `Limit.globalData13_of_solution` (P23 item I8) verbatim. Its eleven remaining
  binders are this theorem's own: the smallness regime `heps_le` (`eq:P13-eps0`), the two
  `ass:P00-potential` transcriptions — `Limit.latticeNorm_mul_norm_W_le`, landed since the
  existence layer, and `Limit.norm_W_le_rpow_neg_two`, item J1(b) — and eight conclusions of
  `Limit.exists_regProfileSolution_globalData13_unconditional`.
- **`dataE`** is `Limit.enerModulus_of_solution` (`lem:P14-pointwise-cont`), the solution's own
  `RegProfileSolution.hmeas`, and item J1(c) `Limit.hfin_of_solution`.
- **`data09`** is P09's scalar block at `R := Limit.traceRreg P ε S.a` and
  `G := Limit.forcingGQ P ε W Bg S.a`, `Bg` pinned at the equation's own background row. Its six
  integrability clauses are `Limit.integrable_of_solution_scalars_of_forcing` (item J2(a)), its
  `energy` is `Limit.energy_inequality_of_solution` fed by item J2(b)
  `Limit.hG_of_solution`, its `forcingPre` is `Limit.forcingPreQ_of_solution`, its `hTr` is
  `Limit.traceRreg_le_enerFun`, and its two `eq:P09-Ibounds` clauses are
  `Limit.hI_of_traceRreg`.

The constant slots are pinned, not free: `C_W' := C_W` (item J1(b) proves `hW'` there),
`Cstar := Background.Cstar P.sigma C_W d ⌊P.m⌋ (bgThetaZero P f0)` — the budget
`Limit.hbg_of_solution` produces rather than a free `Θ⁰` — and `Csharp`/`Cflat`/`kap` at
`CsharpQ`/`CflatQ`/`kapOf`, the pinning `DEC-P22-quadratic-forcing-constants` names as its own
closing trigger.

## The six non-degeneracy conclusions, and why they are part of the theorem

`run_acceleration.md` §7 records twice — once at a 134-field bundle — that an inhabitation claim
without pinning conclusions is satisfied by the all-zero family, and `Limit.scatteringData_zero`
is the live precedent in this tree. So:

1. `G.data13.eps = ε` and 2. `G.data13.W = W` — the bundle is at the *given* regularization and
   potential;
3. `G.data13.fin = f_in` — its initial family is the given datum, on the nose;
4. `∀ α, G.data13.A 0 α = f_in α` — the solution takes that datum at `t = 0`, at **every**
   velocity-moment order;
5. the bundle's own coefficient family solves `eq:reg-profile` on the forward half-line;
6. the bundle's density is that same family's regularized density trace, which is what makes
   `GlobalData09.hI1`/`hI2` a statement about one object rather than two unrelated ones.

Without 4–6 the zero family inhabits the type.

⚠ Conjunct 3 is a **strengthening** of the blueprint's printed §3 conclusion, which lists five and
omits it. It costs nothing (`Limit.globalData13_of_solution` already returns it) and item J4 needs
it: `LandauDamping.SmallData` is stated at `GlobalData.fincoeff`, which is
`mixedCoeffUncurry ∘ G.data13.fin`, and conjunct 4 pins only `A 0`.

## ⚠ What this is conditional on

The equilibrium input `hf0meas`, fibrewise measurability of every equilibrium velocity moment,
remains explicit (`MATH-P22-equilibrium-fibre-measurability`). Forward forcing measurability and
forcing-pairing window integrability are derived inside `globalData_of_solution_of_classes`.

The fourth licence, `hcconj` (the order-`0` reflection symmetry), was **removed 2026-09-05**: it is clause 12 of `Limit.exists_regProfileSolution_globalData13_unconditional`, propagated from the datum by ODE uniqueness (`Limit.conjSymmetric_of_duhamel` at the horizon family, bridged by `Limit.conjSymmetric_glue_of_horizonFamily`). Its earlier attribution to `MATH-P08-conjsym-open` was too pessimistic — that entry is the *equivalence* "real a.e. iff conjugate-symmetric transform" and its missing Mathlib conjugation law, whereas the licence asked only for bare conjugate symmetry of one constructed object. `MATH-P08-conjsym-open` itself stands.

## Interval and regime

`Set.Ici (0 : ℝ)` for every pointwise field and every `0 ≤ T` for the horizon-indexed ones, which
are `GlobalData`'s own; the truncated range `MultiIndex.multiIndexLeDeg d ⌊P.m⌋`; `0 < ε ≤ 1`,
`ε ≤ ε₁`, `(d : ℝ) < q₀`, `0 < C_W`, `γ_W ≥ 1`, `d < 2⌊m⌋`, `P.a < P.s`, `P.a < (3P.s − 1)/2`.

## Compatibility notes

- **`has` and `hathr` are bound as `_has`/`_hathr`.** They are printed in the blueprint's §3
  signature and are the P14 regime this bundle is meant for, but item J3 itself never reads them —
  they are `LandauDamping.global_bound`'s, and item J4 binds them again. Underscoring keeps
  `linter.unusedVariables` quiet without changing the statement.
- **`GD13.fcoeff` and `GD13.rho` are rewritten before the two sub-bundles are built.**
  `GlobalDataEner` and `GlobalData09` are *typed* at those projections while every supplier states
  its conclusion at `fun t α => mixedCoeffUncurry (S.a t α)` and
  `fun t k => densityTrace ε (S.a t 0) t k`; the two `have`s `hfc` and `hrhoeq` (one `congrArg`,
  one `funext`) put both in the same spelling, which is what `rw` needs before the anonymous
  constructors.
- **`Limit.traceRreg P ε S.a t` and `Limit.traceRof P (fun τ => Jeps ε (S.a τ 0)) t` are
  definitionally equal** (`traceRreg` is a plain `def`), which is why
  `Limit.forcingPreQ_of_solution`'s conclusion drops straight into `GlobalData09.forcingPre` and
  into item J2(a)'s `hpre` slot with no rewriting.
- **The two quadratic licence bundles are now discharged from different envelopes** (R2 Stage C,
  `MATH-MAIN-same-exponent`). `Limit.regQuadLicence_of_solution_of_conj` no longer takes a Gevrey
  hypothesis on the raw family at all, so `hgevPtEx` is not passed to it;
  `Limit.quadEstLicence_of_solution` takes the same-exponent form
  `exists lam' G, lam P tau < lam' and GevBound lam' P.s G (S.a tau alpha)`, built here as
  `hgevPtS` from `hgevPtEx` in four lines through
  `Limit.gevBoundEveryRadius_of_gevBound_sstar` read at radius `lam P tau + 1`. `hgevPtEx`
  itself is unchanged and is still what `Limit.hG_of_solution` reads.
- **`bgThetaZero P S.f0` is converted to `bgThetaZero P f0` once**, on `hpreS`, by a single `rw`
  through `hSf0`. Everything else stays in the `S.f0` spelling, which is the one
  `Limit/GlobalData/Energy.lean` and `Limit/GlobalData/ForcingPair.lean` state their conclusions
  at.

## Downstream users

- `Limit.global_bound_of_classes` (`Limit/GlobalData/Headline.lean`) — item J4.

## R10 — the split, and the `G_0` conjunct (2026-09-06)

Two landed-statement edits, both pure strengthenings, both made by the R10 field-damping carrier
packet and both recorded here rather than only in a commit message.

1. **The assembly is split.** `globalData_of_solution_of_classes` is the whole of item J3 with the
   solution supplied; `exists_globalData_of_classes` is it composed with
   `Limit.exists_regProfileSolution_globalData13_unconditional` and its statement is otherwise
   unchanged. The split exists because the `eps -> 0` layer consumes a scale FAMILY supplied from
   outside (`Limit.EpsilonLimitSetup.S`), and a theorem that builds its own solution at each scale
   says nothing about that family — which is precisely what
   `_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap` carrier (b) was stuck on.
   `Limit.exists_regProfileFamily_globalData_of_classes` is the consumer.
2. **`G.data13.G0 = EC.G0` is exposed**, here and in `Limit.globalData13_of_solution`. It is `rfl`
   at the construction. It is needed because `Density.CdefFlat` and `Density.KdefPt` — the two
   constants in which the regularization scale survives into the pointwise estimates — are read at
   the bundle's own Gevrey budget, and without the equation to `EC.G0` there is no scale-free name
   for them (`Limit/GlobalData/PtwiseUniform.lean`). The three destructuring call sites
   (`Headline.lean`, `EnerBudget.lean`, `PtwiseUniform.lean`) each gained one slot.

## Deferred tasks

- No `sorry`/`admit`/`axiom`; probed in `Meta/AxiomsAudit/GlobalData.lean`.
- The solution-dependent forcing measurability and pairing-integrability debt is discharged here;
  equilibrium fibre measurability remains registered separately.
- **`HYG-all-lean-hard-cap`** — this landing grows `LandauDamping/All.lean` again; GATE P23-D
  branch (D-ii) declined to split the root import shell.

## R2 — the same-exponent datum migration (`MATH-MAIN-same-exponent`, closed 2026-09-04)

The assembly's per-time Gevrey envelope is now derived once, at the single exponent `P.s` and with
the radius gap `lam P tau < lam'`, straight from `Limit.gevWindow_of_solution` -- the intermediate
`P.sstar` form (`hgevPtEx`) and its `Limit.gevBoundEveryRadius_of_gevBound_sstar` step are gone,
because the window envelope already lands at `P.s` and at
`Limit.gevWindowRadius P = (lam P 0 + P.lam1)/2 > lam P 0 >= lam P tau`. That one derivation now
feeds both the two quadratic licence bundles and `Limit.hG_of_solution`.
`GlobalDataEner.hmod` is `Limit.enerModulus_of_solution`, which moved to
`LandauDamping/Limit/GlobalData/ModulusSolution.lean`.

## Compatibility notes (R10, 2026-09-10)

One conclusion was added to the existential(s) here by the R10 global/public assembly packet:
the horizon-uniform Gevrey envelope of the constructed profile **and of its right-hand side**,
in the shape `Limit.gevWindowRhs_of_solution` returns. It was available all along —
`Limit.exists_regProfileSolution_globalData13_unconditional`'s `EnvBound` and radius-free
`GevBound` clauses are bound in `Limit.exists_globalData_of_classes`'s own proof and were
consumed and dropped — and it is threaded outward here so that
`Limit.exists_regClassFamily_uniform_of_classes` can export it. Its consumer is
`Limit.regEnergyInput_of_gevWindowRhs`, which is what makes the pair energy input derivable at
the padded scale family of `Limit/EpsilonLimit/ZeroPad.lean`. No hypothesis changed and no other
conclusion changed.

## R12 Packet B constructor pin (2026-09-13)

Both assembly constructors export G.data13.lamin = lam'. This bridges the generic consumer condition G.data13.lamin <= mu to the active choice mu = lam'; smallness is read through SmallDataAt at that radius.
