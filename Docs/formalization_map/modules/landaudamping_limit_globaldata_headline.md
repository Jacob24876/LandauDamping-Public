---
module_path: LandauDamping/Limit/GlobalData/Headline.lean
import_path: LandauDamping.Limit.GlobalData.Headline
namespace: LandauDamping
dependency_layer: Asymptotics
status: partial
source: p14-global-bootstrap-closure
alignment:
  - label: thm:P14-main
    declaration: global_bound_of_classes
    status: partial
    divergence: "The bounds hold at a solution of the REGULARIZED profile equation whose
      construction inherits `Limit.barrier_regProfileHi`'s five disclosed departures (the
      pointwise-envelope carrier `Limit.EnvBound` in place of `X_*` with a horizon-graded constant,
      the two-sided window where the source states `[0,T]`, `MATH-P08-Wreal`'s three conjugate
      symmetries plus the datum's `L^2` size, `(d : R) < q_0`, and the order-`0` `max 1` clamp)
      together with `Limit.GevData`'s mode-uniform datum half and
      `Limit.EquilibriumClass.hstar`'s weak-coupling threshold (`MATH-P10a-penrose-general`), and
      equilibrium fibrewise moment measurability remains explicit; order-`0` reflection symmetry,
      forward forcing measurability and forcing-pairing window integrability are derived at the
      constructed solution."
tags:
  - landau-damping
  - p23
  - global-data
  - headline
  - bootstrap
  - licences
---

# `LandauDamping/Limit/GlobalData/Headline.lean`

P23 **Layer J item J4**, the packet's deliverable: **the first statement in this project in which
`thm:P14-main`'s conclusion holds with no `LandauDamping.GlobalData` hypothesis.**

## Main theorems

- `global_bound_of_classes` — `∃ A ρ C_HL, 0 ≤ C_HL ∧ (three pinnings) ∧ ∀ ε₀ ∈ (0, ε_*],
  SmallData … → ∀ T ≥ 0, Rho_eps P ρ T ≤ 2K_ρε₀ ∧ Ener_eps P (𝖡A) T ≤ 2K_Eε₀ ∧
  Diss_eps P (𝖡A) T ≤ C_diss·ε₀`.

## Mathematical role

`LandauDamping.global_bound` (`Gevrey/GlobalClosure/Main.lean`) proves `thm:P14-main` conditional
on **exactly one** thing: a term of `LandauDamping.GlobalData`. Item J3
(`Limit.exists_globalData_of_classes`) exhibits such a term from an equilibrium class, an initial
class and the two data bundles. This module composes the two.

Rather than quantifying over the bundle, the statement exhibits the two objects the source's own
quantities are functionals of — the velocity-moment family `A` and the density `ρ` — and pins them:

- `∀ α, A 0 α = f_in α` — `A` starts at the given datum, at **every** velocity-moment order;
- `A` solves `eq:reg-profile` on the forward half-line, at the given `ε`, `W` and `f⁰`;
- `∀ t k, ρ t k = FieldTrace.densityTrace ε (A t 0) t k` — `ρ` is `A`'s own regularized density.

`LandauDamping.GlobalData` never appears in the statement. Without the three pinnings the all-zero
family would satisfy it (`run_acceleration.md` §7; `Limit.scatteringData_zero` is the live
precedent), so they are part of the theorem, not decoration.

## ⚠ What "unconditional" does and does not mean here

**Unconditional on the bundle, not unconditional full stop.** The equilibrium fibre-measurability
input `hf0meas` remains explicit (`MATH-P22-equilibrium-fibre-measurability`). The two
solution-dependent analytic facts are now derived inside item J3.

The fourth licence, `hcconj` (the order-`0` reflection symmetry), was **removed 2026-09-05**: it is clause 12 of `Limit.exists_regProfileSolution_globalData13_unconditional`, propagated from the datum by ODE uniqueness (`Limit.conjSymmetric_of_duhamel` at the horizon family, bridged by `Limit.conjSymmetric_glue_of_horizonFamily`). Its earlier attribution to `MATH-P08-conjsym-open` was too pessimistic — that entry is the *equivalence* "real a.e. iff conjugate-symmetric transform" and its missing Mathlib conjugation law, whereas the licence asked only for bare conjugate symmetry of one constructed object. `MATH-P08-conjsym-open` itself stands.

and the theorem is about the **regularized** profile equation at a fixed `ε > 0`; the `ε → 0` limit
that would remove the regularization is `thm:P15-limit`, which this project does not prove.

Any sentence claiming that `thm:P14-main` is now unconditional — in a docstring, on a module page,
in `All.lean`'s disclosure block or in `Book/MainResults.lean` — is **false**. The correct sentence
is: *`global_bound`'s `GlobalData` hypothesis is discharged; equilibrium fibre measurability and the
regularized-construction departures remain.*

## The scalar side conditions

`global_bound`'s eight side conditions are all in hand at this instantiation: `hq`, `has`, `hathr`
are this theorem's own binders; `hg` is `Volterra.Resolvent.gammaRes_pos` at
`EquilibriumClass.hlam0` and `EquilibriumClass.hstar` (`eq:P10a-star`'s weak-coupling threshold);
`hCR0` is `Volterra.Resolvent.kappa0_nonneg`; `hCW0` is `hCW`; and `hCb1`/`hCb2` are
`Limit.Cb1Of_nonneg` / `Limit.Cb2Of_nonneg`, both `Real.sqrt_nonneg`.

## Interval and regime

Every horizon `T ≥ 0`, every `ε₀ ∈ (0, ε_*]` at `Limit.epsStarAt` evaluated at this packet's own
constants, `0 < ε ≤ 1` with `ε ≤ ε₁` (`eq:P13-eps0`), `(d : ℝ) < q₀`, `0 < C_W`, `γ_W ≥ 1`,
`d < 2⌊m⌋`, `P.a < P.s`, `P.a < (3P.s − 1)/2`.

## Compatibility notes

- **The three headline constants are written out in full.** `Density.KRho`, `KEnerAt`, `Cdiss` and
  `epsStarAt` are all applied at the same eleven pinned constants item J3's `GlobalData` type
  carries; the statement is deliberately self-contained rather than abbreviating through the bundle
  it does not mention.
- **`SmallData` is read at `fun α => mixedCoeffUncurry (f_in α)`**, converted to
  `GlobalData.fincoeff` inside the proof through item J3's third conclusion `G.data13.fin = f_in`.
  That conclusion exists for this step.
- **`Rho_eps P G.data13.rho T` and `Rho_eps P G.rhohat T` are definitionally equal**, and likewise
  for `Ener_eps`/`Diss_eps` against `G.fcoeff`, since `GlobalData.rhohat`/`fcoeff` are plain
  projections — so `global_bound`'s conclusion transports with no rewriting.

## Downstream users

- `LandauDamping.Book.main_global_bound_of_classes` (`Book/MainResults.lean`), the public alias.

## Deferred tasks

- No `sorry`/`admit`/`axiom`; both `global_bound_of_classes` and its alias are probed in
  `Meta/AxiomsAudit/GlobalData.lean`.
- Equilibrium fibre measurability remains an explicit registered input.
- **This is not the capstone.** The damping headline `Book.main_damping = Limit.damping` is
  conditional on `Limit.ScatteringData`, a 25-field bundle inhabited only by
  `Limit.scatteringData_zero`. Between J4 and a nonvacuous damping theorem lie P15 Layer D/E
  (`prop:P15-cauchy`, `thm:P15-limit` — blocked by `MATH-P15-cauchy-derivloss`, a gap in the
  *source*), the inhabitation of `ScatteringData`, and `MATH-P15-duhamel-F5`.
