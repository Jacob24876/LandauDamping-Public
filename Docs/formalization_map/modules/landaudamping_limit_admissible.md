---
module_path: LandauDamping/Limit/Admissible.lean
import_path: LandauDamping.Limit.Admissible
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p10a-resolvent-perturbative
alignment:
  - label: ass:P10a-analytic
    declaration: EquilibriumClass
    status: partial
    divergence: "The class bundles `ass:P10a-analytic`'s three clauses (`hC_f0`, `hlam0`, `hf0dec`)
      verbatim, together with `eq:P10a-star` and with the four equilibrium hypotheses P13 carries on
      the velocity fibre; the source states each separately. Two things are added because the
      repository's endgame lives on the coefficient carrier and the source works on the velocity
      fibre throughout: the moment family `f0` and the landed naming equation
      `hf0hat : forall v, f0hat v = f0 0 0 v`, which is the only place the two representations meet.
      No `2pi` factor and no transform: `f0hat` is a binder plus that equation."
  - label: eq:P10a-star
    declaration: EquilibriumClass
    status: proved
  - label: thm:P10a-existence
    declaration: resolvent_of_equilibriumClass
    status: partial
    divergence: "Inherits `thm_P10a_existence`'s own divergence (the added hypothesis
      `Measurable f0hat`, which the source leaves implicit) and states its conclusion at
      `Volterra.Resolvent.kernP10 W EC.f0hat` rather than at `Density.Kern W EC.f0hat`. Those two
      kernels differ by a cast, `((|k| : R) : C)^2` versus `((|k|^2 : R) : C)`, and bridging them is
      register entry `MATH-P10a-downstream-unconditional`'s seam, deliberately not attempted here."
  - label: ass:P07-f0
    declaration: EquilibriumClass
    status: partial
    source: p07-energy-linear-background
    divergence: "Only the clauses this repository's coefficient carrier can state: the
      velocity-moment naming predicate `IsVelocityMomentFamily f0` and the spatial homogeneity
      `hf0hom`, together with P13's transcription of the Gevrey/moment budget as
      `hG0bd : exp(lambda_1 <zeta>^{s*})(||f0hat zeta|| + <zeta>||grad f0hat zeta||) <= G0`. The
      source's own per-derivative `L^2_v` display is not restated here; that it must be assumed
      rather than derived is register entry `MATH-P07-F2`, and the moment/Gevrey half's witness is
      `MATH-P07-maxwellian`."
tags:
  - landau-damping
  - p19
  - admissibility
  - hypothesis-bundle
  - equilibrium
  - initial-data
---

# `LandauDamping/Limit/Admissible.lean`

The two classes `landau_damping` quantifies over: an *admissible equilibrium* and an *admissible
initial datum*. Both are, today, long lists of hypotheses scattered across the packets that consume
them; this module bundles each list once, so a later packet quotes one name instead of re-reading a
fifty-field structure.

## Main definitions

- `EquilibriumClass` — `ass:P07-f0` + `ass:P10a-analytic` + `eq:P10a-star` + P13's four equilibrium
  hypotheses, over the coefficient-carrier moment family `f0`, the velocity-fibre pair
  `(f0hat, gradf0hat)` it names, and the constants `G_0`, `C_{f0}`, `lambda_0`. The potential's
  constant `C_W` is a **parameter**, because `eq:P10a-star` couples it to the equilibrium's.
- `InitialClassAt` — P13's H27/H28/H29/H31 at a **parameter** Gevrey radius `lam'`, plus the
  smoothness field `hsmin` and the two arithmetic side conditions `hlamlo : lam P 0 <= lam'` and
  `hlamhi : lam' <= P.lam1` that bound the admissible radius window. **`eps`-free**. All three
  analytic fields are at the Gevrey exponent **`P.s`** since 2026-09-04 (`hregin` from R2 Stage A,
  `hL2in`/`hbddin` from R2 Stage C); see the compatibility note.
- `InitialClass` — the `@[reducible]` abbreviation `InitialClassAt P P.lam1 f_in`, i.e. the
  **source's own reading** at the full radius `lambda_1`. At that radius the two arithmetic fields
  are the theorems `Limit.lam_zero_lt_lam1` and `le_rfl`, so `InitialClass` asks exactly what it
  asked before the radius became a parameter, and every landed `(IC : InitialClass P f_in)` binder,
  projection and constructor literal elaborates unchanged.

## Main theorems

The projections below are declared inside `namespace EquilibriumClass` / `namespace InitialClass`
and are used through dot notation (`EC.hf0bd`, `IC.hintin`).

- `zero_le_weight_order`, `zero_le_lam1` — two `LDParameters` facts, stated locally because their
  landed twins (`Density.zero_le_sigma_add_b_add_five`, `Density.lam1_pos`) live in the
  `Gevrey/Density/` import island this module deliberately does not reach.
- `hf0bd` — **P13 H11, derived** (`EquilibriumClass.hf0bd`), and the reason the class has no `Mbd` field:
  `||f0hat zeta|| <= C_{f0}` is free from `ass:P10a-analytic`, because `e^{-lambda_0||eta||} <= 1`.
- `norm_f0_zeroMode_le` — the same bound **on the coefficient carrier**:
  `||f0 0 0 xi|| <= C_{f0}`, by `hf0bd` composed with the naming equation `hf0hat`. This is the
  form the `eps -> 0` pointwise profile equation consumes, where the background multiplier
  `(grad_v f0hat)_0` is evaluated at a point that moves with the time and an `L^2` bound on the
  equilibrium therefore cannot control it. No new mathematics: it is `ass:P10a-analytic` read at
  the zero mode.
- `one_le_gevrey_factor`, `gradf0hat_apply_le`, `f0hat_le_G0` — the two halves of
  `hG0bd` separately, the Gevrey factor being `>= 1`.
- `differentiable_f0hat` — `hgrad`'s only downstream use.
- `f0_zero_apply`, `f0_eq_zero_of_ne` — the seam, in both directions.
- `resolvent_of_equilibriumClass` — **`thm:P10a-existence` at the class**: the Volterra resolvent of
  `ass:P10a-resolvent` exists, with the explicit constants of `eq:P10a-CRgamma`.
- `globalData13_equilibrium_fields` — a typechecked assertion that the class's fields are exactly
  `GlobalData13`'s four equilibrium hypotheses, at `Mbd := C_{f0}`.
- `radius_nonneg`, `lam_le_radius` — the two consequences of the radius window every consumer spends:
  `0 <= lam'` (from `lam P 0 > 0`) and `lam P t <= lam'` at every `t >= 0` (from
  `Limit.lam_le_lam_zero`).
- `exists_bound_norm` — `hbddin`'s weighted sup bound transferred to the bare fibre,
  because `sobolevGevreyWeight (sigma+b+5) lam' s >= 1`.
- `aestronglyMeasurable_norm_fibre` — measurability of `|| f_in 0 k . ||`, read off
  `hL2in` at `alpha = 0` on the velocity fibre, so no `xToEuclidean` chart reconciliation is needed.
- `hintin` — **P13 H30, derived, at every `eps > 0`** (`InitialClass.hintin`).
- `globalData13_initial_fields` — the same typechecked assertion for the five initial-datum fields.

## Mathematical role

### The seam between two representations of the equilibrium

P13's four equilibrium hypotheses (`GlobalData13.hgrad`/`hG0bd`/`hf0meas`/`hf0bd`) are statements
about the **velocity fibre** — a function `f0hat : EuclideanSpace R (Fin d) -> C` and its Fréchet
derivative — while `Limit.RegProfileSolution.f0` is the **moment family** on the coefficient
carrier. The two meet only through the landed naming equation
`hf0hat : forall v, f0hat v = f0 0 0 v`, quoted verbatim from `Limit.bgTrace_integrand_eq` /
`Limit.volterra_hprofile_of_solution`. There is no `2pi` factor and no transform:
`Limit/Profile/Volterra.lean` states that explicitly and flags itself as the one place a wrong
normalization constant would survive `ring`. A class without `f0hat`, `gradf0hat` and `hf0hat` could
not state the hypotheses it exists to bundle.

### Why `InitialClass` is `eps`-free

Of P13's five initial-datum fields, only H30 (`hintin`) mentions the regularization. It is
*derivable* at **every** `eps > 0`: `hbddin` plus `1 <= sobolevGevreyWeight` bounds
`|| f_in 0 k . ||` itself, and `Theta_eps(eta - .)` is a nonnegative integrable function
(`FieldTrace.integrable_thetaepsHeat`, composed with `Integrable.comp_sub_left`, legitimate because
`volume` on `EuclideanSpace` is translation- and negation-invariant). The `eps`-uniform form is the
one the `eps -> 0` limit needs, and it is free — so the class stays `eps`-free, which is the right
shape for a headline: a datum whose *admissibility* depended on the regularization would be the
wrong object to quantify over.

### The three elaboration probes

`resolvent_of_equilibriumClass`, `globalData13_equilibrium_fields` and
`globalData13_initial_fields` are deliberately trivial or near-trivial, and that is the point: each
is a typechecked assertion that the class's fields are *exactly* the hypothesis list it claims to
bundle. If one field had the wrong shape — a missing coercion, a swapped argument, a `jbr` where a
`||.||` belongs — those lines would fail to elaborate rather than let the class diverge silently
from its claim.

## Interval and regime

Nothing here is time-dependent. `InitialClassAt`'s weight is at a **fixed** Gevrey radius `lam'`
in the window `lam P 0 <= lam' <= lambda_1`, deliberately not the solution-side
`(sigma+1, lam P tau, s)` weight, and it is that fixedness which makes `InitialClassAt.hintin`
go through. `hintin` holds at every `eps > 0`.

## R11 Part A — the radius became a parameter (2026-09-11)

`InitialClassAt P lam' f_in` replaces the landed `InitialClass P f_in`, which is retained as the
abbreviation at `lam' = P.lam1`. **No landed statement changes strength**: at `lam' = P.lam1` the
three analytic fields are character-for-character the P13 ones, and the two new arithmetic fields
are provable there with no data.

The point of the parameter is that at `lam' = P.lam1` the class is **not derivable** from what the
public headline carries, and at any `lam' < P.lam1` it **is**. The three analytic fields measure the
datum against `<k,xi>^{sigma+b+5} e^{lam' <k,xi>^{s}}`, while `Limit.GevData.hingev` supplies
`e^{lambda_1 <k,xi>^{s}} ||f^in_alpha|| <= G_in`; at `lam' = lambda_1` the exponentials cancel and
the bare polynomial is left, and at `lam' < lambda_1` the surplus `lambda_1 - lam'` pays for the
polynomial through `AnalysisBase.Analysis.rpow_mul_exp_neg_rpow_le`. That construction is
`Limit.initialClass_of_momentGev` (`LandauDamping/Limit/DatumRadius.lean`), and it is what
discharges the `InitialClass` licence of `DEC-R10-fielddamping-sibling-not-headline`.

The two side conditions are **fields** rather than hypotheses of each consumer because every
consumer of the analytic fields spends at least one of them, so carrying them in the bundle turns
the twenty-odd pass-through consumers into a one-implicit-binder edit with zero proof lines.

## Compatibility notes

- **All three analytic fields are now at `P.s`** (`MATH-MAIN-same-exponent`). `hregin` moved on
  2026-09-04 in R2 Stage A; `hL2in`/`hbddin` moved the same day in R2 Stage C. Every move is a
  **hypothesis weakening**, never a theorem weakening: `W_{.,lambda_1,s} <= W_{.,lambda_1,s*}`
  pointwise (`Density.sobolevGevreyWeight_mono_exponent`), so the `s` form asks *less* of the datum
  and the headline that consumes the class is correspondingly stronger.
  `hregin`'s consumers are `Limit.Existence.HiClass`'s `hinsm` (which reads the `ContDiff` conjunct
  only, through the weight-generic `contDiff_coeff_of_weightMul`),
  `Limit.GlobalData.SourceHin.continuous_fibre` (same, through the weight's continuity and
  nonvanishing), and the `GlobalData13.hregin` thread that reaches `Density.Nb_Hin_le`. That last
  one is why it moved: since `SmallData`/`gevreyNormSharp` are measured at `P.s`, the whole
  `N_b[H^in]` chain runs at `P.s`, and item 11b's Sobolev sup-embedding needs `S3RegX` at the
  conclusion's own weight. There is no cheap transfer inside `S3RegX` in either direction — its
  `Integrable`/`MemLp` conjuncts are conditions on iterated coordinate derivatives, so a weight
  change there costs a Leibniz development.
  `hL2in`/`hbddin` moved at no cost at all: `Density.Nb_Hin_le` was already weakening them to `P.s`
  on entry, so retyping the fields **deletes** a step rather than adding one
  (`Density.integrable_weighted_fibre_sq_s` and `Density.bddAbove_weighted_fibre_s` survive as the
  recorded certificate that the retype only weakens the class). Their other consumers —
  `InitialClass.exists_bound_norm`, `Limit.exists_fibreBound`, `Limit.gevBound_datum` — only ever
  use `1 <= W`, which holds at every exponent, and `Limit.gevBound_datum` has no consumer at all.
- **`Limit.GevData.hingev` is a different object; it moved in the same repair's final stage.** It
  is the *mode-uniform* datum envelope this class does not supply (`hbddin` is a `BddAbove` per
  mode), it lives in `Limit/Existence/Gevrey/Envelope.lean`, and it seeds the solution carrier's
  Gevrey envelope — so the whole of `Limit/Existence/Gevrey/` moved to `P.s` with it (2026-09-04),
  and `MATH-MAIN-same-exponent` is closed.
- P13's H27–H31 are *field positions in `GlobalData13`'s signature*, not labels in the source tex, so
  `InitialClass` carries no `alignment:` row of its own; the labelled statement they serve is P13's
  improvement theorem, on `landaudamping_gevrey_globalclosure_data.md` and P13's own pages.
- `EquilibriumClass` deliberately has **no** `Mbd` field: see `EquilibriumClass.hf0bd`. A reader
  comparing field lists against `GlobalData13` would otherwise think a hypothesis was dropped.

## Downstream users

`Limit/AdmissibleWitness.lean` (both inhabitations); `Limit/EpsilonLimit/Equation.lean`, whose
`EpsilonLimitEquationSetup` carries an `EquilibriumClass` as its `equil` field and spends it only on
`norm_f0_zeroMode_le`; and whichever packet states the headline.

## The `hsmin` field (2026-09-06)

`InitialClass` gained a fifth field, `hsmin : ∀ k, ContDiff ℝ ∞ (fun ζ => f_in 0 k (xToEuclidean ζ))`.

**It is not a new hypothesis.** Until item (a) of `MATH-R9-limit-class-membership` that fact was
the first conjunct of `hregin` itself, since `FieldTrace.S3RegX` opened with `ContDiff ℝ ∞` and
`FieldTrace.contDiff_coeff_of_weightMul` carries smoothness between the weighted and the bare
fibre in either direction; the class therefore has exactly the strength it had before. It is
spelled out because `S3RegX` now records only the finitely many derivatives its `L^p` clauses use,
while `Limit.MomentData.hinsm`/`hinsmAll` read the initial fibre's derivatives at **unbounded**
multi-index order (`EquilibriumClass.hf0vel`'s shape). Both producers discharge it for free
(`initialClass_zero` at the constant, and the `GlobalData13` thread by forwarding).

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Both classes are inhabited by the all-zero datum** (`Limit/AdmissibleWitness.lean`), so a
  headline quantifying over them proves nothing by itself: the nondegeneracy conjunct is the
  headline's obligation, not the class's.
- The `kernP10` ↔ `Density.Kern` cast bridge is `MATH-P10a-downstream-unconditional` and is not
  attempted here. **It has since been proved elsewhere** — P22 Layer E1,
  `Volterra.Resolvent.kernP10_eq_Kern` in `LandauDamping/Limit/GlobalData/Resolvent.lean`, where
  `Limit.resolvent_fields_of_equilibriumClass` also restates this module's
  `resolvent_of_equilibriumClass` at `Density.Kern W EC.f0hat`. The declaration *here* is
  unchanged and its `alignment:` row above stands verbatim: it still concludes at `kernP10`, and
  the register entry is narrowed rather than closed (its first clause — every landed P10–P15
  theorem still quantifying over an abstract resolvent — is untouched).

## R2 — the same-exponent datum migration (`MATH-MAIN-same-exponent`, closed 2026-09-04)

The page's earlier note that `Limit.GevData.hingev` "is still at `s*`" is superseded: it moved to
`P.s` in the final stage of the repair, together with the whole solution carrier
(`Limit/Existence/Gevrey/*`, `Limit/Existence/Rhs.lean`) and its downstream consumers.
`Limit.EquilibriumClass.hG0bd` stays at `P.sstar` and is exempt: that exponent is the **source's**
(`ass:P07-f0` measures `f^0` at `e^{lambda_0 |grad_v|}`), and `Limit.GevBound.mono_exponent_down`
bridges it down into the `P.s`-typed carrier at the same radius and constant, for free.
Nothing in the public initial-datum class is at `P.sstar` any more.
