---
module_path: LandauDamping/Limit/GlobalData/TimeReg.lean
import_path: LandauDamping.Limit.GlobalData.TimeReg
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p13-density-bootstrap-improvement
tags:
  - landau-damping
  - p23
  - global-data
  - reg-profile
  - continuity
  - measurability
---

# `LandauDamping/Limit/GlobalData/TimeReg.lean`

P23 **Layer H**, items H1-H4: the **time regularity** of a `Limit.RegProfileSolution`, and the four
`GlobalData` obligations that follow from it.

## Main theorems

- `norm_regProfileRhs_zero_le_of_envBound` — the order-`0` vector field bounded uniformly in the
  mode `k` **and** in the velocity frequency `eta`. The estimate the Lipschitz modulus is built
  from; both legs are the landed `Limit.norm_regBg_le_envBound` and
  `Limit.norm_regQuad_le_envBound`.
- `continuous_solution_in_time` — **item H1** (umbrella E6). `Continuous fun p : R x E =>
  S.a p.1 0 k p.2`, the JOINT statement.
- `continuous_densityTrace_of_solution`, `measurable_densityTrace_of_solution` — **item H2**. The
  regularized density trace, continuous and (the shape every consumer's binder has) measurable in
  time, at every mode.
- `continuous_traceRreg_of_densityTrace`, `continuous_traceRreg_of_solution` — **item H3**.
  `Limit.traceRreg` is CONTINUOUS in time, not merely measurable, because at the regularized
  density the mode sum is finite.
- `rhoIntegrand_eq_ofReal_traceRreg_sq` — **item H4**, first half.
  `LandauDamping.rhoIntegrand` *is* `ofReal (jbr t ^ (2b) * traceRreg t ^ 2)` at the regularized
  density; the landed `Limit.ofReal_jbr_rpow_mul_traceRreg_sq_le_rhoIntegrand` is only the `<=`
  half, and the reverse is exactly what P23 item G4's finite mode support buys.
- `hfinRho_of_solution` — **item H4** (umbrella E7). `GlobalData13.hfinRho`: the density
  integrand's lower integral over `Set.Ioc 0 T` is finite at every `0 <= T`.

## Mathematical role

Everything the `GlobalData13` assembly needs about the density **in time** reduces to one
statement: the order-`0` moment field is jointly continuous in `(t, eta)`. That statement is not a
formality.

**Separate continuity in `t` and in `eta` gives neither joint continuity nor joint measurability** —
a separately continuous function is Borel only by a Baire-class argument Mathlib does not have. What
makes the joint statement true here is a modulus of continuity in `t` that is **uniform in `eta`**,
and the whole cost of item H1 is producing that modulus:

1. `Limit.RegProfileSolution.heqn` differentiates the time fibre, with derivative
   `Limit.regProfileRhs ... 0 k eta`;
2. that derivative is bounded uniformly in `(k, eta)` — `Limit.EnvBound`'s weight
   `<k,eta>^{q0}` is `>= 1` at `q0 >= 0`, so a weighted bound is a bare bound at every frequency,
   and `Limit.norm_regBg_le_envBound`/`Limit.norm_regQuad_le_envBound` deliver the `(k, eta)`-free
   `Limit.volterraBgBound` and `Limit.volterraNlBound`;
3. `hSloc` — P23 item G2' `Limit.envWindow_of_solution` at the constructed solution — replaces the
   horizon-graded budget by ONE constant on the window, and `Limit.volterraNlBound_le` reads the
   remaining `|s|` at the window's endpoint, so the constant depends on `T` alone;
4. `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on the convex `Set.Icc (-T) T` converts
   that into an `L`-Lipschitz estimate in `t`, with the SAME `L` at every `eta`.

The `delta/2` argument then splits the increment into a time leg (step 4) and a frequency leg
(`hsm` through `Limit.continuous_of_contDiff_chart`), the window being `[-(|t0| + 1), |t0| + 1]` so
that every competitor within distance `1` of `t0` lies in it.

## What this module discharges

`measurable_densityTrace_of_solution` is, verbatim, **four distinct landed binders** that no
theorem in either repository supplied:

- `Limit.hI_of_traceRreg`'s `hmeas` (`Limit/GlobalData/Trace.lean`);
- `Limit.measurable_traceRreg`'s `hmeas` (`Limit/GlobalData/Integrability.lean`);
- `Limit.integrable_of_solution_scalars`'s `hrho` (P22 item D3, same file);
- `GlobalData13.hrhomeas` (P13 H15) at the section-3 pinning
  `rho := fun t k => densityTrace eps (S.a t 0) t k`.

They are the same proposition, so landing it once closes all four. The `Limit.rhoIntegrand`
spelling needs **no new declaration**: the landed `Limit.measurable_rhoIntegrand_of_solution` takes
exactly this hypothesis, and adding an alias would be a wrapper of a wrapper.

## Why H1 needs `heqnR`, and why that is not an open conditionality

`Limit.RegProfileSolution.heqn` records `eq:reg-profile` **only for `0 <= t`**, and no other field
of that structure says anything about `S.a t` at `t < 0`: `hvel` is an algebraic identity satisfied
by the zero family, `hmeas` is measurability, `hf0hom`/`hf0vel` are about the equilibrium. So a
bundle whose moment family is arbitrary — bounded, smooth in `eta`, measurable — on the negative
half-line satisfies every field and every hypothesis the blueprint lists for item H1, while failing
its conclusion. The blueprint's H1 `deps:` list names `RegProfileSolution.heqn` and concludes
`Continuous` on all of `R x E`; **that combination is not provable**, and the defect was found by
elaborating the signatures before writing any proof.

Every theorem here that touches the time variable on all of `R` therefore takes the equation at
every real `t` as the named hypothesis

    heqnR : forall t k eta, HasDerivAt (fun s => S.a s 0 k eta)
              (regProfileRhs eps W S.f0 t (S.a t) 0 k eta) t

At `t >= 0` this **is** `RegProfileSolution.heqn` (`Limit.regProfileRhs_apply` is `rfl`); its entire
content is the extension to `t < 0`. It is not an open conditionality: the construction proves it,
and in the same commit it became the ELEVENTH conclusion of
`Limit.exists_regProfileSolution_globalData13_unconditional`, free — `Limit.regProfileSolution_of_
glue`'s own `heqn` argument is already global in `t`, and that proof binds it and used to discard
everything below `t = 0`. See `DEC-P23-regprofilesolution-heqn-one-sided` and the compatibility note
on `landaudamping_limit_globaldata_solution.md`.

Why the consumer needs the global form at all: `Limit.volterra_integrability_of_solution` takes
`hcont` globally, because the landed `hbgxi`/`hnlxi` clauses of
`Limit.volterra_hprofile_of_solution` quantify over **every** real time
(`DEC-P22-volterra-integrability-needs-E6`).

## Why `traceRreg` is continuous and not merely measurable

`Limit.measurable_traceRreg` routes around the real `tsum`'s discontinuity at the summability
boundary by passing through `[0, infinity]`, because in general the sum can diverge. At the
**regularized** density it cannot: `Limit.Jeps` carries the cutoff `Pi_eps` as an outer factor, so
the summand vanishes off the `Finset` `Limit.regModes`
(`Limit.bareTrace_Jeps_eq_zero_of_not_mem_regModes`, P23 item G4's mechanism), `tsum_eq_sum` turns
the sum into a FINITE sum, and a finite sum of continuous functions is continuous. The same
observation is what makes `rhoIntegrand_eq_ofReal_traceRreg_sq` an equality rather than the landed
inequality.

## H4 needs no measurability, and no joint continuity

`hfinRho_of_solution` is independent of H1, H2 and `heqnR`. `MeasureTheory.lintegral_mono_ae` asks
for no measurability of the majorized function, so the chain is: the integrand equals
`ofReal (<t>^{2b} R(t)^2)`; `R <= C_T^reg . E` on `Set.Ici 0` (`Limit.traceRreg_le_enerFun`, whose
`hvel` slot is P23 item G3's ninth conclusion); `E` is continuous there
(`Limit.continuousOn_enerFun_of_solution`, whose `hgev` slot is P23 item G2
`Limit.gevWindow_of_solution`); so `<t>^{2b}(C_T^reg . E)^2` attains a maximum on the compact
`Set.Icc 0 T`; and a constant has finite lower integral over a bounded window.

**The blueprint prints an `hmeas` binder for item H4. It is dropped, not carried** — an unused
hypothesis would make the theorem strictly weaker for no gain, and the measurability its siblings
want is the landed `Limit.measurable_rhoIntegrand_of_solution` fed by
`measurable_densityTrace_of_solution`.

## Interval and regime

Every `d`, every `0 < eps`. `q0 >= 0` for H1; `q0 > d` for H2/H3, and that threshold is spent in
exactly one place — `Limit.continuous_densityTrace_of_envBound`'s fibre majorant — and nowhere else
in this module. `C_W > 0`, `gamma >= 1`, a potential obeying `ass:P00-potential`. H1-H3 hold at
**every real time**, with no sign condition. H4 is stated on `Set.Ioc 0 T` at every `0 <= T` and
additionally needs `eps <= 1` and `d < 2 floor(P.m)`, both inherited verbatim from
`Limit.traceRreg_le_enerFun` and neither removable here. Only the multi-index `0` appears anywhere
except in H4's four inherited hypotheses, which range over `multiIndexLeDeg d floor(P.m)`.

## Page status: `production`, and why

`scripts/check_page_status.py`'s criterion is `production` iff the module assumes nothing. Every
hypothesis of every headline here passes the sharpened *reusability* test the sibling page
`landaudamping_limit_globaldata_modulus.md` states: the repository proves each at a concrete,
nondegenerate instance. `henv` and `hsm` are conclusions 3 and 4 of
`Limit.exists_regProfileSolution_globalData13_unconditional`; `hSloc` is P23 item G2'
(`Limit.envWindow_of_solution`); `hgev` is P23 item G2 (`Limit.gevWindow_of_solution`); `hvel` is
that theorem's ninth conclusion (P23 item G3); `hreg`/`hL2`/`hfinA` are its clauses 5-7;
`hf0env` is `Limit.MomentData.hf0env` at `alpha = 0`; and `heqnR` is its eleventh conclusion, added
in the same commit as this module. No clause of any conclusion rests on something nothing in the
tree supplies.

## Compatibility notes

- **No `alignment:` row.** The blueprint assigns items H1-H4 no `label:` — they are regularity
  statements about a constructed object, not transcriptions of a source statement — and marks all
  four `faithfulness: exact`. The page's `source:` names the paper whose hypotheses H15 and H23 fix
  the *shape* the assembly asks (per-mode measurability of `rho-hat_eps`, and finiteness of the
  density integrand on a forward window).
- **Item H1's signature differs from the blueprint's in two recorded ways, both in the direction of
  a stronger theorem, plus one in the direction of a weaker one.** Stronger: the envelope
  hypothesis is the order-`0` pair `{S : R -> R}` / `henv : forall t, EnvBound q0 (S t) (S.a t 0)`
  rather than the blueprint's GRADED `{S : R -> N -> R}` / `forall t beta, ...`, and `hSloc` is
  correspondingly order-`0`; the graded form implies the order-`0` form at `S' t := S t 0`, so this
  is a generalization, and it matches the shape `Limit.volterra_integrability_of_solution` and
  `Limit.continuous_densityTrace_of_envBound` already use and that P23 item G2' produces. Weaker:
  the added `heqnR`, discussed above. Neither is a `divergence:` row, there being no label.
- **Item H3's declaration is `continuous_...` where the blueprint names `continuousOn_...` on
  `Set.Ici 0`.** The argument needs no sign condition, so it is stated on all of `R`, at a general
  family rather than at a solution, with `continuous_traceRreg_of_solution` as the solution-level
  instance. A strengthening.
- **`Background.streamSymbolA_eq_sobolevGevreyWeight` must be qualified here.** It lives in
  `LandauDamping.Background`, which this module does not `open`; the sibling
  `Limit/GlobalData/Trace.lean` does, which is why the same `rw` is unqualified there.
- **`pow_le_pow_left` does not exist in this Mathlib.** The squaring step in `hfinRho_of_solution`
  is `nlinarith [hR0, hCT t htI]`, from `0 <= R` and `R <= C`.
- **`abs_add` does not exist in this Mathlib either.** The window membership in
  `continuous_solution_in_time` uses `abs_sub_abs_le_abs_sub`, the same lemma
  `Limit/Profile/VolterraIntegrability/Continuity.lean` reaches for.

## Downstream users

None yet, by declaration. The four intended consumers of `measurable_densityTrace_of_solution` are
listed under "What this module discharges"; `hfinRho_of_solution` is `GlobalData13.hfinRho` and
`Limit.integral_jbr_rpow_mul_traceRreg_le`'s `hfinRho` slot. The compositions belong to P23 Layers
I and J, which this packet does not start.

**UPDATED at the P23 Layer J landing (2026-08-30).** This section's "none yet" is no longer
true: `Limit.globalData13_of_solution` (`Limit/GlobalData/Data13.lean`),
`Limit.exists_globalData_of_classes` (`.../Assembly.lean`) and
`Limit.global_bound_of_classes` (`.../Headline.lean`) are live consumers of this module,
directly or through one hop. `thm:P14-main` now holds at a constructed solution with no
`GlobalData` hypothesis; what it still carries is the four analytic licences of
`DEC-P23-headline-licences` and the fixed regularization parameter.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`DEC-P22-volterra-integrability-needs-E6` is RESTATED, not closed.** Item H1 lands its `hcont`
  in the exact shape the entry names, so the mathematical half of the deferral is discharged; the
  entry stays open because the *composition* — feeding `continuous_solution_in_time` to
  `Limit.volterra_integrability_of_solution`'s `hcont` and `Limit.MomentData.hf0sm` to its
  `hf0cont` — is P23 item I2 and no declaration performs it yet. The restatement records that the
  discharge is now a two-line application rather than an open analytic gap, and that H1's own
  `heqnR` hypothesis (not anticipated by the entry) is supplied by
  `Limit.exists_regProfileSolution_globalData13_unconditional`'s eleventh conclusion.
- **`DEC-P23-regprofilesolution-heqn-one-sided`** — the finding that `RegProfileSolution.heqn` is
  one-sided while its consumers need the two-sided form, the repair chosen (a conclusion on the
  constructed solution plus a named hypothesis here), and the two routes rejected.
- **`HYG-axioms-audit-hard-cap` is CLOSED, and this module's six headline declarations are now
  probed.** The P23 Layer J landing split the audit into
  `Meta/AxiomsAudit/{Core,Limit,GlobalData}.lean` behind a re-export shell
  (`DEC-P23-audit-file-split`, GATE P23-D branch (D-i)), and `norm_regProfileRhs_zero_le_of_envBound`,
  `continuous_solution_in_time`, `continuous_densityTrace_of_solution`,
  `measurable_densityTrace_of_solution`, `continuous_traceRreg_of_solution` and
  `hfinRho_of_solution` each carry a `#print axioms` line in the `GlobalData` part.

## R2 — the same-exponent datum migration (`MATH-MAIN-same-exponent`, closed 2026-09-04)

The window-uniform Gevrey hypothesis threaded to `Limit.continuousOn_enerFun_of_solution` is at
`P.s` with `lam P 0 < lam'`. Pure threading -- no proof in this module reads the exponent.
