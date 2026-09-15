---
module_path: LandauDamping/Limit/Profile/Volterra.lean
import_path: LandauDamping.Limit.Profile.Volterra
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p11-density-source-easy-terms
alignment:
  - label: eq:P11-Hin-flat
    declaration: profileHin
    status: proved
  - label: eq:P11-Hnl-flat
    declaration: profileHnl
    status: proved
  - label: eq:P10-D-step2
    declaration: volterra_hprofile_of_solution
    status: partial
    source: p10-density-volterra-reduction
    divergence: "`eq:P10-D-step2` in the shape `Density.volterra_flat`'s `hprofile` field consumes,
      at `0 <= t`. It inherits `profile_duhamel_trace`'s two narrowings -- the outer symbol is the
      landed repaired `Pi_eps(k)` where the source's display carries `sigma_eps(k,xi)`, and the
      Fubini interchange is the explicit hypothesis `hFubini` -- and adds four integrability
      hypotheses that license splitting the `xi`- and `s`-integrals into their background and
      nonlinear halves. `f0hat` is carried as a binder plus `hf0hat` rather than substituted, because
      `Density.bgTrace` quantifies over a velocity-fibre function while `RegProfileSolution` holds a
      coefficient family."
  - label: eq:P11-D-exact-flat
    declaration: volterra_flat_of_solution
    status: partial
    divergence: "`Density.volterra_flat`'s conclusion is REPROVED on `0 <= t` rather than
      `volterra_flat` being instantiated, because its `hprofile` field is quantified over ALL real
      `t` while the Duhamel identity of `eq:P10-D-duhamel` holds forward in time only -- at `t < 0`
      the interval integral of `profileHnl` is not the empty-set integral that `Set.Ioc 0 t` gives on
      the other side. Everything else is the landed P11 material used unchanged, in particular the
      unconditional `Density.bgTrace_eq_neg_Kflat_mul`. `hprofile` at the given `(t, k)` is taken as
      a hypothesis, supplied by `volterra_hprofile_of_solution`."
tags:
  - landau-damping
  - p10
  - p11
  - volterra
  - density-trace
---

# `LandauDamping/Limit/Profile/Volterra.lean`

P10 Layer V (`GATE-C(b)`): `prop:P11-volterra-flat`'s `hprofile` slot, discharged for a
`RegProfileSolution`.

## Main definitions

- `profileHin` — `eq:P11-Hin-flat`'s initial-data term
  `Pi_eps(k) int Theta_eps(tk - xi) a_0(0,k,xi) dxi`. `t` enters **only** through the kernel.
- `profileHnl` — `eq:P11-Hnl-flat`'s nonlinear term, the `-int_0^t` of the traced quadratic term.
  Unlike `profileHin` it sees both `t` and `s`, and unlike `Density.bgTrace` it keeps the `l`-sum.

## Main theorems

- `intervalIntegral_eq_setIntegral_Ioc` — the one type mismatch between `Profile/Mild.lean`
  (`intervalIntegral`, because it comes from `integral_eq_sub_of_hasDerivAt`) and
  `Density.volterra_flat` (`Set.Ioc`, because P11 wrote it that way).
- `bgTrace_integrand_eq` — **the four-factor match**: item 17's background integrand *is*
  `Density.bgTrace`'s.
- `volterra_hprofile_of_solution` — `Density.volterra_flat`'s `hprofile`, proved.
- `volterra_flat_of_solution` — `eq:P11-D-exact-flat` for a `RegProfileSolution`, at `0 <= t`.

## Mathematical role

`Density.volterra_flat` proves `eq:P11-D-exact-flat` **from a named hypothesis**, and its own
docstring says why: `MATH-P10-regprofile` records that `eq:reg-profile` had no concrete Lean
realization, so P10's `ass:P10-D` was not available to be instantiated at `J^flat_eps`.
`Profile/Solution.lean` supplies that realization and this module pays the cost the register entry
names — "exactly the `hprofile` slot of `volterra_flat` and, through it, the `hvolt` slot of
`assembly_flat`".

## Downstream users

`Density.assembly_flat`'s `hvolt` slot, and every P11/P13 consumer that currently takes the Volterra
identity as a hypothesis.

## Compatibility notes

- **The four-factor match is done one factor at a time, on purpose.** `bgTrace_integrand_eq` equates
  two products of four factors, each written in a different landed spelling: `sum_j ... * ...` versus
  `Density.cdot` (deliberately **not** `inner`, so nothing conjugates); `FieldTrace.fieldCoeff`
  versus `CylinderFourier.fieldSymbol` (the same symbol with the density trace abstracted);
  `Complex.I * (v j : C)` versus `((Complex.I : C) . Density.cvec v) j`; and `gradVCoeff f0 0 j 0 v`
  versus `f0hat v`. All four are `rfl`-or-`ring` reconciliations *individually*, so a sign error in
  one would be absorbed by `ring` in the aggregate and produce a true-but-different identity that
  `volterra_flat` would then accept. They are matched as four separate `have`s and `ring` sees the
  whole product only afterwards.
- **The `-i.i` cancellation is not performed here.** `Density.cdot_fieldSymbol_smul_I` already did it
  once, inside `bgTrace_eq_neg_Kflat_mul`; the blueprint's convention (i) and
  `run_acceleration.md` §3.3 both say once only.
- **The `Pi_eps`-versus-`sigma_eps` divergence of blueprint finding F2 is NOT recorded on this
  module.** The landed `Density.bgTrace` already carries `Pi_eps` alone, so matching it *is* matching
  the corrected chain. The divergence is against the tex and is recorded on `Jeps_regBg_trace`
  (`Docs/formalization_map/modules/landaudamping_limit_profile_mild.md`). Recording it twice would
  double-count.
- **`MATH-P10-Hdef`'s separate `t`/`tau` dependence becomes a type-level fact.** `profileHin` and
  `profileHnl` are that entry's `H^in`/`H^nl` as named definitions, and the non-convolution structure
  the entry prices is readable off the types: `profileHin` sees `t` only through
  `Theta_eps(t.k - xi)`, while `Density.bgTrace` sees both `t` and `tau`.
- **Two defects in the blueprint's own label table, found by resolving the citations.** (1) The
  blueprint cites `eq:P11-Hdef-flat` for `profileHin`/`profileHnl`; that label names `H^def`, the
  *defect* term `int_0^t [K^flat_eps - K] rho`, not `H^in`/`H^nl`. The correct labels are
  `eq:P11-Hin-flat` and `eq:P11-Hnl-flat`, and they match the two definitions here verbatim; those
  are the labels this page carries. (2) The blueprint files Layers S and M under `lem:P00-Smap`,
  whose own conclusion is an `X_*` norm bound rather than the Leibniz identity those layers prove —
  recorded as a divergence on
  `Docs/formalization_map/modules/landaudamping_limit_profile_moments.md`. `check_labels.py` would
  have passed both citations, because both labels exist; only opening them catches the mismatch,
  which is `AGENTS.md`'s "resolve a citation, don't read it" including "an approved blueprint's own
  label table".
- `profileHnl` sums over the **full** lattice where `eq:P11-Hnl-flat` sums over the punctured one.
  The two are the same number, unconditionally: the `l = 0` summand carries `E_eps(tau,0) = 0`
  (`FieldTrace.fieldCoeff_zero`, whose `k_j` prefactor vanishes with no hypothesis). The full lattice
  is kept because it is `shearDot`'s and `Nonlinear.NLeps_coeff`'s landed convention, and because
  keeping it means no `l != 0` side condition propagates into `Profile/Mild.lean`. Likewise
  `Pi_eps(k)` sits inside the `s`-integral here and outside it in the tex; it is `s`-independent.
- `volterra_flat_of_solution` carries `_hf0hat` and `_ht` with leading underscores: given `hprofile`,
  `Density.bgTrace_eq_neg_Kflat_mul` is unconditional in both, and they are kept for continuity with
  `volterra_hprofile_of_solution` (which every consumer calls first). Same precedent as
  `finite_support_Pieps`'s `_he`.

## Deferred tasks

- `Density.volterra_flat` itself is **not** instantiated, only reproved on `0 <= t`; see the
  divergence row. Making `volterra_flat` literally unconditional would require its `hprofile` field
  to be restricted to `0 <= t`, which is an edit to a landed P11 statement rather than a new proof.
  Recorded on `MATH-P10-regprofile`'s restatement as the remaining sliver of that entry's named cost.
