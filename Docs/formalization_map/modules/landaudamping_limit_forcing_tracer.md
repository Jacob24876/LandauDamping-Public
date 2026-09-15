---
module_path: LandauDamping/Limit/Forcing/TraceR.lean
import_path: LandauDamping.Limit.Forcing.TraceR
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p09-energy-bootstrap-improvement
alignment:
  - label: eq:P09-Rfun
    declaration: traceRof
    status: partial
    divergence: "The label's density scalar `R(t) = ||A rho_eps(t)||_{l^2_k}`, on the coefficient
      carrier, at the label's OWN Sobolev order `sigma` and on the punctured lattice `Z^d_*` that
      `Rho_eps` uses. One narrowing remains, and it is gated and recorded: the density trace is
      taken bare (`Limit.bareTrace`, no `J_eps` regularizer) where the source's `rho_eps` is the
      trace of `J_eps f_eps` (GATE P21-B branch (B-i), `DEC-P21-trace-regularizer`). The density
      field is a free parameter rather than a moment family's zeroth member, which is a
      generalization, not a narrowing (GATE P22-B branch (B-i), `DEC-P22-regularized-density`).
      The label's `[0, infinity]` codomain is read in `ℝ`, where a non-summable mode family gives
      the junk value `0` rather than `+infinity`."
  - label: eq:P09-Rfun
    declaration: traceR
    status: partial
    divergence: "`Limit.traceRof` at `b := fun tau => A tau 0`, i.e. the label's `R(t)` read off a
      velocity-moment family's zeroth member -- the `GlobalData09.R` slot. It carries
      `Limit.traceRof`'s one remaining narrowing (the bare trace,
      `DEC-P21-trace-regularizer`) and no other. P21 landed this declaration at Sobolev order
      `sigma + 1` and on the full lattice; GATE P22-A repaired both, and the price is paid once and
      downstream -- `Limit.sum_comm_pairing_symbolB_le`'s time decay drops from `⟨t⟩^{2−(σ+1−q)}` to
      `⟨t⟩^{2−(σ−q)}`, one power less, in exchange for the density factor being the source's own
      `𝖠`-weighted norm rather than the `𝖡`-weighted one (`DEC-P22-density-order`,
      `DEC-P21-zero-mode`, `LBL-P07-F4`)."
  - label: eq:P08-T
    declaration: traceR_le_enerFun
    source: p08-energy-nonlinear-commutator
    status: partial
    divergence: "The label's density-energy trace bound (T) at `Limit.traceR`, for every `t >= 0`,
      with the constant `Csup d ⌊P.m⌋₊ (lam P 0) P.s (P.sigma+1)` bound OUTSIDE the `t` quantifier
      and free of `eps` -- which is what the label's `C_T < infinity, independent of eps and t`
      asks for. Narrower than the label in exactly `Limit.traceR`'s one disclosed way, and in no
      other way -- the density trace is taken bare (`Limit.bareTrace`, no `J_eps` regularizer)
      where the source's `A rho_eps` is the regularized trace
      (`DEC-P21-trace-regularizer`). The left-hand side is now SMALLER than P21's at the identical
      right-hand side, the Sobolev order having dropped to `sigma` and the mode sum to the
      punctured lattice; both steps are free
      (`CylinderFourier.sobolevGevreyWeight_mono_sigma`, `Limit.punctStreamNormA_le_streamNormA`).
      The energy side is `EnergyBootstrap.enerFun`, the coefficient-carrier surrogate of
      `sum_{|alpha| <= m} ||B v^alpha f_eps(t)||_{L^2}`."
  - label: eq:P08-T
    declaration: traceR_of_globalData13_clauses
    source: p08-energy-nonlinear-commutator
    status: partial
    divergence: "The label's bound (T) at an UNCONDITIONALLY CONSTRUCTED solution of
      `eq:reg-profile` rather than at a hypothesized one -- the first `GlobalData09` field in this
      development to be placed at a constructed solution. Narrower than the label in three recorded
      ways. (i) The constructed solution's Gevrey clauses hold only under `Limit.GevData`, whose
      datum half is mode-uniform where `Limit.InitialClass.hbddin` supplies it mode by mode
      (inherited verbatim from `Gevrey/ClosureGlobalHi.lean`). (ii) It inherits the five
      order-`0`-inherited hypotheses of `Limit.barrier_regProfileHi` -- `(d : R) < q0`
      (`MATH-P20-barrier-q0-threshold`), the conjugate symmetry of `W-hat`, of the equilibrium and
      of the datum (`MATH-P08-Wreal`), and the datum's `L^2` size. (iii) It carries
      `Limit.traceR`'s own remaining departure unchanged: the trace is bare, with no `J_eps`
      (`DEC-P21-trace-regularizer`)."
tags:
  - landau-damping
  - p21
  - p09
  - p08
  - trace
  - density
  - global-data
  - constructed-solution
  - forcing
---

# `LandauDamping/Limit/Forcing/TraceR.lean`

P21 Part A, items A6–A9: the P09 density scalar `R`, its nonnegativity, the trace bound `hTr` at a
time-dependent moment family, and **the whole chain instantiated at the solution the P20 graded
barrier packet constructs**.

## Main definitions

- `traceRof` — `eq:P09-Rfun`'s `R(t) = ||A rho(t)||_{l^2_(k/=0)}` at an INDEPENDENT density field,
  at the BARE density trace, at Sobolev order `sigma`, on the PUNCTURED lattice.
- `traceR` — `traceRof` at `b := fun tau => A tau 0`. The `GlobalData09.R` slot.

## Main theorems

- `traceRof_nonneg`, `traceR_nonneg` — `R(t) >= 0`, unconditional (a `Real.sqrt`). The
  `GlobalData09.Rnn` slot.
- `traceR_le_enerFun` — `eq:P08-T` for a time-dependent family: `R(t) <= C_T · E(t)` on
  `Set.Ici 0`, with `C_T = Csup d ⌊P.m⌋₊ (lam P 0) P.s (P.sigma+1)` bound outside the quantifier and
  free of `eps`. The `GlobalData09.hTr` slot. Its `hvel`/`hreg`/`hL2`/`hfin` are stated in exactly
  the shape `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional`
  delivers them.
- `traceR_of_globalData13_clauses` — **the first end-to-end statement in this development putting a
  `GlobalData09` field at an unconditionally-constructed solution**: for every admissible
  potential, equilibrium and datum there is a moment family taking the datum at `t = 0` at every
  multi-index and satisfying the trace bound at every `t >= 0`.

## Mathematical role

`GlobalData09` needs `R` pinned to something, `Rnn`, and `hTr`. This module pins `R` to the bare
punctured-lattice trace at Sobolev order `sigma` (GATE P21-B branch (B-i) for the bare trace, GATE
P22-A for the order, `DEC-P21-zero-mode` for the index set), proves `Rnn` and `hTr` from
`Limit/Forcing/Trace.lean`, and then discharges `hTr`'s four hypothesis slots at a constructed
solution.

The instantiation is a composition checked by the type checker, not a claim in prose. The witness
is `momentOf (glue c)` for the family `c` produced by
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional`
(`Limit/Existence/Barrier/UnconditionalHi.lean`), which is that packet's strongest headline and
carries NO barrier hypothesis. Its last three conjuncts at `Pp := P` are `hreg`, `hL2` and `hfin`
character for character, so each is a plain `exact`; `hvel` is free from
`Limit.isVelocityMomentFamily_momentOf`, which is unconditional. The datum clause
`A 0 beta = f_in beta` comes from the family's own `momentOf (c n) 0 beta = f_in beta` together
with `glueIndex 0 = 0`.

## Downstream users

P21 Part B (`forcingPre`, `eq:P09-pointwise`) and P22 (`hI1`/`hI2` against `Rho_eps`) are the
planned consumers. Nothing consumes this module yet.

## Compatibility notes

- **The trace is bare, and P13's Volterra half is not.** P13 is stated at
  `FieldTrace.densityTrace eps` = `bareTrace . Jeps`. Reconciling is
  `Limit.densityTrace_eq_bareTrace` (an outright `rfl`) plus a `Pi_eps`/`theta_eps` factor that
  P13's `hHinf`/`hTnlf_eq`/`hTHLf_eq` already carry explicitly. That reconciliation is P22's, and
  is the cost of GATE P21-B branch (B-i).
- **The lattice is now punctured, matching `Rho_eps`.** P21 built `traceR` full-lattice and owed
  the restatement; it is carried out here and it cost nothing, exactly as `DEC-P21-zero-mode`
  predicted: `Limit.punctStreamNormA_le_streamNormA` is unconditional (deleting one mode cannot
  restore summability, so the junk branch matches too), and every lattice sum of `Limit/Forcing/`
  has a vanishing `l = 0` term.
- **The Sobolev order is now `sigma`, `eq:P09-Rfun`'s own.** P21's `sigma + 1` made
  `GlobalData09.hI1`/`hI2` unprovable at any constant; see `DEC-P22-density-order` for the
  one-mode counterexample and for what the repair costs downstream.
- **`traceRof` takes a density FIELD; `traceR` takes the whole time-dependent family `A`.** The
  latter is what lets `hTr` be stated with one `t` quantifier and one constant, and it is why
  `Limit.traceR_le_enerFun`'s hypothesis shape matches the constructed solution's clause shape
  exactly; the former is what lets P22 instantiate at the regularized field.

## Deferred tasks

- `GlobalData09.forcingPre` and `G` are NOT here: they are P21 Part B, branch (beta) of
  GATE P21-A (`DEC-P21-forcing-carrier`).
- The **regularized** instantiation `b := fun tau => Jeps eps (A tau 0)` is not written; that is
  P22 items B4/B5 (`DEC-P22-regularized-density`, `MATH-P08-trace` clause (b)).
