---
module_path: LandauDamping/Limit/GlobalData/Trace.lean
import_path: LandauDamping.Limit.GlobalData.Trace
namespace: LandauDamping
dependency_layer: Asymptotics
status: partial
source: p09-energy-bootstrap-improvement
alignment:
  - label: eq:P09-Ibounds
    declaration: hI_of_traceRreg
    status: partial
    divergence: "The FIRST inequality of each of the display's two pairs -- `I_1 <= C_{b,1}
      Rho_eps(T)` and `I_2 <= C_{b,2} Rho_eps(T)` -- proved at the constructed density scalar
      `Limit.traceRreg`, i.e. at `eq:P09-Rfun`'s own Sobolev order `sigma`, on the punctured
      lattice and at the regularized trace (P22 Layer B). Narrower than the display in three
      recorded ways. (a) The SECOND inequality of each pair (`<= 4 C_{b,j} K_rho eps_0`) is the
      bootstrap hypothesis `eq:P09-boot` and is not proved here; its Lean form is
      `EnergyBootstrap.I_bound_of_boot` on
      `landaudamping_gevrey_energybootstrap_improvement.md`. (b) Two side conditions the source
      carries implicitly are explicit hypotheses: `hmeas`, the modewise measurability of the
      regularized trace in the time, which has no counterpart in the display at all, and
      `hfinRho`, the finiteness of the window mass of `LandauDamping.rhoIntegrand`, which the
      source has from `Rho_eps` being a standing bootstrap quantity and which is NOT removable --
      without it the Lean `Rho_eps` is the junk value `0` and the inequality would be false rather
      than vacuous. Both are `GlobalData13` fields (`hrhomeas`, `hfinRho`), so the bundle that
      consumes this supplies them. (c) The constants are this repository's `Limit.Cb1Of` /
      `Limit.Cb2Of`, the `L^2(0, infinity)` masses of the time weights, which is
      `lem:P09-timeweight`'s own value at `q = 1, 2`; the source's `C_{b,q}` is not exhibited in
      closed form at the display."
tags:
  - landau-damping
  - p22
  - global-data
  - density
  - cauchy-schwarz
  - time-weight
---

# `LandauDamping/Limit/GlobalData/Trace.lean`

P22 **Layer D item D2**: `GlobalData09.hI1` and `hI2`, the two Cauchy–Schwarz trace bounds.

## Main definitions

- `Cb1Of`, `Cb2Of` — `eq:P09-Ibounds`' two constants, the `L²(0,∞)` masses of the time weights
  `⟨τ⟩^{1−b}` and `⟨τ⟩^{2−b}`.

## Main theorems

- `integral_jbr_rpow_Ioi_zero_pos` — a time weight's tail integral is strictly positive.
- `Cb1Of_nonneg`, `Cb2Of_nonneg`, `Cb1Of_pos`, `Cb2Of_pos` — the constants' positivity.
- `ofReal_jbr_rpow_mul_traceRreg_sq_le_rhoIntegrand` — the pointwise link
  `⟨τ⟩^{2b}𝖱(τ)² ≤ rhoIntegrand(τ)`, unconditionally.
- `measurable_rhoIntegrand_of_solution` — the density integrand is measurable in time.
- `integral_jbr_rpow_mul_traceRreg_le` — the Hölder bound at a free time exponent.
- `hI_of_traceRreg` — items `GlobalData09.hI1` and `hI2`.

## Mathematical role

`eq:P09-Ibounds` is pure Cauchy–Schwarz in time — **once the two sides are measured at the same
symbol**:

```
∫₀^T⟨τ⟩^{j}𝖱 = ∫₀^T (⟨τ⟩^{j−b})·(⟨τ⟩^{b}𝖱) ≤ (∫₀^∞⟨τ⟩^{2j−2b})^{1/2}·Rho_ε(T) ,
```

convergent exactly when `2b − 2j > 1`, i.e. `b > 3/2` at `j = 1` and `b > 5/2` at `j = 2`, both from
`LDParameters.hb : 6 < b` with room to spare.

**This is the item GATE P22-A exists for.** At P21's landed `Limit.traceR` — Sobolev order `σ + 1`,
full lattice, bare trace — the statement is **false at every constant**, and the counterexample is
one mode: `LandauDamping.Rho_eps` is built on `LandauDamping.streamSymbolA`, which is
`sobolevGevreyWeight P.sigma (lam P t) P.s`, so putting all the density mass at one mode `|k| = K`
on `τ ∈ [0,1]` makes the ratio `𝖱/Rho_ε` grow like `K`. The excess is a **frequency** power: the
time weight cannot pay it (`⟨k,τk⟩ ≤ ⟨k⟩⟨τ⟩` leaves a `⟨k⟩`) and the Gevrey exponential cannot
either (both sides carry the same radius `lam P t`). `DEC-P22-density-order` records the decision
and its price — one power of `⟨t⟩` in `eq:P08-main`'s landed decay — and P22 Layer B cashed it in.
At `Limit.traceRreg` the two sides are measured at one symbol and the estimate is a two-line Hölder.

## What the proof spends, and what it does not

- **No measurability of `𝖱` in time is assumed**, and none is available: nothing in the tree proves
  `Measurable (Limit.traceRreg P ε A)`, a `tsum` of `Real.sqrt`s having no free measurability. The
  proof does not need it. If `⟨τ⟩^{j}𝖱` fails to be integrable on the window the Bochner integral
  on the left is Mathlib's junk `0` and the bound is trivial; in the integrable branch the second
  Hölder factor `⟨τ⟩^{b}𝖱` inherits measurability from the *left-hand integrand* by multiplication
  with the continuous `⟨τ⟩^{b−j}`. This case split is what removes the hypothesis, and it is the
  only place in the file where a case split appears.
- **`hfinRho` is load-bearing, not bookkeeping.** Without it `Rho_eps` is `Real.sqrt` of the
  `toReal` of `⊤`, i.e. `0`, and the inequality would be *false* rather than vacuous — the same
  currency `Limit.ofReal_abs_re_coeffPairing_le` pays in `habs`.
- **The pointwise link needs no summability.** On a non-summable mode family the real `tsum` inside
  `Limit.traceRreg` is `0` while the `ℝ≥0∞` one inside `LandauDamping.rhoIntegrand` is `⊤`, so
  `⟨τ⟩^{2b}𝖱² ≤ rhoIntegrand` survives in the only direction it is used; in the summable branch it
  is an equality.

## Compatibility notes

- **The window is the half-open `Set.Ioc 0 T`**, which is `LandauDamping.Rho_eps`' own and hence
  `GlobalData09.hI1`/`hI2`'s; nothing here uses the endpoint.
- **`Cb1Of` and `Cb2Of` are functions of `P` alone**, bound outside the horizon `T`, as
  `GlobalData09`'s `Cb1`/`Cb2` binders require. Both are strictly positive, so a consumer that needs
  `0 < Cb` (rather than `global_bound`'s `0 ≤ Cb`) has it.
- **`measurable_rhoIntegrand_of_solution` derives the `GlobalData13.hrhomeas`-shaped fact from the
  modewise one.** `LandauDamping.streamSymbolA P · k` is continuous in the time —
  `LandauDamping.continuous_lam` and the continuity of `t ↦ t·k` — and the mode index is countable,
  so `Measurable.ennreal_tsum` assembles the sum; no continuity of the density itself is needed.
- **The Hölder step is `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg` at `p = q = 2`**, whose
  exponents are `Real.rpow`; the two `MemLp` slots come from
  `MeasureTheory.memLp_two_iff_integrable_sq_norm`, and `ENNReal.ofReal (2 : ℝ) = 2` crosses the
  exponent's type.

## Downstream users

None yet. The consumer is P22 Layer F's `GlobalData09` assembly, at
`R := Limit.traceRreg P ε A`, `rhohat := fun t k => FieldTrace.densityTrace ε (A t 0) t k`,
`Cb1 := Limit.Cb1Of P`, `Cb2 := Limit.Cb2Of P`.

**UPDATED at the P23 Layer J landing (2026-08-30).** This section's "none yet" is no longer
true: `Limit.globalData13_of_solution` (`Limit/GlobalData/Data13.lean`),
`Limit.exists_globalData_of_classes` (`.../Assembly.lean`) and
`Limit.global_bound_of_classes` (`.../Headline.lean`) are live consumers of this module,
directly or through one hop. `thm:P14-main` now holds at a constructed solution with no
`GlobalData` hypothesis; what it still carries is the four analytic licences of
`DEC-P23-headline-licences` and the fixed regularization parameter.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`GlobalData09.intI1` and `intI2` are NOT here.** The two integrability clauses that sit beside
  `hI1`/`hI2` in the structure are P22 item D3; this module deliberately proves the *inequalities*
  without them, by the junk-value case split described above, so that D3 owes nothing to D2.
- **`DEC-P22-density-order` binds here**, inherited: the statement is true at
  `Limit.traceRreg`'s order-`σ` punctured weight and false at P21's order-`σ+1` full-lattice one.
  The entry is not closed by this landing — its cost, one power of `⟨t⟩` in
  `Limit.sum_comm_pairing_symbolB_le`'s conclusion, is recorded on
  `landaudamping_limit_forcing_assembly.md`.
- **`HYG-axioms-audit-hard-cap`** — these declarations are not added to `Meta/AxiomsAudit.lean`,
  for the same reason P22 Layers A and C did not add theirs.
