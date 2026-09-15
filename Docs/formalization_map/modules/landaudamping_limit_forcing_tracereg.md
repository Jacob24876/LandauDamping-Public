---
module_path: LandauDamping/Limit/Forcing/TraceReg.lean
import_path: LandauDamping.Limit.Forcing.TraceReg
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-T
    declaration: streamNormA_densityTrace_le_enerFun
    status: partial
    divergence: "The label's density-energy trace bound (T) at the label's OWN density, the
      `J_eps`-regularized trace `FieldTrace.densityTrace eps` -- `MATH-P08-trace` clause (b), the
      uniform-in-eps `theta-hat_eps` transfer, is DISCHARGED here rather than bypassed, so the
      bare-trace narrowing of `Limit/Forcing/Trace.lean` is gone. Two narrowings remain. (i) The
      bound is stated for `0 < eps <= 1` where the label asks for every `eps`; the restriction is
      what `FieldTrace.integral_thetaepsHeat_mul_gevrey_le` (`lem:P11-heat`) needs and it is free
      at every consumer, `GlobalData13.heps_le` giving `eps <= Density.eps1 = min 1 (.)`. (ii) The
      label additionally asks for a constant independent of `t`; this declaration's constant is
      eps-free but still carries `lam P t`, and the `t`-uniformity is
      `streamNormA_densityTrace_le_enerFun_uniform`. The energy side is
      `EnergyBootstrap.enerFun`, the coefficient-carrier surrogate of the label's
      `sum_{|alpha| <= m} ||B v^alpha f_eps(t)||_{L^2}`."
  - label: eq:P08-T
    declaration: streamNormA_densityTrace_le_enerFun_uniform
    status: partial
    divergence: "The label's bound (T) at the `J_eps`-regularized trace with a constant
      `Limit.CTreg` that is eps-FREE and `t`-uniform, bound outside the `t` quantifier -- exactly
      what the label's `C_T < infinity, independent of eps and t` asks for -- and with
      `MATH-P08-trace` clause (b) DISCHARGED, not bypassed. Narrower than the label in exactly one
      recorded way: the bound is stated for `0 < eps <= 1` rather than for every `eps`, which is
      the regime `FieldTrace.integral_thetaepsHeat_mul_gevrey_le` (`lem:P11-heat`) is proved in and
      is free at every consumer (`GlobalData13.heps_le`, `Density.eps1 = min 1 (.)`). The energy
      side is `EnergyBootstrap.enerFun`, the coefficient-carrier surrogate of the label's
      `sum_{|alpha| <= m} ||B v^alpha f_eps(t)||_{L^2}`."
  - label: eq:P09-Rfun
    declaration: traceRreg
    source: p09-energy-bootstrap-improvement
    status: partial
    divergence: "The label's density scalar `R(t) = ||A rho_eps(t)||_{l^2_k}` with NONE of
      `Limit.traceR`'s three departures: the trace is the `J_eps`-regularized one the label's
      `rho_eps` actually is, the Sobolev order is the label's own `sigma`, and the mode sum is over
      the punctured lattice `Z^d_*` that `Rho_eps` uses. It is `Limit.traceRof` at the field
      `fun tau => Jeps eps (A tau 0)`, not a second definition. The one remaining narrowing is the
      one every scalar of this layer carries: the label's `[0, infinity]` codomain is read in `R`,
      where a non-summable mode family gives the junk value `0` rather than `+infinity`."
  - label: eq:P08-T
    declaration: traceRreg_le_enerFun
    status: partial
    divergence: "The label's bound (T) at `Limit.traceRreg`, for every `t >= 0`, with the eps-free
      `t`-uniform constant `Limit.CTreg` bound outside the `t` quantifier -- the `GlobalData09.hTr`
      slot at the regularized density. Narrower than the label in exactly one recorded way: the
      bound is stated for `0 < eps <= 1` rather than for every `eps`, which is free at every
      consumer (`GlobalData13.heps_le`, `Density.eps1 = min 1 (.)`). The energy side is
      `EnergyBootstrap.enerFun`, the coefficient-carrier surrogate of the label's
      `sum_{|alpha| <= m} ||B v^alpha f_eps(t)||_{L^2}`."
tags:
  - landau-damping
  - p22
  - p08
  - p09
  - p11
  - trace
  - regularizer
  - density
  - gevrey
  - forcing
---

# `LandauDamping/Limit/Forcing/TraceReg.lean`

P22 Layer B items B4–B5: **`eq:P08-T` at the `J_eps`-regularized density trace**, uniformly in
`0 < eps <= 1`, and the density scalar `R` there. This is the module that **discharges**
`MATH-P08-trace`'s obstruction (b) — the uniform-in-`eps` Gevrey-weighted approximate-identity
estimate for `theta-hat_eps` that P04, P09 and P21 each declined — rather than bypassing it as
`Limit/Forcing/Trace.lean` does.

## Main definitions

- `CTreg` — the `eps`-free, `t`-uniform constant `2^{sigma/2} · Gamma_*(d,sigma,lam(0),s) ·
  Csup(d,q,lam(0),s,sigma+1)` of `eq:P08-T` at the regularized trace.
- `traceRreg` — `eq:P09-Rfun`'s `R(t)` at the REGULARIZED trace: `Limit.traceRof` at the density
  field `fun tau => Jeps eps (A tau 0)`.

## Main theorems

- `CTreg_pos`, `CTreg_nonneg` — the constant is positive.
- `memLp_two_norm_of_weighted_sq_integrable` — each fibre of a Gevrey-`L^2` coefficient field is
  `L^2` unweighted; the weight is `>= 1` and measurable, so both the measurability and the bound
  come from the energy hypothesis `hL2` alone.
- `memLp_two_thetaepsHeat` — `Theta_eps` is `L^2`, in its real-valued spelling.
- `integrable_thetaepsHeat_mul_norm` — `lem:P11-Jsup`'s integrability hypothesis `hint`,
  discharged by Hoelder from the two preceding, so that it is NOT a hypothesis of anything below.
- `ofReal_weight_densityTrace_le` — **the `theta_eps` transfer, mode by mode**:
  `Psi(k,tk)|rho_eps(t,k)| <= 2^{sigma/2} Gamma_* · sup_eta Psi(k,eta)|a_0(k,eta)|` in `[0,oo]`.
- `ennStreamNormA_densityTrace_le_tsum_fiber_sup` — the same in `l^2(k)`, against the fibre-suprema
  norm `FieldTrace.tsum_fiber_sup_le` bounds.
- `streamNormA_densityTrace_le_enerFun` — `eq:P08-T` at the regularized trace, with the
  `t`-dependent constant.
- `streamNormA_densityTrace_le_enerFun_uniform` — **item B4**: the same with `Limit.CTreg`, which
  is `eps`-free and `t`-uniform.
- `traceRreg_eq`, `traceRreg_nonneg` — the punctured-`streamNormA` spelling of `traceRreg` (an
  outright `rfl`) and its nonnegativity.
- `traceRreg_le_enerFun` — **item B5**: `GlobalData09.hTr` at the regularized density scalar.

## Mathematical role

`MATH-P08-trace` prices (T) as open because "the trace is of `J_eps f_eps` and not of
`S_eps f_eps`", needing a uniform-in-`eps` Gevrey-weighted approximate-identity estimate for
`theta-hat_eps`. **That estimate has been landed in this repository since P11** — it is
`FieldTrace.integral_thetaepsHeat_mul_gevrey_le` (`lem:P11-heat`) plus the Peetre weight split
`lem:P11-symbol-split`, composed as `LandauDamping.Density.sup_conv_le_of_symbol_le`
(`lem:P11-Jsup`) at an ARBITRARY bounded symbol. What was missing was the composition: nobody had
applied it at the symbol `m := Pieps` and summed the result in `l^2(k)` against
`FieldTrace.tsum_fiber_sup_le`. That composition is this module, and it is why B4 cost far less
than `DEC-P22-regularized-density`'s 400–800-line estimate.

Where the uniformity in `eps` comes from, precisely: `lem:P11-heat`'s substitution `w = eps·y`
cancels every `eps` in the kernel's prefactor `(4 pi eps^2)^{-n/2}` and in its Gaussian
`e^{-|w|^2/(4 eps^2)}`, `<eps y> <= <y>` consumes the hypothesis `eps <= 1`, and the surviving
majorant `Gamma_*(r,mu,p)` is finite — with no `eps` in it — because a Gaussian beats a stretched
exponential (`FieldTrace.gaussAbsorptionBound`, built from
`GevreyScalarInequalities.supGevrey` and `polyExpSupConst`; this is the fact
`PROM-P20-gaussian-gevrey` names). `FieldTrace.integral_thetaepsHeat = 1` is NOT what is used:
absorbing the Gevrey weight across the smearing costs `Gamma_*`, not `1`, and `C5` of the P11
source is explicit that a formalizer who writes `1` cannot close the step.

## Downstream users

Nothing consumes this module yet. The planned consumer is the regularized instantiation of
`Limit.forcingG` / `Limit.forcingPre_of_solution` at `b := fun tau => Jeps eps (A tau 0)` — the
second half of GATE P22-B branch (B-i) — and then `GlobalData09`'s `hI1`/`hI2` against `Rho_eps`,
which is what `DEC-P22-density-order`'s trigger names.

## Compatibility notes

- **`Limit.traceRreg` is an INSTANCE, not a second definition.** It is `Limit.traceRof` at the
  regularized field, so every lemma of `Limit/Forcing/` stated over an independent density field
  applies to it verbatim. That is exactly what GATE P22-B branch (B-i)'s generalization (item B1)
  bought, and `Limit.traceRreg_eq` is an outright `rfl` because
  `Limit.densityTrace_eq_bareTrace` is.
- **`hint` and `hbdd` are NOT hypotheses here, although `lem:P11-Jsup` has both.** The landed P11
  consumer `LandauDamping.Density.Nb_Hin_le` carries them explicitly and discloses them as
  "hypotheses beyond the source's own". They are discharged here instead:
  `integrable_thetaepsHeat_mul_norm` derives `hint` from the energy hypothesis `hL2` by Hoelder
  (`L^2 · L^2 subset L^1`), and `hbdd` is obtained inside `ofReal_weight_densityTrace_le` by
  splitting on whether the `[0,oo]`-valued fibre supremum is `+infinity` — at `+infinity` the
  majorant is `+infinity` and the step is free, and below it the supremum's `toReal` IS the
  `BddAbove` witness. So B4's hypothesis list is character-for-character
  `LandauDamping.streamNormA_bareTrace_le_enerFun_uniform`'s, plus `0 < eps <= 1` and minus the
  density order parameter, which matters: `Limit.traceRreg_le_enerFun` is a drop-in replacement for
  `Limit.traceR_le_enerFun` at every hypothesis slot the constructed solution delivers.
- **`eps <= 1` is the one new hypothesis relative to P21's `hTr`,** which was `eps`-free. It is
  implied by `GlobalData13.heps_le` because `Density.eps1 = min 1 (.)` (`eq:P11-eps1`), so no
  consumer holding a `GlobalData13` pays anything for it. It is recorded as the sole `divergence:`
  of both `eq:P08-T` rows above.
- **`GammaStar_mono_mu` was moved out of this file** (`HYG-P22-gammastar-mono-mu`, done
  2026-09-11). It is a general monotonicity fact about `FieldTrace.GammaStar` and now sits beside
  `FieldTrace.Csup_mono_mu` in `Base/GevreySymbol/GaussAbsorption.lean`
  (`landaudamping_base_gevreysymbol_gaussabsorption.md`); this module cites it there. It had lived
  here only because the P22 packet's brief scoped the change to one new file.

## Deferred tasks

- The regularized instantiation of `Limit.forcingG` and `Limit.forcingPre_of_solution` is NOT here;
  it is the remaining half of `DEC-P22-regularized-density`.
- `Limit.GammaStar_mono_mu` owed a move to `Base/GevreySymbol/GaussAbsorption.lean`
  (`HYG-P22-gammastar-mono-mu`). **DONE 2026-09-11**: it is now
  `FieldTrace.GammaStar_mono_mu`, declared immediately before `gevreyGaussProfile_le_GammaStar`
  whose `bddAbove_range_gevreyGaussProfile` it reuses, and this module cites it there. R11 Part A
  is the second consumer the entry predicted -- `Density.CinAt_le_Cin` and
  `Limit.CinPtAt_le_CinPt` return the reduced-radius datum constant to the `lambda_1` one -- and
  it would indeed have had to re-prove the fact or import the whole `Limit/Forcing/` chain.
