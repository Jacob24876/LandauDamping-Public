---
module_path: LandauDamping/Limit/Profile/VolterraIntegrability/Continuity.lean
import_path: LandauDamping.Limit.Profile.VolterraIntegrability.Continuity
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
tags:
  - landau-damping
  - p22
  - volterra
  - continuity
  - dominated-convergence
---

# `LandauDamping/Limit/Profile/VolterraIntegrability/Continuity.lean`

P22 **Layer E item E3, part 2**: joint `(s, xi)` continuity of the two terms of `eq:reg-profile`,
which is where all the measurability the eight integrability clauses need comes from.

## Main definitions

- `thetaepsHeatMax` — the heat kernel's sup norm `(4.pi.eps^2)^{-d/2}`, i.e. its value at `w = 0`.

## Main theorems

- `continuous_thetaepsHeat_comp`, `continuous_sepsSymbol_comp` — the two Gaussian factors composed
  with a continuous map.
- `thetaepsHeatMax_pos`, `thetaepsHeat_le_max` — the sup-norm bound and its positivity.
- `integrable_mixedBracket_rpow_neg_order` — `eta |-> <k,eta>^{-q0}` is integrable above the
  threshold `d < q0`, at every mode. Distinct from the landed
  `Limit.integrable_mixedBracket_rpow_neg`, which is the same statement at the **doubled** order
  `-2q0` (the `L^2`-side exponent).
- `continuous_integral_thetaepsHeat_mul_of_envBound` — the dominated-convergence step, isolated:
  the `Theta_eps`-convolution against a continuously moving centre is continuous in time whenever
  the envelope budget is locally bounded.
- `continuous_densityTrace_of_envBound`, `continuous_fieldCoeff_of_envBound` — the density trace
  and the regularized field coefficient, continuous in time at every mode.
- `continuous_regBg_of_envBound`, `continuous_regQuad_of_envBound` — the two terms of
  `eq:reg-profile`, **jointly** continuous in `(s, xi)`.

## Mathematical role

Separate continuity in `s` and in `xi` would not give joint measurability, which is the hazard the
P22 blueprint flags on item E6; this module proves the joint statement directly and never uses the
separated one.

The only nonobvious leg is the field. `E_eps[A(s)](s, l)` carries the density trace
`rho_eps(s,l) = Pi_eps(l) int Theta_eps(s.l - zeta) A(s)(l, zeta) dzeta`, an integral in which `s`
moves **both** the Gaussian's centre and the integrand. Dominated convergence at each point closes
it, with majorant `Theta^max . S(s) . <l,zeta>^{-q0}` — integrable exactly at `q0 > d`. **That is
the only place in item E3 where the threshold `d < q0` is spent.**

## Downstream users

`LandauDamping/Limit/Profile/VolterraIntegrability/Clauses.lean` and
`LandauDamping/Limit/Profile/VolterraIntegrability.lean`.

## Compatibility notes

- The envelope budget is a **function of time** `S : R -> R` together with local boundedness
  (`hSloc`), not a single constant. This is not generality for its own sake: P22 Layer A's barrier
  grades its constant by the horizon `ceil |t|`, so no single constant serves all of `R`, while
  `MeasureTheory.continuousAt_of_dominated`'s `forall^f` bound needs only a neighbourhood's worth.
- `Limit.jbr_le_mixedBracket` (`Limit/FieldUniform.lean`) is the landed `<eta> <= <k,eta>` and is
  used rather than re-proved.
- `thetaepsHeatMax` and `thetaepsHeat_le_max` are stated here rather than beside
  `FieldTrace.thetaepsHeat` only to avoid a whole-tree rebuild of `Base/`; they are candidates for
  promotion into `Base/GevreySymbol/HeatKernel.lean` the next time that file is touched.

## Deferred tasks

- Promote `thetaepsHeatMax`/`thetaepsHeat_le_max` into `Base/GevreySymbol/HeatKernel.lean` when
  that file is next edited for another reason. Recorded on
  `HYG-P22-thetaepsHeat-sup-norm-placement`.
