---
module_path: LandauDamping/Limit/GlobalData/SourceDefect.lean
import_path: LandauDamping.Limit.GlobalData.SourceDefect
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p13-density-bootstrap-improvement
tags:
  - landau-damping
  - p23
  - global-data
  - density
  - measurability
  - integrability
---

# `LandauDamping/Limit/GlobalData/SourceDefect.lean`

P23 **Layer I**, items I5 and I6: the kernel defect `H^{def}` is measurable in time, the whole
source `H` with it, and both `rho` and `H` are integrable on every finite window —
`GlobalData13.hHdefmeas` (P13 H20), `hHmeas` (H16), `hrhoint` (H21) and `hHint` (H22).

## Main theorems

- `measurable_bgConv_prod` — the background convolution `(t, tau) |-> int Theta_eps(tk - xi) *
  regBg(tau,k,xi) dxi` is jointly measurable.
- `measurable_Kflat_mul_densityTrace_prod`, `continuous_Kern_mul_densityTrace_prod` — the two
  halves of the defect, jointly in `(t, tau)`.
- `measurable_Hdef_of_solution` — **item I5**, `GlobalData13.hHdefmeas`.
- `measurable_H_of_solution` — **item I5**, `GlobalData13.hHmeas` at the four-way pinning
  `H = H^{in} + T_HL + T_nl + H^{def}`.
- `integrableOn_volterraTerm` — the Volterra term is integrable on every finite window: measurable
  by the moving-window lemma, bounded by the sup of a continuous function on the compact square.
- `integrableOn_rho_H_of_solution` — **item I6**, `GlobalData13.hrhoint` and `hHint`.

## Mathematical role

**`Density.Kflat` is never differentiated, integrated or estimated here.** `K^flat_eps` is a
Gaussian convolution against a moving centre and nothing in the tree says it is continuous in its
time slot. It is not needed: `Density.bgTrace_eq_neg_Kflat_mul` (unconditional) identifies
`Kflat(t-tau,k) * rho(tau,k)` with `-Density.bgTrace`, and item I2's
`Limit.pieps_integral_regBg_eq_bgTrace` rewrites that as
`-Pi_eps(k) * int Theta_eps(tk - xi) * regBg(tau,k,xi) dxi`, whose integrand is jointly continuous
in `(tau, xi)` (`Limit.continuous_regBg_of_envBound`) and jointly continuous in `(t, xi)` through
the heat kernel. So the product is measurable on `(R x R) x R^d` and item I4's two Fubini
measurability steps apply verbatim. This is the observation that made item I2's kernel-defect step
free, used one derivative-order lower.

**Why `hHint` goes through the Volterra equation and not through the four pieces.**
`H = H^{in} + T_HL + T_nl + H^{def}` is only *measurable* in `t` (items I3-I5, and I4 is
measurability for a reason: the region indicator jumps), so window integrability cannot be read off
continuity of the four summands. It can be read off the equation: `eq:P11-D-exact-flat` gives
`H(t,k) = rho(t,k) - int over Ioc 0 t of Kern(t-tau,k) rho(tau,k) dtau` almost everywhere on the
window, and both right-hand terms are integrable for soft reasons — `rho` is continuous (item H2)
and the Volterra term is measurable with a bound obtained from continuity of `Kern * rho` on the
compact square `[0,T]^2` (`IsCompact.exists_bound_of_continuousOn`). The `hvolt` binder of item I6
is item I2's conclusion, so at the assembly (item I8) it is discharged, not assumed.

## Downstream users

Item **I8** (`Limit.globalData13_of_solution`): `measurable_Hdef_of_solution` is the `hHdefmeas`
field, `measurable_H_of_solution` the `hHmeas` field, and the two conjuncts of
`integrableOn_rho_H_of_solution` are `hrhoint` and `hHint`.

## Compatibility notes

Measurability holds at every real `t`; the two integrability statements are on `Set.Ioc 0 T` for
every `0 < T` at every `k != 0`, the shape the two `GlobalData13` fields ask for, and neither
restriction is used in the proof (`k != 0` is spent only on feeding `hvolt`).

The statements are at an abstract coefficient family `b` playing the role of `fun t => S.a t 0`,
with the equilibrium entering only through spatial homogeneity, continuity of its order-`0` fibre
and the naming equation `f0hat v = f0 0 0 v`.

## Deferred tasks

`DEC-P23-i5i6-route` records the two places these items depart from the blueprint's printed
sketches — item I5 needs no time regularity of `Density.Kflat` (and none exists in the tree), and
item I6's `hHint` cannot come from continuity because item I4 is measurability — together with the
four extra binders those routes cost. Neither conclusion is weakened: all four are the
`GlobalData13` fields verbatim.
