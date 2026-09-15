---
module_path: LandauDamping/Limit/GlobalData/VoltFields.lean
import_path: LandauDamping.Limit.GlobalData.VoltFields
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
alignment:
  - label: eq:P11-Hnl-flat
    declaration: profileHnl_eq_Hnl
    status: proved
    chapter: P23 Layer I
tags:
  - landau-damping
  - p23
  - global-data
  - density
  - volterra
  - reg-profile
---

# `LandauDamping/Limit/GlobalData/VoltFields.lean`

P23 **Layer I**, item I1: `Limit.profileHnl` — the nonlinear source the regularized profile
equation produces — **is** `Density.Hnl`, the nonlinear source the P13 density tree splits into
`T_HL + T_nl`.

## Main theorems

- `nlSummand_eq_regQuad_term` — the four-factor match at one lattice mode: `Density.nlSummand` is
  `Limit.regQuad_apply`'s summand at the density trace of the same coefficient family.
- `tsum_nlSummand_eq_tsum_regQuad_term` — the punctured lattice sum equals the full one, because
  the `l = 0` summand carries `fieldCoeff ... 0 = 0`. No summability hypothesis.
- `Pieps_mul_thetaepsHeat_mul_regQuad_eq` — the two `xi`-integrands agree once the mode cutoff
  `Pi_eps(k)` is moved inside the `xi`-integral.
- `profileHnl_eq_Hnl` — **item I1**, `eq:P11-Hnl-flat`.

## Mathematical role

`Density.Hnl` (`Gevrey/Density/BootstrapImprovement/Regions.lean`) and `Limit.regQuad`
(`Limit/Profile/Defs.lean`) were written by different packets against different conventions, and
`GlobalData13.hvolt` is the first statement that needs them to be the same object. This module is
that identification and nothing else.

**The four factors are matched one `have` at a time.** Each reconciliation is individually a
`rfl`-or-`ring` step, so a sign error in one factor would be absorbed by `ring` on the aggregate
and produce a true-but-different identity that `Density.Hnl_eq_THL_add_Tnl` would then happily
consume. `Limit/Profile/Volterra.lean`'s module docstring states the rule for the first occurrence
of this seam; this is the second.

| `Limit.regQuad_apply`'s spelling | `Density.nlSummand`'s spelling |
|---|---|
| `sum over j of (... * ...)` | `Density.cdot x y = sum over j of x j * y j`, deliberately NOT `inner` |
| `FieldTrace.fieldCoeff eps W (b tau) tau l j` | `CylinderFourier.fieldSymbol W (rho tau) l j` |
| `Nonlinear.dtSymbol tau k xi j` | `(Complex.I • Density.cvec (xi - tau • k)) j` |
| `sigma_eps(k-l, xi-tau*l) * b tau (k-l) (xi-tau*l)` | the same, on the nose |

`Density.cdot` is not `inner` precisely so that nothing conjugates at this seam. The only algebra
`ring` ever performs is the commutation of the two factors inside the `j`-sum, and it performs it
one summand at a time.

**The punctured and the full lattice sum agree unconditionally.** `Density.Hnl` sums over
`l != 0`; `Limit.regQuad` sums over the whole lattice. `FieldTrace.fieldCoeff_zero`'s `k_j`
prefactor vanishes at `l = 0` with no hypothesis, so the identification is
`tsum_subtype_eq_of_support_subset` — no summability, no `0 < eps`, no finite support. That is
also why `Limit.shearDot_reg_eq_finsetSum`, which the blueprint lists as a dependency, is not
used: the lattice sum sits **inside** the `xi`-integral on both sides, so the integral never has
to cross it.

## Downstream users

`LandauDamping/Limit/GlobalData/VoltSplit.lean` (every statement there is about
`Density.nlSummand` at the density trace, reached through `nlSummand_eq_regQuad_term`) and
`LandauDamping/Limit/GlobalData/VoltEqn.lean` (item I2, step 3).

## Compatibility notes

**Two departures from the blueprint's printed I1 signature**, both recorded in
`DEC-P23-i1-forward-time`:

- `ht : 0 <= t` is **added**. The statement is false without it: at `t < 0` the left side is
  `+int over Ioc t 0` while the right side is the integral over the empty set. It is the source's
  own restriction — `prop:P11-volterra-flat` defines `H^{nl}` for `t` in `[0,T]`
  (`IntakeTex/P11_density_source_easy_terms_pedantic.tex:2168`) — so the alignment row stays
  `proved`.
- `heps : 0 < eps` and the integrability slot `hint` are **dropped**, not carried under a leading
  underscore. Neither is used, and P23 item H4's precedent governs (its `hmeas` binder was dropped
  for the same reason). Carrying `hint` would additionally have obliged every consumer to
  manufacture a licence that nothing consumes — which is exactly what item I2 discovered when it
  first tried to.

## Deferred tasks

None.
