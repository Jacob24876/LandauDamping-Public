---
module_path: LandauDamping/Limit/GlobalData/VoltEqn.lean
import_path: LandauDamping.Limit.GlobalData.VoltEqn
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p11-density-source-easy-terms
alignment:
  - label: eq:P11-D-exact-flat
    declaration: hvolt_of_solution
    status: partial
    chapter: P23 Layer I
    divergence: >-
      The identity is reproved on the forward half-line 0 <= t rather than
      `Density.volterra_flat` being instantiated, inheriting
      `Limit.volterra_flat_of_solution`'s own recorded narrowing, because that
      theorem's `hprofile` field is quantified over all real t while the Duhamel
      identity of P10's `eq:P10-D-duhamel` holds forward in time only.
tags:
  - landau-damping
  - p23
  - global-data
  - density
  - volterra
---

# `LandauDamping/Limit/GlobalData/VoltEqn.lean`

P23 **Layer I**, item I2: `eq:P11-D-exact-flat` at the constructed solution, i.e.
`GlobalData13.hvolt`, at GATE P23-A branch (A-i).

## Main theorems

- `pieps_integral_regBg_eq_bgTrace` — the Duhamel identity's background summand IS
  `Density.bgTrace`, pointwise in `tau`.
- `integrableOn_Kflat_mul_densityTrace`, `integrableOn_Kern_mul_densityTrace` — the two window
  integrabilities the kernel-defect step needs.
- `hvolt_of_solution` — **item I2**, `eq:P11-D-exact-flat`.

## Mathematical role

`DEC-P23-source-split` selected branch (A-i) of GATE P23-A: `GlobalData13.H` is pinned to
`H^{in} + T_HL + T_nl + H^{def}`, which makes `hHsplit` `rfl` and leaves `hvolt` as the only
relating hypothesis with content. This module is that hypothesis. The chain has four steps:

1. `Limit.volterra_flat_of_solution` — fed by `Limit.volterra_hprofile_of_solution_of_envBound`,
   whose eight analytic licences P22 item E3 discharges — gives
   `rho(t,k) = H^{in}_prof + H^{nl}_prof + int over Ioc 0 t of Kflat(t-tau,k) rho(tau,k)` at
   `0 <= t`;
2. `Limit.profileHin` is `GlobalData13.hHinf`'s right-hand side, once the mode cutoff crosses the
   `xi`-integral and the datum is renamed by `hinit`;
3. `Limit.profileHnl` is `Density.Hnl` (item I1) and `Density.Hnl_eq_THL_add_Tnl` splits it into
   `T_HL + T_nl`, at the four integrability slots `Limit.split_integrability_of_solution` supplies
   and the summability slot `Limit.summable_norm_nlSummand` supplies;
4. the kernel defect converts `Kflat` into the `eps`-independent `Density.Kern` by additivity of
   the `tau`-integral.

**Where `Kflat * rho`'s integrability comes from, and why not from continuity of `Kflat`.** Step 4
is `MeasureTheory.integral_add`, so both summands must be integrable on `Set.Ioc 0 t`. `Kern *
rho` is continuous (`Density.Kern` is a polynomial in the time slot against `f0hat` at a moving
point, and the density trace is P23 item H2), but `Kflat` is a Gaussian convolution and its time
regularity is blueprint item **I5**, which item I2 does not own. It is not needed:
`Kflat(t-tau,k) * rho(tau,k)` is exactly `-Density.bgTrace` (`Density.bgTrace_eq_neg_Kflat_mul`,
unconditional), and the integrability of `bgTrace` on the window is the `hbgt` clause of
`Limit.volterra_integrability_of_solution` — already in hand, because step 1 spends that clause
anyway. So step 4 costs one pointwise identity and no new analysis.

**The four source pieces are binders with their `Gevrey/GlobalClosure/Data.lean` defining
equations** (`hHinf`, `hTHLf_eq`, `hTnlf_eq`, `hHdeff_eq`), so the theorem is the `hvolt` field at
the (A-i) pinning rather than a statement about four particular lambdas; `hinit` renames the
solution's datum to the bundle's `fin` field, which at the constructed solution is conclusion 2 of
`Limit.exists_regProfileSolution_globalData13_unconditional`.

## Downstream users

Blueprint item **I8** (`Limit.globalData13_of_solution`), which is not yet built: this is the
`hvolt` field of that constructor.

## Compatibility notes

**Page status is `partial`, matching `Docs/formalization_map/modules/landaudamping_limit_profile_volterra.md`** — the module that
carries the same label at `Limit.volterra_flat_of_solution`. `hvolt_of_solution` takes the
solution's envelope, its window bound, its joint fibre continuity, the equilibrium's envelope and
continuity, and the four defining equations as named hypotheses. Every one of them has a producer
in the tree (P23 items G2', H1, `Limit.MomentData.hf0env`/`hf0sm`, and the pinning itself), but no
declaration composes them yet: that composition is item **I8**, and until it lands this module's
content is conditional in the sense `scripts/check_page_status.py` measures.

The conclusion is stated a.e. on `Set.Ioc 0 T` at `k != 0` only because `GlobalData13.hvolt` is
stated that way; the proof gives it at **every** `t` in `Set.Ioc 0 T` and at **every** `k`, and
neither restriction is used anywhere in it.

`pieps_integral_regBg_eq_bgTrace` names a step that `Limit.volterra_hprofile_of_solution`
(`Limit/Profile/Volterra.lean`) performs inline as its `hbg`. The two proof bodies coincide;
folding the landed one onto this name is registered as `DEBT-P23-bgtrace-step-inline`.

## Deferred tasks

None; the two entries above are the record for the two pieces of cleanup this item leaves behind.
