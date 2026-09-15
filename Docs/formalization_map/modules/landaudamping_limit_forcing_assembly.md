---
module_path: LandauDamping/Limit/Forcing/Assembly.lean
import_path: LandauDamping.Limit.Forcing.Assembly
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-main
    declaration: sum_comm_pairing_symbolB_le
    status: partial
    divergence: "The label's nonlinear energy estimate, proved natively on the COEFFICIENT carrier
      (GATE P21-A branch (beta), `DEC-P21-forcing-carrier`) rather than transported from
      `Nonlinear.nonlinear_commutator_estimate`, which is stated over `Nonlinear.MainData` and the
      `CylinderL2` carrier. Four recorded differences. (i) The constants `Limit.Csharp'` and
      `Limit.Cflat'` are this packet's, not `eq:P08-Csharp`'s `N_m^2 Gamma_m^2 (M_1 + P Omega_m)`.
      NARROWED at the P22 moment-cancellation landing: the `N_m^2 Gamma_m^2` and `P Omega_m`
      factors DO have a counterpart on this carrier, in `Limit.CsharpQ` / `Limit.CflatQ`
      (`landaudamping_limit_forcing_quadconst.md`, `DEC-P22-quadratic-forcing-constants`), built
      from the velocity-moment expansion `lem:P08-vSeps-norm` (`Limit/Forcing/MomentNorm.lean`)
      and the `S_eps`-mismatch families `S^in_alpha`, `S^out_alpha`
      (`Limit/Forcing/QuadMismatch.lean`), both of which this row's earlier text said had none.
      What remains divergent on THIS declaration is only that it is stated at `Limit.Csharp'` /
      `Limit.Cflat'`, which are the `M_1` / `M_2` slots of the label's shape; the assembled
      constant is `Limit.CsharpQ`'s and lives on `Limit/Forcing/QuadMain.lean`'s row.
      (ii) The left-hand side is the pairing against the COMMUTATOR `Ĉ_B`, which is equal to the
      label's `Re <B v^alpha f, B (F_eps . D_t v^alpha f)>` by the exact cancellation
      `Limit.re_inner_symbolB_shear_eq_re_inner_comm` (`lem:P08-drift`, clause (i)'s real-part
      content) -- an identity, not an
      estimate, but the two spellings are different terms and the row says which is proved.
      (iii) The exponent `2 - kappa` is the label's own, at `kappa = Limit.kapOf P = sigma - q`,
      and `4 <= kappa` is proved (`Limit.four_le_kappa`). Relative to the P21-LANDED form of this
      same theorem this is a weakening, and it is GATE P22-A's disclosed price:
      `Limit.sum_comm_pairing_symbolB_le`'s time decay drops from `⟨t⟩^{2−(σ+1−q)}` to
      `⟨t⟩^{2−(σ−q)}`, one power less, in exchange for the density factor being the source's own
      `𝖠`-weighted norm rather than the `𝖡`-weighted one (`DEC-P22-density-order`). (iv) The
      label's `(2 pi)^d` on the left (`MATH-P08-main-conditional` clause (ii)) does not appear:
      this route never leaves the coefficient carrier, so there is no torus-vs-box normalization to
      place. The density norm is `Limit.traceRof` at an independent density field, carrying that
      declaration's one remaining disclosed convention (the bare trace)."
  - label: prop:P07-bg-quantified
    source: p07-energy-linear-background
    declaration: abs_re_background_pairing_sum_le
    status: partial
    divergence: "P07's estimate summed over `multiIndexLeDeg d floor(P.m)` and read on the
      COEFFICIENT carrier: the left factor is `Limit.gevreyNormB` summed as
      `EnergyBootstrap.enerFun` rather than the label's `L^2` norms, and the density norm is
      `Limit.traceRof` -- P07's own full-lattice `streamNormA` at Sobolev order `sigma`, restricted
      to the punctured lattice. That restriction is EXACT, not an inequality: P07 sees the density
      only through `CylinderFourier.fieldSymbol W rho`, whose `l = 0` value vanishes identically
      because of the `latticeNorm 0 = 0` factor, so the zero mode may be deleted from both sides.
      The proof is `Limit.forcingPre_of_solution`'s own, moved verbatim (GATE P22-C branch (C-i));
      nothing was reproved and no hypothesis was added."
  - label: eq:P09-pairings
    declaration: forcingG
    source: p09-energy-bootstrap-improvement
    status: partial
    divergence: "The label's two pairings `Lambda(t)` and `N(t)`, combined into the forcing
      `G(t) = |Lambda(t)| + |N(t)|` that `eq:P09-E` and `eq:P09-pointwise` use, with both terms
      spelled as coefficient pairings. (The blueprint cites this item as `eq:P09-Gfun`, a label
      that exists in no registered source; see `LBL-P21-P09-Gfun-absent` and the declaration's own
      docstring.) Narrower in three recorded ways. (i) No regularization parameter: the field is
      built from `Limit.bareFieldCoeff` at a FREE density field `b`, so `eps` occurs nowhere,
      where the label's `Lambda` and `N` are built from `f_eps` and `E_eps`. Since GATE P22-B
      branch (B-i) that `b` is an independent argument rather than `A t 0`, so the regularized
      instantiation `b := fun tau => Jeps eps (A tau 0)` -- the field the constructed solution's own
      equation produces -- is available without editing anything here
      (`DEC-P21-trace-regularizer`, `DEC-P22-regularized-density`). (ii) The background coefficient
      family `Bg` is an abstract
      argument rather than a synthesized object `E_eps . grad_v f^0`; this is exactly how
      `prop:P07-bg-quantified` treats it (an arbitrary `a` dominated pointwise by
      `||fieldSymbol W rho(k)|| ||Phi(eta - t k)||`), so the equilibrium enters only through that
      domination hypothesis. (iii) `N(t)` is written at the COMMUTATOR, which
      `Limit.re_inner_symbolB_shear_eq_re_inner_comm` shows equals the label's shear pairing under
      that theorem's nine analytic licences."
  - label: eq:P09-pointwise
    declaration: forcingPre_of_solution
    source: p09-energy-bootstrap-improvement
    status: partial
    divergence: "The label's pre-absorption forcing bound, i.e. `GlobalData09.forcingPre`, proved
      rather than assumed. The SHAPE is the field's character for character -- same three summands,
      same `2`s, dissipation term still on the right -- and the divergences are entirely inherited:
      the two P08 constants are `Limit.Csharp'`/`Limit.Cflat'` rather than `eq:P08-Csharp`'s (see
      the `eq:P08-main` row), `R` is `Limit.traceRof` at a free density field with its bare-trace
      convention (`DEC-P21-trace-regularizer`, `DEC-P22-regularized-density`), and `G` is
      `Limit.forcingG` with the three departures its own row records. `kappa` is now
      `Limit.kapOf P = sigma - q`, the label's own number, at the price GATE P22-A discloses and
      this row inherits verbatim: `Limit.sum_comm_pairing_symbolB_le`'s time decay drops from
      `⟨t⟩^{2−(σ+1−q)}` to `⟨t⟩^{2−(σ−q)}`, one power less, in exchange for the density factor
      being the source's own `𝖠`-weighted norm rather than the `𝖡`-weighted one
      (`DEC-P22-density-order`). P07's constant `Background.Cstar` is the source's, unchanged.
      Nothing is assumed about a solution: the statement holds for every coefficient family
      satisfying the standing regularity, and it is a `GlobalData09` field shape, not that
      structure's inhabitation."
tags:
  - landau-damping
  - p21
  - p08
  - p09
  - forcing
  - forcingPre
  - gevrey
  - coefficient-carrier
  - globaldata09
---

# `LandauDamping/Limit/Forcing/Assembly.lean`

P21 Part B, branch (beta), items Bbeta8-Bbeta10: `eq:P08-main` on the coefficient carrier, and
`GlobalData09.forcingPre` **discharged**.

## Main definitions

- `kapOf` — `kappa = sigma - q`, `rem:P08-two-t`'s own surplus at the source's density order.
- `Csharp'` — `C_sharp` on this carrier, `2 sqrt 2 K(P) d C_W 2^(gamma/2) S_q`.
- `Cflat'` — `C_flat` on this carrier, the same product without the doubling.
- `forcingG` — `eq:P09-pairings`, `G(t) = |Lambda(t)| + |N(t)|` as coefficient pairings, at a FREE
  density field `b`.

## Main theorems

- `Csharp'_nonneg`, `Cflat'_nonneg` — positivity of the two constants.
- `abs_re_background_pairing_sum_le` — **GATE P22-C branch (C-i)**: `prop:P07-bg-quantified` summed
  over the truncated moment range, extracted out of `forcingPre_of_solution`'s body so that the P22
  quadratic forcing can share one proof of it.
- `ofReal_abs_re_comm_pairing_le` — `eq:P08-main` at a **single** velocity moment, in `[0,oo]`.
- `sum_comm_pairing_symbolB_le` — **Bbeta8**, `eq:P08-main` summed over the truncated moment range
  and descended to `ℝ`.
- `forcingG_nonneg` — `G(t) >= 0`.
- `weightedField_eq_gevreyMul` — P07's weighted field IS this packet's weighted datum, by `rfl`.
- `forcingPre_of_solution` — **Bbeta9**, `eq:P09-pointwise`, i.e. `GlobalData09.forcingPre`.

## Mathematical role

Cauchy-Schwarz is applied **three times, against two different left factors**, which is why the
absolute pairing of `Limit.ofReal_abs_re_coeffPairing_le` is needed rather than the landed
`Limit.abs_re_coeffPairing_le`:

| piece | lattice engine | left factor | lands in |
|---|---|---|---|
| Region II, `1` summand | `l^1`, `latticeFactorL1_le` | `B v^a f` | `C_sharp <t>^2 R Q` |
| Region II, `lam<Y>^s` | `l^1`, `latticeFactorL1_le` | `<grad>^(s/2) B v^a f` | `C_flat lam <t>^(2-k) R D` |
| Region I | `l^2`, `latticeFactorL2_le` + `l1L2Norm_gevreyMul_one_le` | `B v^a f` | `C_sharp <t>^2 R Q` |

The middle row is the only one that decays in `t`, and it is the only one that has to: `kappa >= 4`
(`Limit.four_le_kappa`) is what `GlobalData09.hkap` demands and what makes P08's absorption (D) —
`LandauDamping.forcing_of_absorption` — available to P22.

`forcingPre_of_solution` then adds P07's landed `Background.abs_inner_background_le_gevreyNormB`,
whose density norm is at Sobolev order `sigma` — which is now `Limit.traceRof`'s own order, so
P21's lifting step through `Limit.streamNormA_mono_order` is gone. What replaces it is feeding P07
the PUNCTURED density: its `ha` slot sees the density only through `CylinderFourier.fieldSymbol`,
whose zero mode is identically `0`, so neither the hypothesis nor the conclusion's left-hand side
changes and P07's full-lattice `streamNormA` becomes `Limit.traceRof` EXACTLY, not up to an
inequality.

## Compatibility notes

- **`Limit.forcingPre_of_solution` is `GlobalData09.forcingPre`'s shape, character for character**,
  at `R := Limit.traceRof P b`, `G := Limit.forcingG P W b Bg A`,
  `fcoeff := fun tau alpha => mixedCoeffUncurry (A tau alpha)`,
  `Cstar := Background.Cstar P.sigma C_W d ⌊P.m⌋₊ Theta0`, `Csharp := Limit.Csharp' P C_W gamma`,
  `Cflat := Limit.Cflat' P C_W gamma`, `kap := Limit.kapOf P`. The field's own side conditions are
  discharged: `hCstar` by `Background.Cstar_nonneg`, `hCsharp`/`hCflat` by `Csharp'_nonneg` /
  `Cflat'_nonneg`, `hkap` by `Limit.four_le_kappa`, `Rnn` by `Limit.traceRof_nonneg`, `hTr` by
  `Limit.traceR_le_enerFun` (P21 Part A). What is NOT supplied here is the rest of the structure —
  `energy` (E), the six integrability clauses, `hI1`/`hI2` — which are P22's.
- **The density field `b` is free throughout** (GATE P22-B branch (B-i)). `sum_comm_pairing_symbolB_le`,
  `forcingG` and `forcingPre_of_solution` take it as an argument; the P21 forms are the instances
  at `b := fun tau => A tau 0`. No proof body relates `b` to `A` — checked, not assumed — which is
  what lets P22 instantiate at `fun tau => Jeps eps (A tau 0)`.
- **The dissipation term is carried PRE-absorption.** That is deliberate and is what
  `GlobalData09`'s own docstring requires: carrying the pre-absorption form is what makes
  `forcing_of_absorption` a theorem rather than a free assumption.
- **The region-free dichotomy of `Forcing/CommutatorBound.lean` is not used, and cannot be.** See
  the `Forcing/Region.lean` page: its shape spends the surplus the `<t>^(-kappa)` refund needs, so
  `forcingPre`'s dissipation coefficient would be unattainable at any constant.
- **No file outside `Limit/Forcing/` was edited.** `Gevrey/Background/Estimate/Pairing.lean`,
  `Gevrey/Dissipation.lean` and `Gevrey/EnergyBootstrap/Instantiation.lean` are consumed as they
  stand; the four earlier `Limit/Forcing/` modules were re-derived at the repaired conventions.
- **One declaration was ADDED to this module at the P22 moment-cancellation Layer D landing,
  by extraction.** `abs_re_background_pairing_sum_le` is the `hLam`/`hLamSum` block that used to sit
  inside `forcingPre_of_solution`, lifted verbatim to a public theorem (GATE P22-C, branch (C-i));
  `forcingPre_of_solution` now calls it, its statement and hypothesis list unchanged, and P22's
  `Limit.forcingPreQ_of_solution` calls it too. One proof, two consumers, no duplication debt.
- **Two declarations left this module at the P22 moment-cancellation Layer A landing.**
  `aestronglyMeasurable_gevreyMul` and `aemeasurable_enorm_gevreyMul` moved to
  `Limit/Forcing/Pairing.lean`, names and statements unchanged: they are facts about `gevreyMul`,
  not about `eq:P08-main`, and `Limit/Forcing/MomentNorm.lean` consumes them without needing this
  module. They remain in scope here through the import and no proof in this file changed.

## Page status

`production`. Every hypothesis is a standing regularity or finiteness clause, not an undischarged
mathematical assumption: `hrho` (square-summability of the weighted density family off the zero
mode), `hfinE`/`hfinD`
(finiteness of the two weighted coefficient functionals) are what keep `traceR`, `enerSqFun` and
`dissD` from collapsing to their junk values; `hmw` is fibrewise measurability; `habs` is the
absolute convergence of the mode series of the pairing; `hbg` is `prop:P07-bg-quantified`'s own
hypothesis block. The three `partial` rows are CONSTANT and CONVENTION divergences plus one scope
note, not conditionality.

## Downstream users

P22: `LandauDamping.forcing_of_absorption` and `EnergyBootstrap.EnergyScalars`, once the remaining
`GlobalData09` fields are supplied. Nothing consumes this module yet.

## Deferred tasks

- **`GlobalData09` is not inhabited here.** This module discharges the `forcingPre` field's shape
  and (with P21 Part A) `R`, `Rnn`, `hTr`; the `energy` field (E), the six integrability clauses
  and `hI1`/`hI2` are P22's, and the structure cannot be built until they land.
- The instantiation at the P20-constructed solution is `Limit.traceR_of_globalData13_clauses`'s
  pattern applied to this statement's hypothesis list; it is not written, because `habs`, `hfinD`
  and `hbg` are not among the clauses `exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional`
  currently delivers (P22 Layer D1).
- The **regularized** instantiation `b := fun tau => Jeps eps (A tau 0)` is not written; the chain
  is now general enough to accept it, and pinning it is P22 items B4/B5, whose price is
  `MATH-P08-trace` clause (b) (`DEC-P22-regularized-density`).
