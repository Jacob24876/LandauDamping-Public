---
module_path: LandauDamping/Limit/Forcing/MomentNorm.lean
import_path: LandauDamping.Limit.Forcing.MomentNorm
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-sigma-deriv
    declaration: ennMixedL2_gevreyMul_sepsMomentTerm_le
    status: partial
    divergence: "The label is the pointwise symbol bound
      `|d^beta_eta sigma_eps| <= Sigma^(|beta|) <k,eta>^(-|beta|)`, which is landed in
      THIS repository as `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le`
      (`Base/FieldTrace/FiberSobolev/SymbolDeriv/SigmaDeriv.lean`) -- it is NOT in `AnalysisBase`,
      which has no twin of it; this
      declaration is only its CONSUMPTION at order gain 0 on the Gevrey-weighted `l^2_k L^2_eta`
      norm, so the label's `<k,eta>^(-|beta|)` decay is discarded rather than spent (the form
      that spends it is the landed `Limit.sobolevNormQ_sepsMomentTerm_le_gain`)."
  - label: eq:P08-vSeps-norm
    declaration: ennMixedL2_gevreyMul_sepsMoment_le
    status: partial
    divergence: "The label at the GEVREY weight on the `l^2_k L^2_eta` carrier, under the standing
      fibrewise-measurability and (where a real-valued norm is taken) finiteness side conditions
      that the source's `ass:P08-S`/`ass:P08-R` supply without stating -- the same class
      `landaudamping_limit_forcing_shearpairing.md` records as a divergence on `eq:P08-T0`, recorded
      here too for consistency. The `Gamma_m` collapse and the `Finset.Iic` re-indexing are the
      label's own."
  - label: eq:P08-vSeps-norm
    declaration: gevreyNormB_sepsMoment_le
    status: partial
    divergence: "The label at the GEVREY weight on the `l^2_k L^2_eta` carrier, under the standing
      fibrewise-measurability and (where a real-valued norm is taken) finiteness side conditions
      that the source's `ass:P08-S`/`ass:P08-R` supply without stating -- the same class
      `landaudamping_limit_forcing_shearpairing.md` records as a divergence on `eq:P08-T0`, recorded
      here too for consistency. The `Gamma_m` collapse and the `Finset.Iic` re-indexing are the
      label's own."
  - label: eq:P08-vSeps-norm
    declaration: dissNormB_sepsMoment_le
    status: partial
    divergence: "The label at the GEVREY weight on the `l^2_k L^2_eta` carrier, under the standing
      fibrewise-measurability and (where a real-valued norm is taken) finiteness side conditions
      that the source's `ass:P08-S`/`ass:P08-R` supply without stating -- the same class
      `landaudamping_limit_forcing_shearpairing.md` records as a divergence on `eq:P08-T0`, recorded
      here too for consistency. The `Gamma_m` collapse and the `Finset.Iic` re-indexing are the
      label's own."
  - label: eq:P08-main
    declaration: enerSqFun_sepsMoment_le
    status: partial
    divergence: "Not the label's estimate, which is Layer D's; this is only the functional
      conversion of the label's proof Step 5 -- `Q(v^. S_eps b)(t) <= N_m^2 Gamma_m^2 Q(b)(t)`,
      i.e. the step that turns `E(t)^2` into `N_m Q(t)` and picks up the outer `N_m` from summing
      over the `N_m` multi-indices -- read at the smoothed moment family rather than at the
      pairing."
  - label: eq:P08-D1
    declaration: dissD_sepsMoment_le
    status: partial
    divergence: "The label defines `D_1(t)` and states `D_1(t)^2 <= N_m D(t)`; this declaration
      is that Cauchy-Schwarz composed with `lem:P08-vSeps-norm` at `M = <grad>^(s/2)`, giving
      `D(v^. S_eps b)(t) <= N_m^2 Gamma_m^2 D(b)(t)`. `D_1` itself is not a named Lean object
      here -- the sum it denotes appears inline in `dissNormB_sepsMoment_le`."
tags:
  - landau-damping
  - p22
  - p08
  - moment
  - smoothing
  - gevrey
  - ennreal
  - coefficient-carrier
  - forcing
---

# `LandauDamping/Limit/Forcing/MomentNorm.lean`

P22 moment-cancellation Layer A: `lem:P08-vSeps-norm` on the Gevrey-weighted coefficient carrier —
the price of moving the outer smoothing `S_eps` off a velocity weight, measured in the norm the
energy and dissipation functionals are actually built from.

## Main definitions

None; this module states only theorems.

## Main theorems

- `ennMixedL2_const_mul` — homogeneity of the `l^2_k L^2_eta` norm in `[0,oo]` under a finite
  constant; no measurability side condition, because `lintegral_const_mul'` has none.
- `ennMixedL2_gevreyMul_mul_le` — a bounded outer multiplier costs exactly its bound:
  `||W_r (mu . c)|| <= K ||W_r c||` whenever `||mu(k,eta)|| <= K`.
- `ennMixedL2_gevreyMul_sepsMomentTerm_le` — one summand of the moment Leibniz expansion, at
  `C(alpha,gamma) Sigma^(|gamma|)` and **free of `eps`**.
- `ennMixedL2_gevreyMul_sepsMoment_le` — `lem:P08-vSeps-norm` in `[0,oo]`: the `Finset.Iic alpha`
  triangle inequality, the `Gamma_m` collapse, and the `gamma -> alpha - gamma` re-indexing.
- `ennMixedL2_gevreyMul_ne_top`, `toReal_ennMixedL2_gevreyMul` — the `[0,oo] -> R` descent of the
  weighted mixed norm.
- `weightedCoeffSq_gevreyMul_sepsMoment_ne_top` — the smoothed moment has finite weighted square
  whenever the data family does.
- `sqrt_weightedCoeffSq_sepsMoment_le` — `lem:P08-vSeps-norm` in `R` at an arbitrary Sobolev
  order, the workhorse behind the two named instances.
- `gevreyNormB_sepsMoment_le` — the `M = 1` instance: `||B v^alpha S_eps b|| <= Gamma_m E(t)`.
- `dissNormB_sepsMoment_le` — the `M = <grad>^(s/2)` instance:
  `||<grad>^(s/2) B v^alpha S_eps b|| <= Gamma_m D_1(t)`.
- `enerSqFun_sepsMoment_le`, `dissD_sepsMoment_le` — the two quadratic functionals, at
  `N_m^2 Gamma_m^2`.

## Mathematical role

`Limit/Smoothing/Term.lean` proved `lem:P08-vSeps-norm`'s combinatorics against the *unweighted*
`sobolevNormQ`. That is the wrong carrier for `eq:P08-main` at the true nonlinearity: the energy
identity is stated on `EnergyBootstrap.enerFun` / `enerSqFun` / `LandauDamping.dissD`, all three of
which are built from `weightedCoeffSq` at a **Gevrey-Sobolev** weight `sobolevGevreyWeight r
(lam P t) P.s`. This module runs the same combinatorics on that carrier, so that the P22
decomposition can quote `||B w_alpha|| <= Gamma_m E(t)` where `w = sepsMoment eps a` and the right
side is the functional the bootstrap actually controls.

The whole chain is `eps`-free: `0 < eps` is spent only inside
`GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one`, never in a constant. That is
`lem:P08-sigma-deriv`'s point and it is visible in every signature here.

The `[0,oo]` layer is not a convenience. `ennMixedL2` is total — no summability, no `MemLp`, `⊤` a
legitimate value — so the whole `Finset.Iic alpha` expansion and its `Gamma_m` collapse run with no
analytic licence at all; the finiteness of the data family is spent exactly once, at
`toReal_ennMixedL2_gevreyMul`, and only by the two `R`-valued layers.

## Compatibility notes

- **The re-indexing is the one truncated-subtraction step and it was probed before it was
  written.** On `Finset.Iic alpha` the map `gamma -> alpha - gamma` is an involution
  (`Nat.sub_sub_self` needs `gamma j <= alpha j`, which is exactly membership), so
  `Finset.sum_nbij'` with the map as its own inverse is the whole of the source's *"each
  `gamma - beta` occurs once"*; and `Finset.Iic alpha` sits inside `multiIndexLeDeg d floor(m)`
  because `|beta| <= |alpha| <= floor(m)`.
- **`dissD` is a sum of `ENNReal.toReal`s, not of squares of `Real.sqrt`s.** So `dissD_sepsMoment_le`
  runs `Real.sq_sqrt ENNReal.toReal_nonneg` in the direction that *creates* a square, the opposite
  of `enerSqFun_sepsMoment_le`, where `gevreyNormB` already is a `Real.sqrt`.
- **The source's `M` is any multiplier with nonnegative symbol; here it is the
  `sobolevGevreyWeight r` family.** Both multipliers the source actually uses — `M = 1` at
  `r = sigma + 1`, and `M = <grad>^(s/2)` at `r = sigma + s/2 + 1` — are instances of
  `sqrt_weightedCoeffSq_sepsMoment_le`, which is stated at an arbitrary real `r`.
- **The Sobolev order of the dissipation half is written in `dissD`'s own associativity,**
  `P.sigma + P.s / 2 + 1`, not `P.sigma + 1 + P.s / 2`. Quoting `dissD` rather than re-associating
  is what keeps `Limit.enerSqFun_hasDerivAt_of_solution`'s trap out of this module.
- **`Limit.ennMixedL2_finsetSum_le` was already landed** in `Limit/CauchyRepair/VectorProduct.lean`
  (blueprint item A2 asked for it again); it is quoted, not restated. The `||.||_e` shape the
  blueprint wrote it in is reached by one `enorm_sum_le` inside
  `ennMixedL2_gevreyMul_sepsMoment_le`.
- **`Limit.aestronglyMeasurable_gevreyMul` and `Limit.aemeasurable_enorm_gevreyMul` were moved**
  from `Limit/Forcing/Assembly.lean` to `Limit/Forcing/Pairing.lean` in the same commit as this
  module, names and statements unchanged, so that this module reaches them without importing the
  P21 assembly. No consumer's proof changed.

## Page status

`production`. Zero `sorry`, zero custom axioms. Every statement is at every `d`, every `eps > 0`,
every real base time `t`, and (for everything below the two functionals) every real Sobolev order
`r`; the only restriction anywhere is `|alpha| <= floor(P.m)`, which is exactly where the
`Gamma_m` collapse needs it.

## Downstream users

None yet in the tree. Layers B–D of `_formalization/p22_moment_cancellation.blueprint.md`
(`Limit/Forcing/{ShearPairing,QuadDecomp,QuadMain}.lean`) are its intended consumers:
`gevreyNormB_sepsMoment_le` converts the two `gevreyNormB` slots of each error bound, and
`enerSqFun_sepsMoment_le` / `dissD_sepsMoment_le` convert the commutator half of `eq:P08-main`
after `Limit.sum_comm_pairing_symbolB_le` is instantiated at the family `sepsMoment eps a`.

## Deferred tasks

- `ennMixedL2_const_mul` is now a compatibility wrapper around AnalysisBase's
  `CylinderFourier.ennMixedL2_const_mul_of_ne_top`. The remaining generic promotion candidate is
  `ennMixedL2_gevreyMul_mul_le`, tracked by `PROM-P22-mixedL2-atoms`.
