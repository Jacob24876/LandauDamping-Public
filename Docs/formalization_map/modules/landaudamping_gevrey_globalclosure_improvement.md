---
module_path: LandauDamping/Gevrey/GlobalClosure/Improvement.lean
import_path: LandauDamping.Gevrey.GlobalClosure.Improvement
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p14-global-bootstrap-closure
alignment:
  - label: thm:P14-closure
    declaration: forcing_of_absorption
    status: proved
    divergence: the clause of `thm:P14-closure` that P08's absorption hypothesis (D) is
      discharged rather than assumed; it is proved here from the pre-absorption forcing
      bound and `EnergyBootstrap.absorption_of_bootstrap`, with `c_λ` pinned at `a·δ`,
      the constant the landed `neg_deriv_lam_ge` provides.
  - label: thm:P13-main
    source: p13-density-bootstrap-improvement
    declaration: exists_densityImprovementAt_uniform
    status: partial
    divergence: the same specialization as `exists_densityImprovementAt`, with the `∃ C_HL`
      moved outside the `GlobalData` binder (P15 gate G-1, branch (a)); the proof term is
      unchanged, since the witness comes from `Density.density_improvement_toReal` on an
      argument list that mentions no bundle, and the reordering is what makes `eq:P15-uniform`
      expressible at all.
  - label: cor:P09-improve
    source: p09-energy-bootstrap-improvement
    declaration: energy_improvement_of_globalData
    status: partial
    divergence: P09's improvement read at the `GlobalData` bundle, so it inherits the
      bundle's `hdiff` (register entry `D-4`) through the `bddE` that continuity of `𝖤`
      supplies; the improvement itself is the landed `EnergyBootstrap.energy_improvement`
      applied, not restated.
  - label: thm:P13-main
    source: p13-density-bootstrap-improvement
    declaration: density_improvement_of_globalData
    status: partial
    divergence: P13's improvement read at the `GlobalData` bundle and transported from
      `Volterra.Resolvent.Nb` to `Rho_ε`; it inherits the bundle's standing hypotheses and
      is stated on the closed half-line `0 ≤ T` rather than P13's `0 < T`, the extra
      endpoint being settled by `Rho_ε(0) = 0`.
tags:
  - bootstrap
  - improvement
  - absorption
  - plumbing
  - landau-damping
---

# The two improvement steps, derived from `GlobalData`

The content of the packet's gate G-A, ruled to branch (b): the two hypotheses `hH2` and `hH3`
that the abstract bootstrap closure consumes are **not assumed** by P14. They are proved here, by
calling P09's landed `EnergyBootstrap.energy_improvement` and P13's landed
`Density.density_improvement_toReal` on the standing regularity of `GlobalData` and nothing else.

## Main definitions

- `DensityImprovementAt` — `thm:P13-main` specialized to a bundle: a predicate on the reaction
  constant `C_HL` alone, with the enclosing datum radius `mu`, its comparison
  `GD.data13.lamin ≤ mu`, the source-radius ceiling `mu ≤ P.lam1`, `ε₀`, and `K_Ener`
  quantified **inside** it.

## Main theorems

- `forcing_of_absorption` — `eq:P09-pointwise-abs`, i.e. `EnergyScalars.forcing`, obtained by
  applying P08's absorption (D) to the pre-absorption forcing bound.
- `energyScalars_of_globalData` — the `EnergyScalars` bundle at the pinned quantities.
- `enerFun_zero_le` — `𝖤(0) ≤ ε₀`, `lem:P01-initial`'s energy half read at `enerFun`.
- `energy_improvement_of_globalData` — **`hH2`**: `Ener_ε(T) ≤ 2K_Eε₀`.
- `exists_densityImprovementAt_uniform` — P13's reaction constant exists **before** the bundle:
  one `C_HL` for every `GlobalData` over the same `(P, C_R, γ_W, C_W, C_W')`. P15 gate G-1(a).
- `exists_densityImprovementAt` — the same at a single bundle; statement unchanged from the P14
  landing, now proved by applying the uniform form.
- `density_improvement_of_globalData` — **`hH3`**: `Rho_ε(T) ≤ 2K_ρε₀`.

## Mathematical role

### Where `ε_*`'s middle term earns its place

`forcing_of_absorption`'s `heps1` is P09's `eq:P09-eps1`, the middle term of `epsStar`. Without
it P08's absorption (D) would be a free assumption, which the source explicitly forbids. It is
the one smallness threshold spent *inside* the energy improvement rather than at its boundary,
and it is why the absorption lemma — landed since P09 and, until this module, consumed by no
Lean declaration — finally has a caller.

Of the absorption's thirteen arguments eight are derived here: `hlamnn` from `lam_nonneg`,
`hlamono` from `lam_le_lam_zero`, `hbddE` from `GlobalData.bddAbove_enerFun`, (Λ) from
`neg_deriv_lam_ge`, and `hRnn`/`hTr`/`hCflat`/`hCT` are `GlobalData09` fields. Only `hkap`,
`hKE`, `heps0`, `heps1` and the energy ceiling are supplied by the caller, and the last is
admissibility.

### How much of `EnergyScalars` is discharged

`EnergyScalars_of_bootstrapQuantities` discharges five of the twenty fields itself (`hNm`, `Enn`,
`Qnn`, `QE`, `EQ`). Of the remaining fifteen, `GlobalData09` supplies nine and `energy`;
`forcing` is `forcing_of_absorption`; and four are derived — `hT` from the horizon hypothesis,
`Dnn` from `dissD_nonneg`, `dlnn` from `deriv_lam_nonpos`, `bddE` from continuity. Two of
`energy_improvement`'s own arguments are derived rather than assumed as well: `hE0` is
`enerFun_zero_le` and `_hRho` is `Rho_eps_nonneg`.

### `C_HL` before `ε₀`

`DensityImprovementAt` quantifies `ε₀` and `K_Ener` inside a predicate on `C_HL`. That ordering
is expressible only because of the packet's repair R1, which moved `ε₀` inside the `∃ C_HL` of
`assembly_flat_of_P12` and its three descendants (register entry `HYG-P12-eps0-before-CHL`). It
is the dependency ledger of `rem:P14-quantifiers`, in the type rather than in prose.

`exists_densityImprovementAt` is where `GlobalData13`'s forty-odd fields are spent: each is one
hypothesis of `Density.density_improvement_toReal`, in that theorem's own order. Two of its
hypotheses are **not** fields and are derived — P13's H25 is `GlobalData.Nb_ne_top` and P13's H37
is `GlobalData.bddAbove_enerFun`, which is also `EnergyScalars`' `bddE`.

### The horizon endpoint

`density_improvement_of_globalData` is stated on `0 ≤ T` where P13 states `0 < T`. The extra
endpoint is free: `Rho_ε(0) = 0` and `K_ρ ≥ 1`, so the bound holds at `T = 0` for any `ε₀ ≥ 0`.
Having the closed half-line is what lets the abstract closure consume `hH3` directly.

## Regime

`forcing_of_absorption` and `energy_improvement_of_globalData` at one fixed horizon `0 ≤ T`;
`density_improvement_of_globalData` likewise, splitting on `T = 0`. `Nm` is the multi-index
cardinality `Nonlinear.Nm d ⌊P.m⌋₊` and nothing more, so `MATH-P08-Nmchoose` stays avoided.
`c_λ` is pinned at `P.a * P.delta`. The energy comparison accepts any
`SmallDataAt P mu` with `lam P 0 ≤ mu`; the density comparison additionally requires the bundle's
analytic datum radius to satisfy `GD.data13.lamin ≤ mu ≤ P.lam1`.

## Downstream users

`GlobalClosure/Main.lean`: these two theorems are exactly the `hH2` and `hH3` that
`Continuation.bootstrap_closure_two` takes.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The page is `partial` because every statement is conditioned on a `GlobalData`, whose `hdiff`
  field is register entry `D-4` and which nothing in this repository constructs (register entry
  `MATH-P14-improvement-plumbing`). No mathematics is owed by either improvement step.
