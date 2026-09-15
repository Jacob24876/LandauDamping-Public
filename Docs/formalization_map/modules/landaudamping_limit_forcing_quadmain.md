---
module_path: LandauDamping/Limit/Forcing/QuadMain.lean
import_path: LandauDamping.Limit.Forcing.QuadMain
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-Omega
    declaration: le_omegaConst'
    status: proved
  - label: eq:P08-step3err
    declaration: abs_re_pairing_error_le
    status: partial
    divergence: "The label's Step-3 error bound with `eq:P08-M`'s `P` spelled as
      `shearPieceConst . latticeFieldConst . S_q` and under the layer's two standing licence
      bundles; the bracket `|alpha| + Sum_(0!=gamma) C(alpha,gamma) Sigma^(|gamma|)
      (2 + |alpha| + |alpha-gamma|)` and its domination by `Omega_m` are the label's own. The
      left-hand side is a sum of moduli of REAL PARTS where the label's is a modulus; see the
      `eq:P08-main` row for why that shape is forced."
  - label: eq:P08-main
    declaration: sum_abs_re_pairing_regQuadMoment_le
    status: partial
    divergence: "The label at `eq:reg-profile`'s OWN quadratic term `Limit.regQuadMoment` rather
      than at the commutator spelling, on the coefficient carrier. The statement, the exponents,
      the `<t>^2` / `lam <t>^(2-kappa)` split and `kappa = Limit.kapOf P` are the label's own; the
      constants are `Limit.CsharpQ`/`Limit.CflatQ`, which are `eq:P08-Csharp`'s shape at this
      project's `Csharp'`/`Cflat'` (see `Limit/Forcing/QuadConst.lean`). The density `R` is
      `Limit.traceRof` at Sobolev order `sigma` on the punctured lattice at the `J_eps`-regularized
      field (GATE P22-A/P22-B, decided), and the two licence bundles are the standing analytic
      assumptions the source makes silently. AND THE PAIRING SHAPE: the label bounds `|Sum_alpha <.,.>|`, the modulus of the SUM of the complex pairings; the Lean bounds `Sum_alpha |Re <.,.>|`, the sum of the moduli of their REAL PARTS. The two are INCOMPARABLE -- `Sum|Re z| >= |Re Sum z|` but neither dominates `|Sum z|` -- and the real-part shape is forced, not chosen: the exact cancellation this chain runs on (`Limit.re_inner_symbolB_shear_eq_re_inner_comm`) is an identity of real parts, so no complex-valued form exists anywhere in the tree. It is also the shape the consumer needs, `GlobalData09.forcingPre` seeing `2 . forcingGQ = 2(|Re Lambda| + |Re N|)`."
  - label: eq:P09-pointwise
    source: p09-energy-bootstrap-improvement
    declaration: forcingPreQ_of_solution
    status: partial
    divergence: "`GlobalData09.forcingPre`'s shape character for character, at
      `G := Limit.forcingGQ`, `Csharp := Limit.CsharpQ`, `Cflat := Limit.CflatQ`,
      `R := Limit.traceRof` at the regularized density and `kap := Limit.kapOf P`. The divergence
      is inherited from `sum_abs_re_pairing_regQuadMoment_le` (the constants and the density
      convention) and from nothing else; the dissipation term is carried PRE-ABSORPTION, which is
      what keeps `LandauDamping.forcing_of_absorption` a theorem."
tags:
  - landau-damping
  - p22
  - p08
  - p09
  - forcing
  - energy-bootstrap
  - coefficient-carrier
---

# `LandauDamping/Limit/Forcing/QuadMain.lean`

P22 moment-cancellation Layer D, part 5: `eq:P08-main` at the true nonlinearity, and
`GlobalData09.forcingPre` at the constants it pins.

## Main definitions

None; this module states only theorems.

## Main theorems

- `le_omegaConst'` — `eq:P08-Omega` in the shape the three error weights present.
- `abs_re_pairing_error_le` — `eq:P08-step3err`.
- `sum_abs_re_pairing_regQuadMoment_le` — `eq:P08-main` / `thm:P08-main` at
  `Limit.regQuadMoment`. The packet's central estimate.
- `forcingPreQ_of_solution` — `eq:P09-pointwise`, i.e. `GlobalData09.forcingPre`.

## Mathematical role

This is Steps 2–5 of the source's proof of `thm:P08-main`, read at `eq:reg-profile`'s own quadratic
term rather than at the commutator spelling P21 bounded:

1. `Limit.re_coeffPairing_regQuadMoment_decomp` per `alpha` (Layer C, `eq:P08-decomp`);
2. the triangle inequality;
3. the landed `Limit.sum_comm_pairing_symbolB_le` for the cancellation term — **instantiated at the
   arbitrary family `A := sepsMoment eps a`**, which is exactly why no new commutator work is
   needed: P21 stated that theorem at a free moment family;
4. `abs_re_pairing_error_le` for the three error families;
5. the summation over the `N_m` multi-indices with `E(t)^2 <= N_m Q(t)` and items A8/A9, which
   convert the smoothed family's functionals back to the data family's at `N_m^2 Gamma_m^2`.

That last factor is where `eq:P08-Csharp`'s `N_m^2 Gamma_m^2` comes from, and it is why
`Limit.CsharpQ`/`Limit.CflatQ` NARROW the divergence recorded on `Limit/Forcing/Assembly.lean`'s
`eq:P08-main` row rather than adding one.

`forcingPreQ_of_solution` then adds P07's background half — `Limit.abs_re_background_pairing_sum_le`,
the block shared with `Limit.forcingPre_of_solution` under GATE P22-C branch (C-i) — to obtain
`GlobalData09.forcingPre`'s exact shape.

## Compatibility notes

- **Nothing landed is weakened.** `Limit.forcingG`, `Limit.Csharp'`, `Limit.Cflat'` and
  `Limit.forcingPre_of_solution` are untouched; they stop being the instantiation the endgame uses,
  which is `DEC-P22-quadratic-forcing-constants`. `GlobalData09`'s `Csharp`/`Cflat` are parameters
  of that structure, `for-all`-quantified everywhere downstream, and the only constraint anywhere
  is a smallness hypothesis a LARGER constant makes stricter.
- **`le_omegaConst'` needs `gamma <= alpha`**, because `Nonlinear.OmegaConst`'s bracket uses the
  REAL difference `(alpha_j : R) - (gamma_j : R)` while the moment index uses truncated `N`
  subtraction. The two agree exactly on `Finset.Iic alpha`, which is where the sum runs, and
  `Nat.cast_sub` is where that is spent.
- **The dissipation term is pre-absorption.** `LandauDamping.forcing_of_absorption` is a theorem
  precisely because this bound leaves `D(t)` on the right.

## Page status

`production`. Zero `sorry`, zero custom axioms. Every hypothesis is one of: `ass:P08-W`'s decay,
`0 < eps`, `t >= 0` (P07's own regime), or one of the two standing licence bundles
`Limit.QuadEstLicence` / `Limit.RegQuadLicence`, both of which are the class of analytic assumption
the source makes silently, both of which are inhabited at a vanishing field
(`Limit.regQuadLicence_of_field_eq_zero` for the second) and both of which are discharged at a
constructed `Limit.RegProfileSolution` by P22 Layer E
(`Limit.quadEstLicence_of_solution`, `Limit.regQuadLicence_of_solution`).

## Downstream users

Layer F of `_formalization/p22_moment_cancellation.blueprint.md`, where `GlobalData09` is
inhabited: `forcingPreQ_of_solution` is the `forcingPre` field and
`Limit.re_pairing_regProfileRhs_le_forcingGQ` (`Limit/Forcing/QuadRhs.lean`) is the `energy`
field's forcing slot, both at `G := Limit.forcingGQ`.

## Deferred tasks

- `Limit.QuadEstLicence` **is** discharged at a constructed `Limit.RegProfileSolution` since the
  P22 Layer E landing (`Limit.quadEstLicence_of_solution`,
  `Limit/GlobalData/QuadSolution.lean`), together with `Limit.RegQuadLicence`; register entry
  `MATH-P22-quad-pairing-licences` is **closed**.
