---
module_path: LandauDamping/Limit/Forcing/QuadConst.lean
import_path: LandauDamping.Limit.Forcing.QuadConst
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-Omega
    declaration: le_omegaConst
    status: proved
  - label: eq:P08-Csharp
    declaration: CsharpQ
    status: partial
    divergence: "The label's own shape `N_m^2 Gamma_m^2 (M_1 + P Omega_m)`, with `M_1` replaced by
      this project's `Limit.Csharp'` and `P` spelled as its three carrier-side factors
      `Limit.shearPieceConst . Limit.latticeFieldConst . Nonlinear.Sq` (the `sqrt 2` of
      `eq:P08-M` is not spent by this carrier's mismatch families, and `latticeFieldConst` carries
      a component sum and a punctured-lattice comparison the source's vector notation hides). This
      NARROWS the divergence recorded on `Limit/Forcing/Assembly.lean`'s `eq:P08-main` row rather
      than adding one: the `N_m^2 Gamma_m^2` and `P Omega_m` factors that row says have no
      counterpart on this carrier acquire one here."
  - label: eq:P08-Csharp
    declaration: CflatQ
    status: partial
    divergence: "The label's `N_m^2 Gamma_m^2 M_2` at `M_2` replaced by this project's
      `Limit.Cflat'`. No `Omega_m` term appears because the mismatch families carry no
      `lam(t)<Y>^s` factor, so `lem:P08-split-s` never fires on them and they contribute nothing to
      the dissipation constant."
  - label: eq:P09-pairings
    source: p09-energy-bootstrap-improvement
    declaration: forcingGQ
    status: partial
    divergence: "The label's `G = |Lambda| + |N|` with `N` at `eq:reg-profile`'s OWN quadratic term
      `Limit.regQuadMoment` rather than at the commutator spelling `Limit.commCoeffW` that
      `Limit.forcingG` uses; and on the coefficient carrier, so the pairings are
      `Limit.coeffPairing` of Gevrey-weighted coefficient fields rather than `L^2` inner products.
      The two forcings agree at `alpha`-range `{0}` and at a vanishing field, and nowhere else in
      general (`DEC-P22-quadratic-forcing-constants`)."
tags:
  - landau-damping
  - p22
  - p08
  - p09
  - constants
  - forcing
  - coefficient-carrier
---

# `LandauDamping/Limit/Forcing/QuadConst.lean`

P22 moment-cancellation Layer D, part 1: `eq:P08-Csharp`'s constants at the true nonlinearity,
`eq:P09-pairings`' forcing, and the multiplier algebra the error bounds run on.

## Main definitions

- `CsharpQ`, `CflatQ` — `eq:P08-Csharp`'s own shape. **Both are `eps`-free**, which is
  `lem:P08-sigma-deriv`'s point and is visible in the signatures.
- `forcingGQ` — `eq:P09-pairings`' forcing at `eq:reg-profile`'s own quadratic term;
  `Limit.forcingG`'s sibling.

## Main theorems

- `le_omegaConst` — `eq:P08-Omega` at its defining maximum, restated in this namespace.
- `CsharpQ_nonneg`, `CflatQ_nonneg`, `forcingGQ_nonneg` — nonnegativity.
- `CsharpQ_pos`, `CflatQ_pos` — STRICT positivity, which is what
  `LandauDamping.epsStarAt_pos` needs and what makes `thm:P14-main`'s smallness threshold
  `eps_*` positive rather than zero. Added at the P23 audit response: only the `_nonneg`
  forms existed, so the headline could not carry `0 < eps_*`, and at `CsharpQ = 0` the
  definition gives `eps_* = 0` (Lean's `1/0 = 0`) and its smallness block would be
  satisfiable by no `eps0` at all.
- `latticeFieldConst_pos`, `Csharp'_pos`, `Cflat'_pos` — the positivity chain those two
  rest on. The only hypothesis strengthened anywhere in it is `0 < C_W` in place of
  `0 <= C_W`, which `ass:P00-potential` supplies and `thm:P14-main` already assumes.
- `weightMulCoeff_shearMulCoeff` — a real outer multiplier slides into `Limit.shearMulCoeff`'s own
  multiplier slot.
- `momentDropTerm_eq_shearMulCoeff`, `norm_momentDropMul_le` — the drop term as a shear at a
  constant multiplier of size `beta j`.

## Mathematical role

`weightMulCoeff_shearMulCoeff` is the reason item B1 evaluates `mu` at the **outer** frequency.
`eq:P08-Sindef` and `eq:P08-Soutdef` put the mismatch symbol `pi_gamma = d^gamma_eta sigma_eps`
there; after `Limit.coeffPairing_gevreyMul_const_mul_left` and
`Limit.coeffPairing_gevreyMul_realMul_symm` have moved it across the pairing it arrives as an outer
factor on the shear, and it has to end up *inside* `mu` for `Limit.abs_re_shearMul_pairing_le` to
see it — because it is exactly `pi_gamma` that pays for the streaming symbol's growth
(`eq:P08-symbol-pays`, and only at `gamma != 0`).

`Limit.forcingG` and `Limit.forcingPre_of_solution` remain correct and landed; they simply stop
being the instantiation the endgame uses. `GlobalData09`'s `Csharp`/`Cflat` are **parameters** of
that structure, `for-all`-quantified everywhere downstream, and the only constraint anywhere is a
smallness hypothesis that a LARGER constant only makes stricter — so re-pinning them weakens no
landed conclusion.

## Compatibility notes

- **`le_omegaConst` duplicates the landed `Nonlinear.le_OmegaConst`, deliberately.** That
  declaration is carrier-free and identical, but it lives under `Gevrey/Nonlinear/Main/`, which
  GATE P21-A branch (beta) keeps out of the `Limit/Forcing/` tree. The proof is one line, so it is
  re-derived rather than imported. `Docs/formalization_map/duplicate_declarations.txt` is not
  involved: the two have different names.
- **`CsharpQ`/`CflatQ` take no `eps` argument and must keep taking none.** `Gamma_m`, `Omega_m`,
  `Sigma^(n)` and `N_m` all depend on `(d, m)` alone.

## Page status

`production`. Zero `sorry`, zero custom axioms; every declaration is a definition, a positivity
lemma, or an unconditional algebraic identity. The only hypotheses anywhere are `0 <= C_W` on the
two positivity lemmas and `|alpha| <= m` on `le_omegaConst`.

## Downstream users

`Limit/Forcing/QuadRhs.lean` (item D8) and the remaining Layer D items: `CsharpQ`/`CflatQ` are what
`Limit.forcingPreQ_of_solution` will produce, and `weightMulCoeff_shearMulCoeff` is what each of the
five rows of the blueprint's error table runs through.

## Deferred tasks

None.
