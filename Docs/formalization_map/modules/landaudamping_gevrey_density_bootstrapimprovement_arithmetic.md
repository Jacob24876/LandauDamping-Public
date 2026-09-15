---
module_path: LandauDamping/Gevrey/Density/BootstrapImprovement/Arithmetic.lean
import_path: LandauDamping.Gevrey.Density.BootstrapImprovement.Arithmetic
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: production
source: p13-density-bootstrap-improvement
alignment:
  - label: def:P13-KRho
    declaration: KRho
    status: proved
tags:
  - landau-damping
  - p13
  - bootstrap
  - constants
---

# The density bootstrap constant and the two closing arithmetics

## Main definitions
- `KRho` -- **`def:P13-KRho` (`eq:P13-KRho`)**, the density-side bootstrap constant `max(1, 2(1+C_res) C_in)`.

## Main theorems
- `one_le_KRho` -- `1 <= K_Rho`, so the source's `K >= 1` normalization is a theorem here and not a hypothesis.
- `KRho_pos` -- `0 < K_Rho`.
- `two_mul_one_add_Cres_mul_Cin_le_KRho` -- the half of `eq:P13-KRho` the two headline theorems spend, `2(1+C_res) C_in <= K_Rho`, with no hypothesis at all.
- `improvement_arith` -- the `[0,infinity]` absorption core of `thm:P13-main`: from `eq:P12-assembly`, `Ener <= 4 K_Ener eps0`, `eq:P13-eps0` and finiteness, conclude `N <= ofReal (4(1+C_res) C_in eps0)`.
- `improvement_arith_singleK` -- the `[0,infinity]` substitution core of `cor:P13-verbatim`: from `eq:P12-assembly`, bootstrap bounds on both factors and `eq:P13-eps0-single`, conclude `N <= ofReal (2 K eps0)`.

## Mathematical role
Everything here is scalar: no integral, no Fourier transform, no `eps`. The only
Landau-damping content is the *names* of the constants.

`improvement_arith` absorbs the self-referential term `mu * N` into the left-hand side and so
never needs an a priori bound on `N` itself, which is exactly what lets `K_Rho` be fixed before
`K_Ener` is known (`DEC-P09-twoK`). `improvement_arith_singleK` instead substitutes bootstrap
bounds for *both* factors of the product `N * Ener`, legitimate because that product has
homogeneity `(1,1)` and therefore produces `K^2 eps0^2` against a target `K eps0`; it uses **no**
closure lemma at all, and that absence is the content of `rem:P13-no-rho-hyp`.

The dependency ledger `rem:P13-quantifiers` asks for is mechanically visible in `KRho`'s
signature, whose arguments are `d, P, C_R, gamma` and nothing else -- no `C_HL`, no `C_nl`, no
`K_Ener`, no `eps0`, no `T`, no `eps`.

## Compatibility notes
**The closure step is the landed `ℝ≥0∞` lemma, not the real one.**
`Density.le_two_mul_of_le_add_half` (`Assembly.lean:251`) is what `improvement_arith` spends,
because `Volterra.Resolvent.Nb` is extended-nonnegative-valued and the absorption happens there.
The real-valued sibling the source labels `lem:P13-closure` is
`AnalysisBase.LinearClosure.linear_closure`, landed in the base library beside
`QuadraticClosure` and carrying that label's `alignment:` row there.

**The division form of the smallness hypothesis is safe here.** `0 < C_nl` (`Cnl_pos`) together
with `C_HL >= 0`, `C_res >= 0` and `K >= 1` makes the denominator of `eq:P13-eps0` strictly
positive, so -- unlike P09's `energy_improvement`, which has to branch on `eq_or_lt_of_le` -- no
`1/0 = 0` case arises and the statement can match the source display literally (decision gate
G3 branch (a)).

**No generic ENNReal numeral lemma is exported.** An earlier draft carried a named
`ofReal_one_half` (`ENNReal.ofReal (1/2) = 2⁻¹`) at the top level of this module. It has no
Landau-damping content and did not belong in this namespace; since bare `simp` closes it, it is
now a one-line `have` inside `improvement_arith` rather than a declaration to promote. Nothing is
deferred by that -- there is no lemma left to move.

**Three hypotheses of `improvement_arith` are carried for regime fidelity and unused.**
`_hcin`, `_heps00` and `_hEner0` record the source's `C_in >= 0`, `eps0 >= 0` and `Ener >= 0`;
the proof needs only `C_res >= 0`, `0 < C_nl`, `C_HL >= 0`, `K_Ener >= 1` and the two displayed
bounds. They are named with a leading underscore, the same convention as
`QuadraticClosure.quadratic_closure`'s `_hth2`.

## Downstream users
`LandauDamping.Gevrey.Density.BootstrapImprovement` -- `density_improvement`,
`density_improvement_toReal` and `density_improvement_singleK` are each this module's arithmetic
wrapped in `Density.assembly_flat_of_P12`'s hypothesis block.

## Deferred tasks
None.
