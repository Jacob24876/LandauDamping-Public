---
module_path: LandauDamping/RegularizedVP/Concrete/Nondegeneracy.lean
import_path: LandauDamping.RegularizedVP.Concrete.Nondegeneracy
namespace: RegularizedVP
dependency_layer: Kinetic
status: production
source: p00b-xast-continuation
tags:
  - regularized-vp
  - non-degeneracy
  - nonvacuity
  - bundle-instance
  - landau-damping
---

# The linearized bundle is non-degenerate

`MATH-P16-nondegeneracy`, closed: blueprint item 26 of `P16a`, the statement that distinguishes
`linearizedBundle` from a `scatteringData_zero`-style vacuous instance.

## Main definitions

- `unitLatticeVec` — the `i`-th unit lattice vector, the shortest nonzero mode.
- `coulombSymbol` — a concrete admissible interaction symbol, `Ŵ(k) = |k|⁻¹` off the zero mode.
  Admissible with `C_W = 1`, `γ_W = 0`, where the decay bound holds with *equality*.

## Main theorems

- `fieldAlongSection_FepsTotal_singleMode_ne_zero` — the witness field is nonzero at every point
  of the carrier's base space, wherever the measurable section `boxSection` lands. This is the
  exact statement the tame product needs: not a norm bound, but non-vanishing.
- `linearizedBundle_Feps_singleMode_ne_zero` — **the bundle's field is nonzero** at the witness,
  at time `0`, for *every* choice of `∇_v f⁰`.
- `prodLowTerm_singleMode_ne_zero` — the one-term product does not vanish in `L²`: its
  representative is a pointwise product of a nowhere-zero field factor with the nonzero carrier
  witness.
- `linearizedBundle_NL_singleMode_ne_zero` — **the bundle's vector field is nonzero**, at the
  witness and at the `∇_v f⁰` supported in the one direction the field coefficient survives in.
- `linearizedBundle_nondegenerate` — **item 26**: the two conjuncts together.
- `unitLatticeVec_ne_zero`, `latticeNorm_unitLatticeVec` — the unit lattice vector is a nonzero
  mode of lattice norm `1`, hence inside `Π_ε`'s support whenever `ε ≤ 1`.
- `norm_coulombSymbol_le`, `coulombSymbol_ne_zero` — the concrete symbol is admissible and
  vanishes only at the zero mode.
- `exists_linearizedBundle_nondegenerate` — **item 26's hypotheses are jointly satisfiable**, so
  the non-degeneracy statement is not itself vacuous: at any `0 < d`, any `0 < ε ≤ 1`, and the
  Coulomb-type symbol, the bundle has a datum where both its field and its vector field are
  nonzero.

## Mathematical role

Everything in `Concrete/Assemble.lean` — every discharged field of
`ass:P00B-imported-estimates`, the three `rfl` lemmas pinning the bundle's data, the
unconditional headline `regularizedVP_linearized_gwp` — would hold verbatim of a bundle whose
field functional were identically zero. This module is what rules that reading out, so the
headline solves an equation with content. It is the analogue of the `P08` `calC ≠ 0` obligation
and the discipline of `run_acceleration.md` §7/§8.4 applied to the `P16a` deliverable.

Given `Concrete/SingleMode.lean`'s nowhere-vanishing field, both bundle-level statements are
bookkeeping. `Feps ≠ 0` because a `PhaseSupW` is determined by its function and that function is
nonzero somewhere. `NL ≠ 0` because `prodLowConcrete_single` reads the `d`-term contraction at
`∇_v f⁰ = Pi.single j x` as a one-term product, whose `L²` class is zero only if the carrier
factor is a.e. zero — impossible with a pointwise-nonzero field factor and a nonzero carrier
factor.

## Compatibility notes

- Three hypotheses are spent, all on the *choice* of witness rather than on the result: `k₀ ≠ 0`
  (the `-i k` prefactor of `fieldCoeff` kills the zero mode unconditionally, which forces
  `0 < d` — companion of `MATH-P08-witness-dim-positive`), `latticeNorm k₀ ≤ ε⁻¹` (the mode must
  sit inside `Π_ε`'s support), and `Ŵ(k₀) ≠ 0` (the symbol is constrained only by an **upper**
  decay bound and may be identically zero, in which case the field really is zero and no witness
  exists). `exists_linearizedBundle_nondegenerate` discharges all three.
- The `∃ gradVf0` prefix is essential, not a weakening: `NL_ε(t,·) = −𝓕_ε[·](t)·∇_v f⁰` vanishes
  identically at `∇_v f⁰ = 0` however nondegenerate the field is, so some choice must be made.
  The `Feps` conjunct holds for every `gradVf0` and is stated that way in
  `linearizedBundle_Feps_singleMode_ne_zero`.
- Everything is at budget `M = 0`; see `Concrete/SingleMode.lean`'s page for why that is a
  witness regime and not the intended one.
- Both `∇_v f⁰` and the product's carrier factor are written at the `Lp ℂ 2 (muXast d (0 + 0))`
  spelling rather than at `Xast d (0 + 0)`, so that `prodLowConcrete_single` fires: `Pi.single`
  carries the `Zero` instance, and `Xast`'s is a forwarded `inferInstanceAs`, hence not
  syntactically the one `Concrete/Product.lean`'s lemmas are stated about (that module's own
  docstring records the trap).
- No `alignment:` row: item 26 carries no source label. It is a nonvacuity certificate for the
  rows already on `Concrete/Assemble.lean`'s page, not a formalization of a further statement.

## Downstream users

None yet. The intended consumer is any reader or later packet that needs the linearized headline
known non-vacuous — including the `P16b` upgrade to the quadratic equation, where the same
witness shape will be needed with `Seps ≠ 0`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The witness is not carried to `M ≫ d`; see `Concrete/SingleMode.lean`'s page.
