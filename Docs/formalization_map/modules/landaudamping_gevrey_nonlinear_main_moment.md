---
module_path: LandauDamping/Gevrey/Nonlinear/Main/Moment.lean
import_path: LandauDamping.Gevrey.Nonlinear.Main.Moment
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: lem:P08-V
    declaration: abs_V_le
    status: partial
    divergence: the estimate `|V_alpha| <= |alpha| P Gamma_m^2 <t> ||A rho_eps(t)|| E(t)^2` is
      `eq:P08-V`'s with every constant verbatim, and three things about it are not the source's.
      (a) **The left-hand side carries `(2 * Real.pi) ^ d`**, inherited from `lem:P08-isometry` in
      pairing form (`plancherel_inner_sourceNormalized`): the repository's `CylinderL2` pairing is
      the mass-one-torus inner product while the source's pairing and `eq:P08-normnotation`'s norms
      are source-normalized. Both sides of the display are in one normalization so no constant is
      hidden, but Audit 6's caveat travels with it -- that lemma carries `(2 * pi) ^ n` and the `d`
      here is correct only because P08 runs at `n = d`. (b) The density norm on the right is the
      full-lattice `streamNormA` rather than `eq:P08-Arho`'s punctured sum, inherited unchanged
      from `lem:P08-T0`; this enlarges the right-hand side, i.e. weakens the bound, which is the
      safe direction (register entry `LBL-P07-F4`). (c) It is a statement about **any** datum
      meeting the naming, coefficient and regularity relations -- `w_alpha` naming `v^alpha g`,
      `w_{alpha-e_j}` naming `v^{alpha-e_j} g`, `Fw j` naming the field product, `IsWeightCoeff`
      on the weighted images, `ProfileSliceRegular` on five elements, and `def:P08-Seps`'s
      coefficient relation between `g` and `f` -- rather than about `f_eps(t)`. Until 2026-08-09
      this clause read "because nothing in either repository jointly exhibits those relations at
      one profile (`MATH-P08-decomp-nonvacuity`)"; that is now false and the entry is closed.
      `Nonlinear.Witness.witnessMainData` exhibits the relations at one profile, nondegenerately
      (`Witness.witness_nondegenerate`). The row stays `partial` on (a), (b) and on what survives
      of (c): the exhibited profile is a finite-mode Gaussian packet, not `f_eps(t)`.
tags:
  - landau-damping
  - gevrey
  - trilinear
  - velocity-moment
  - ennreal
  - toreal-top-trap
  - asymptotics
---

# P08 slice 11b -- `lem:P08-V`, the moment-drop term

`V_alpha = sum_j alpha_j <B w_alpha, B(F_{eps,j} w_{alpha-e_j})>` is the term the Leibniz rule of
`eq:P08-leibniz` produces when `v^alpha` is commuted past the transport operator `L`. It is the
easiest of the three error terms of `prop:P08-decomp`: no symbol derivative, no `D_t` factor, and
therefore a single `<t>` rather than `<t>^2`.

## Main definitions

- `fieldMajorant` -- `eq:P08-T0`'s integrand, named so that `lintegral_tsum` has a measurable
  function of `eta` to exchange against.

## Main theorems

- `measurable_fieldMajorant` -- the majorant is measurable in the velocity frequency, mode pair by mode pair; its only input is the source's own measurability of the two coefficient families.
- `enorm_mul_enorm_field_summand_le` -- the `l`-summand of the pairing integrand is at most `fieldMajorant`. The only inequality spent is `|E-hat_j(l)| <= |E-hat(l)|`.
- `twoPiPow_mul_norm_inner_le_of_pointwise` -- **the packet's second `[0,infinity] -> R` conversion, factored**: if the pointwise modulus product of the two coefficient fields is at most `K` times `eq:P08-T0`'s `l`-summand, then `(2 pi)^d |<F,G>| <= K P <t> ||A rho_eps(t)|| ||B h_1-hat|| ||B h_2-hat||`, with the three finiteness clauses in conclusion position. Every estimate of section 8.5 is an instance -- `lem:P08-V` at `K = 1`, the four cores of `lem:P08-S` at `K = Sigma^{(|beta|)} <t>` or `K = Sigma^{(|beta|)}`, which is `eq:P08-symbol-pays`.
- `abs_inner_field_mul_le` -- **the displayed pairing bound inside `lem:P08-V`'s proof** (tex 1995-2005): `(2 pi)^d |<B w_1, B(F_{eps,j} w_2)>| <= P <t> ||A rho_eps(t)|| ||B w_1-hat|| ||B w_2-hat||`, with the three finiteness clauses in conclusion position.
- `abs_V_le` -- **item 72, `lem:P08-V` (`eq:P08-V`)**.

## Mathematical role

The proof is the source's, step for step: `lem:P08-isometry` in pairing form,
`eq:P08-prodfourier2` for the second coefficient, `|E-hat_j| <= |E-hat|`, `lintegral_tsum` to
exchange the `l`-sum with the `eta`-integral, `lem:P08-T0`, then `lem:P08-vSeps-norm` twice at
`M = 1` (once at `gamma = alpha`, once at `gamma = alpha - e_j`).

**This is the packet's second `[0,infinity] -> R` conversion point**, `cor:P08-maincomm` having been
the first. It is handled the same way and for the same reason: every finiteness is a `!= top`
**conjunct of the conclusion** of `abs_inner_field_mul_le`, never a `toReal` in the statement, so
nothing can satisfy the bound through `toReal top = 0` or through a real `tsum` of a non-summable
family reading `0`.

`alpha - e_j` is truncated natural subtraction and needs **no case split**:
`sum_i (alpha - e_j) i <= |alpha| <= m` holds at every `j` by `Nat.sub_le`, so `lem:P08-vSeps-norm`
applies uniformly, and at `alpha_j = 0` the coefficient `(alpha j : C)` is zero and multiplies the
junk term away. `Nonlinear.calV_eq_filter` (`Gevrey/Nonlinear/Algebraic.lean`) is the fidelity twin
recording that the tex's `sum_{j : alpha_j >= 1}` is the same number; it is already proved and is
not restated here.

## Downstream users

`Gevrey/Nonlinear/Main.lean` (`thm:P08-main`), through `Main/Assembly.lean`'s per-`alpha`
assembly. `abs_inner_field_mul_le` is also the template `Main/Mismatch/Cores.lean` follows for
`lem:P08-S`'s four cores.

## Compatibility notes

`abs_inner_field_mul_le` takes the two `MemLp`/`Summable` pairs at the weighted carriers
`weightMul B (srcCoeffIntegral d d w_i)` rather than deriving them, exactly as
`abs_inner_commutator_le` does; `abs_V_le` supplies them from
`Main/Functionals.lean`'s `memLp_summable_and_mixedL2_weightMul_le_GammaConst_Efun`, which is
`lem:P08-vSeps-norm` composed with the carrier bridge. So the finiteness that `abs_V_le` spends is
`ass:P08-R`(Rb)'s, entered once at the profile `f` rather than once per multi-index.

## Deferred tasks

None owed by this module. The conditionality recorded in the `lem:P08-V` row is
`MATH-P08-decomp-nonvacuity`'s, inherited unchanged from items 66 and 69 and not enlarged here.
