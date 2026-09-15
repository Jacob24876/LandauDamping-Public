---
module_path: LandauDamping/Gevrey/Nonlinear/Main/Mismatch/Cores.lean
import_path: LandauDamping.Gevrey.Nonlinear.Main.Mismatch.Cores
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-symbol-pays
    declaration: symbol_transport_pointwise_le
    status: partial
    divergence: `eq:P08-symbol-pays` itself -- `|pi_beta(X)| |eta - tk| <= Sigma^{(|beta|)} <t>` --
      is `Regularizer.abs_euclidCoordDerivFamily_sepsSymbol_mul_norm_sub_smul_le`, and that row is
      on the `Regularizer` page. This declaration is the **`[0,infinity]` pointwise-majorant form
      that `lem:P08-S`'s proof actually consumes**: the product of the two coefficient moduli, one
      carrying `pi_beta` and the other the transported `D_t`-weighted series, is at most
      `Sigma^{(|beta|)} <t>` times `eq:P08-T0`'s `l`-summand. So it claims the label only for that
      application, and it spends the scalar inequality once rather than restating it.
      `ofReal_abs_sepsDerivSymbol_mul_enorm_le` is the same inequality with both sides as a single
      `ENNReal.ofReal`, and carries `beta /= 0` for the reason the source gives.
tags:
  - landau-damping
  - gevrey
  - trilinear
  - gaussian-regularizer
  - ennreal
  - multi-index
  - asymptotics
---

# P08 slice 11c -- the four cores of `lem:P08-S`

`lem:P08-S`'s two halves each split into **two** pairing bounds -- one carrying the transport
factor `E-hat_eps(t,l) i(eta - tk)` and one carrying only `E-hat_{eps,j}(t,l)` -- and each of those
appears with the symbol `pi_beta = d^beta_eta sigma_eps` in **either** slot of the pairing. That is
four theorems, and this module is all four.

## Main theorems

- `enorm_ofReal_sobolevGevreyWeight` -- the weight as a single `ENNReal.ofReal`; used by both summand lemmas and all four cores.
- `ofReal_abs_sepsDerivSymbol_mul_enorm_le` -- `eq:P08-symbol-pays` in `[0,infinity]`, with `beta /= 0`.
- `ofReal_abs_sepsDerivSymbol_le` -- `eq:P08-sigma-deriv` with the bracket dropped, in `[0,infinity]`; no hypothesis on `beta`.
- `symbol_transport_pointwise_le` -- the **transport summand shape**: the pointwise majorant costs `Sigma^{(|beta|)} <t>` times `eq:P08-T0`'s `l`-summand.
- `symbol_field_pointwise_le` -- the **plain summand shape**: `Sigma^{(|beta|)}`, with no `<t>`.
- `enorm_ofReal_sepsDerivSymbol` -- `pi_beta` is real-valued by construction, so its coerced enorm is the absolute value.
- `abs_inner_symbol_transport_slot_two_le` -- **`S^out`'s first summand** (tex 2059-2070): symbol in slot two, with the transport factor; costs `<t>^2`.
- `abs_inner_symbol_transport_slot_one_le` -- **`S^in`'s first summand** (tex 2110-2120): symbol in slot one, with the transport factor; costs `<t>^2`.
- `abs_inner_symbol_field_slot_two_le` -- **`S^out`'s second summand** (tex 2078-2083): symbol in slot two, no transport factor; costs a single `<t>`.
- `abs_inner_symbol_field_slot_one_le` -- **`S^in`'s second summand** (tex 2125-2127): symbol in slot one, no transport factor; costs a single `<t>`.

## Mathematical role

`eq:P08-symbol-pays` is the whole content: one `eta`-derivative of `sigma_eps` buys back the entire
profile derivative, at the price of one `<t>` and with **no `eps`** (`Sigma^{(n)}`'s signature is
`(d n : N)`). Everything else is `lem:P08-V`'s machinery unchanged -- the two summand lemmas
produce exactly `Main/Moment.lean`'s `fieldMajorant` times a scalar, and
`twoPiPow_mul_norm_inner_le_of_pointwise`, the conversion kernel stated at a free scalar `K` for
precisely this reason, closes all four cores.

## Four theorems, never a slot flag

`S^out` has `T_{pi_beta}` in slot two and `S^in` in slot one; in slot one Mathlib's `inner` is
conjugate-linear, and `calSin` carries `conj(i^{|beta|})` for exactly that reason
(`calSin_coeff`: `conj(i^n) = (-i)^n`). **The moduli agree**, which is precisely how a wrong slot
would build clean and survive to `thm:P08-main` -- the risk the blueprint names first. So the slot
is fixed by the *statement* of each theorem, by which element is the first argument of `inner`, and
never by a boolean.

That the moduli agree is also why the four proofs share their two summand lemmas: `enorm` is
multiplicative and commutative, so the pointwise majorant is the same whichever of the two
coefficient fields carries `pi_beta`. The statements differ; the majorant does not. And `pi_beta`
is `sepsDerivSymbol`, **real-valued by construction**, so `||conj pi_beta|| = ||pi_beta||` is not a
step anyone has to take.

## Downstream users

`lem:P08-S` itself -- items 73a (`abs_Sout_le`) and 73b (`abs_Sin_le`) -- which sums these four over
the punctured `Finset.Iic alpha` with the weights `binom(alpha,beta)` and, per `beta`, over the `d`
field components. **Those two are NOT YET IN THE TREE**; see the Deferred tasks below.

## Compatibility notes

Every core takes the two `MemLp`/`Summable` pairs at the weighted carriers rather than deriving
them, exactly as `abs_inner_commutator_le` and `abs_inner_field_mul_le` do; the consumer supplies
them from `Main/Functionals.lean`'s `memLp_summable_and_mixedL2_weightMul_le_GammaConst_Efun`.

`beta /= 0` is required by the two transport cores and **not** by the two field cores. That is not
an oversight: `eq:P08-symbol-pays` is *false* at `beta = 0`, its left side growing like `<k,eta>`
while its right is constant, whereas `eq:P08-sigma-deriv` with the bracket dropped holds at every
`beta`. `lem:P08-S`'s index set is punctured for exactly this reason
(`Nonlinear.mem_erase_Iic_iff` is the fidelity twin recording that
`(Finset.Iic alpha).erase 0` **is** the tex's `{beta : 0 /= beta <= alpha}`).

## Deferred tasks

**`lem:P08-S` itself is not proved.** `abs_Sout_le` and `abs_Sin_le` -- the sum over the punctured
`Finset.Iic alpha` with the weights `binom(alpha,beta) Sigma^{(|beta|)} (1 + |alpha-beta|)` resp.
`(1 + |alpha|)`, and the `eq:P08-vaLg` split of `T_{pi_beta} B(v^{alpha-beta} Lg)` -- are declared
nowhere. Tracked by the register entry `MATH-P08-slices4to11`, which retains items 73-75. This
module is `partial` for that reason as much as for its one `partial` row: it is the analytic content
of `lem:P08-S` with the combinatorial assembly still owed.
