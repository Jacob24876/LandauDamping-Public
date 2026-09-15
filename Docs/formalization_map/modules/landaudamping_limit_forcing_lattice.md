---
module_path: LandauDamping/Limit/Forcing/Lattice.lean
import_path: LandauDamping.Limit.Forcing.Lattice
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: lem:P08-fielddens
    declaration: sum_norm_bareFieldCoeff_le
    status: partial
    divergence: "The label's field-to-density conversion, summed over components and stated with
      the `<l>`-decay kept rather than absorbed. The label reads `<Z> ||E_eps(t,l)|| <= sqrt 2 C_W
      <t> ||rho_eps(t,l)||`, i.e. it spends the potential's decay against `<Z> <= sqrt 2 <t><l>`
      immediately; this declaration keeps the decay explicit as
      `sum_j ||E(t,l)_j|| <= d C_W 2^(gamma/2) <l>^(-gamma) ||rho(t,l)||`, because the two
      consumers below need it at two different `<Z>`-powers. Three recorded differences: the sum
      over components costs a factor `d` the label's vector form does not show; the punctured-
      lattice comparison `|l|^(-gamma) <= 2^(gamma/2) <l>^(-gamma)` is carried explicitly; and the
      density is `Limit.bareTrace`, not `J_eps`-regularized (`DEC-P21-trace-regularizer`)."
  - label: lem:P08-Zlower
    declaration: mixedBracket_onLine_rpow_neg_le_split
    status: proved
  - label: eq:P08-field2
    declaration: latticeFactorL1_le
    status: partial
    divergence: "The label's `l^2`-with-`<l>^p`-weight bound on the field row, read on the
      coefficient carrier and delivered as an `l^1` mass rather than a weighted `l^2` norm: the
      Cauchy-Schwarz against `<l>^(-q)` that the label performs at its use site is performed here,
      so the conclusion is `sum'_l L_1(l) <= d C_W 2^(gamma/2) S_q <t>^(q - sigma + 1) R(t)`
      rather than `|| <l>^q H ||_{l^2} <= sqrt 2 C_W <t>^(1 + p - sigma) ||A rho_eps||`. The
      exponent is now the label's own: `1 + p - sigma` at `p = q` is `q - sigma + 1`, because
      `Limit.traceRof` is at the label's Sobolev order `sigma`. P21 landed it one power more
      decaying, at the `B` order; the repair costs that power downstream --
      `Limit.sum_comm_pairing_symbolB_le`'s time decay drops from `⟨t⟩^{2−(σ+1−q)}` to
      `⟨t⟩^{2−(σ−q)}`, one power less, in exchange for the density factor being the source's own
      `𝖠`-weighted norm rather than the `𝖡`-weighted one (`DEC-P22-density-order`). The mode sum on
      the right is punctured, as `Rho_eps`'s is; the constant `d C_W 2^(gamma/2) S_q` is this
      packet's."
  - label: eq:P08-field3
    declaration: latticeFactorL2_le
    status: partial
    divergence: "The label's `theta = 1` case at `p = sigma + 1`, i.e. `lem:P08-fielddens`'s second
      display `B(t,Z)|E_eps(t,l)| <= sqrt 2 C_W <t> |A rho_eps(t,l)|` summed in `l^2`, and stated
      as a plain `l^2` mass rather than a `<l>^p`-weighted one. At this order the density weight's
      surplus is exhausted, so no `<t>`-decay is available and the conclusion grows like `<t>`:
      `(sum'_l L_(sigma+1)(l)^2)^(1/2) <= d C_W 2^(gamma/2) <t> R(t)`, which is the label's
      `<t>^(p - sigma)` at `p = sigma + 1`. The polynomial order is now `sigma + 1` rather than
      P21's `sigma + 2`, because `Limit.traceRof` moved to Sobolev order `sigma` and Region I was
      re-derived along the source's own route (`lem:P08-T2`) so that the leftover lattice factor
      stays `<l>^(1 - gamma_W)`; at `sigma + 2` against an order-`sigma` density it would be
      `<l>^(2 - gamma_W)` and would need `gamma_W >= 2`, excluding Coulomb. The mode sum on the
      right is punctured; the constant is this packet's, and the declaration consumes
      `gamma_W >= 1` -- the only statement in the packet that does."
tags:
  - landau-damping
  - p21
  - p08
  - lattice-sum
  - gevrey
  - coefficient-carrier
  - forcing
  - time-decay
---

# `LandauDamping/Limit/Forcing/Lattice.lean`

P21 Part B, branch (beta): the two lattice sums that convert a commutator majorant's **pure lattice
factor** into the Gevrey-weighted density norm `Limit.traceRof`, and the single place in the packet
where the time decay `GlobalData09.forcingPre` demands is produced.

## Main definitions

- `latticeFieldConst` — the field-to-density constant `d C_W 2^(gamma/2)`.
- `latticeFactor` — the lattice factor `L_r(l) = W_(r,lam(t),s)(l, t.l) * sum_j ||E(t,l)_j||`.
- `densityWeighted` — the summand of `Limit.traceRof`, `W_(sigma,lam(t),s)(l, t.l) ||rho(t,l)||`,
  at `eq:P09-Rfun`'s own Sobolev order.

## Main theorems

- `latticeFieldConst_nonneg`, `latticeFactor_nonneg`, `densityWeighted_nonneg` — positivity.
- `streamNormA_bareTrace_eq` — `Limit.traceRof` IS the punctured `l^2` norm of `densityWeighted`,
  by `rfl`.
- `summable_of_summable_ne_zero`, `tsum_eq_tsum_ne_zero`, `latticeFactor_zero` — passing between
  the full and the punctured lattice, free because `bareFieldCoeff_zero` kills the `l = 0` term.
- `sum_norm_bareFieldCoeff_le` — `lem:P08-fielddens`, summed over components.
- `mixedBracket_onLine_le_jbr_mul_latticeBracket` — `<l,tl> <= <t><l>`, the growth Region I pays.
- `mixedBracket_onLine_rpow_neg_le_split` — `lem:P08-Zlower`'s surplus split
  `<l,tl>^(-sigma) <= <l>^(-q) <t>^(q-sigma)`, **the sole source of the `<t>^(-kappa)` refund**.
- `qOrder_le_sigma`, `qOrder_add_one_le_sigma`, `four_le_kappa` — `q <= sigma`, `q <= sigma - 1`
  and `4 <= sigma - q`, from the parameter hierarchy alone; the last is `GlobalData09.hkap`.
- `sobolevGevreyWeight_order_shift` — the weight's polynomial order moves, the Gevrey factor stays.
- `latticeFactorL1_le` — the `l^1` mass of `L_1`, WITH the time decay.
- `latticeFactorL2_le` — the `l^2` mass of `L_(sigma+1)`, at the cost of one growing `<t>`.

## Mathematical role

`GlobalData09.forcingPre` asks for the dissipation term at `C_flat lam(t) <t>^(2-kappa)` with
`kappa >= 4`, i.e. with genuine **decay in `t`**, while every factor in the estimate grows. The
decay is the source's own refund (`rem:P08-two-t`) and it has exactly one mechanism: the density
norm carries `<l,tl>^sigma` of polynomial weight, the Region-II lattice factor spends one power and
lattice summability spends `<l>^q` with `q = floor(d/2)+1`, and the **surplus**
`kappa = sigma - q` converts to time decay because `<l,tl> >= <t>` off the zero mode. The zero mode
needs no excluding on the left: `Limit.bareFieldCoeff_zero` makes its summand vanish, which is the
only reason `lem:P08-Zlower` — **false at `l = 0`** — may be applied termwise, and which also makes
the punctured density norm on the right free (`tsum_eq_tsum_ne_zero`).

The asymmetry between the two conclusions is the whole reason the assembly must keep the two
frequency regions apart. At `r = 1` the surplus survives and the estimate decays; at `r = sigma+1`
it is exhausted and the estimate grows. A region-free majorant is forced to the larger `r`, and
with it `forcingPre`'s dissipation coefficient becomes unattainable **at any constant** — this is
measured, not conjectured, and it is why `Limit.norm_commCoeff_symbolB_lattice_term_le_dichotomy`
is not used downstream.

## Compatibility notes

- **`gamma_W >= 1` is consumed here and only here** (`latticeFactorL2_le`): the leftover lattice
  factor after extracting the density weight is `<l>^(1-gamma_W)`, bounded by `1` exactly when
  `gamma_W >= 1`, which is `ass:P08-W`. `latticeFactorL1_le` holds at `gamma_W >= 0`. This is what
  forced Region I to be re-derived along the source's own route when the density order dropped to
  `sigma`: a lattice factor of order `sigma + 2` would leave `<l>^(2-gamma_W)`.
- **The exponents are the source's own numbers.** `kappa = sigma - q` is `rem:P08-two-t`'s, and the
  refund exponent `q - sigma + 1` is `eq:P08-field2`'s `1 + p - sigma` at `p = q`. P21 had one more
  power of decay because it measured the density at the `B` order; that is where GATE P22-A's cost
  is paid, and the `latticeFactorL1_le` row states it verbatim.
- **The density-side mode sum is punctured, matching `Rho_eps`.** Free, by
  `bareFieldCoeff_zero`; `summable_of_summable_ne_zero` and `tsum_eq_tsum_ne_zero` do the passing.
  This retires `DEC-P21-zero-mode`'s Lean-side obligation.
- **Both statements export their summability.** `latticeFactorL1_le` and `latticeFactorL2_le`
  conclude a conjunction `Summable ... ∧ bound`, because the consumer needs the summability to move
  the sum across `ENNReal.ofReal` and re-proving it would duplicate the whole termwise argument.
- **No file outside `Limit/Forcing/` was edited.** `Limit/BareField.lean`,
  `Limit/FieldUniform.lean`, `Gevrey/Nonlinear/Regions.lean` and `Gevrey/Nonlinear/Constants.lean`
  are consumed as they stand.

## Page status

`production`. `hrho` (square-summability of the weighted density family, off the zero mode) is the
standing finiteness of `Limit.traceRof` — without it `punctStreamNormA` is Mathlib's junk value `0`
and the inequality would be false rather than vacuous — and `hW`/`hgam` are `ass:P08-W`. No
hypothesis is undischargeable: the constructed solution supplies `hrho` through
`ClosureGlobalHi`'s finiteness clause, and every parameter side condition (`q <= sigma - 1`,
`0 <= sigma`, `0 < s <= 1`) is derived from `LDParameters`.

## Downstream users

`Limit/Forcing/Assembly.lean` (`eq:P08-main` on the coefficient carrier), through
`Limit/Forcing/Region.lean`'s three-piece majorant.

## Deferred tasks

- None outstanding for this module. The punctured-lattice restatement that
  `DEC-P21-zero-mode` and `LBL-P07-F4` owed is **carried out** here, and it cost nothing exactly as
  predicted: the zero-mode summand of every lattice factor is identically `0`
  (`bareFieldCoeff_zero`), so the full-lattice and punctured sums coincide and only the *statement*
  changed. `LBL-P07-F4`'s remaining scope is the tex-side half (P01's index set), untouched.
