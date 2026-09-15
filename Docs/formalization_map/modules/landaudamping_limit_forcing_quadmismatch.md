---
module_path: LandauDamping/Limit/Forcing/QuadMismatch.lean
import_path: LandauDamping.Limit.Forcing.QuadMismatch
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-leibniz
    declaration: symbMul_shearDot_dtMoment_eq
    status: partial
    divergence: "The label's Leibniz split with the mismatch factor `c . pi_gamma` slid into each
      piece's multiplier, at `Limit.dtMoment`'s `+` sign convention rather than the display's `-`
      (see `Limit/Forcing/QuadDecomp.lean`), and under the two summability licences the source's
      standing `L^2`/Schwartz hypotheses supply without stating."
  - label: eq:P08-Sout
    declaration: abs_re_pairing_Sout_le
    status: partial
    divergence: "The label's estimate on the coefficient carrier, with `eq:P08-M`'s constant `P`
      spelled as `shearPieceConst . latticeFieldConst . S_q` (the `sqrt 2` unspent;
      `latticeFieldConst` carries the component sum and punctured-lattice comparison the source's
      vector notation hides), the `Limit.dtMoment` sign convention, and the standing licences of
      `Limit.QuadEstLicence` and `Limit.RegQuadLicence`. The left-hand side is a modulus of a REAL
      PART where the label's is a modulus of the complex pairing; that shape is forced by the exact
      cancellation this chain runs on -- see `landaudamping_limit_forcing_quadmain.md`'s
      `eq:P08-main` row. The weight
      `Sum_(0!=gamma<=alpha) C(alpha,gamma) Sigma^(|gamma|) (1 + |alpha-gamma|)` is the label's
      own."
  - label: eq:P08-Sin
    declaration: abs_re_pairing_Sin_le
    status: partial
    divergence: "As the `eq:P08-Sout` row, with weight
      `Sum_(0!=gamma<=alpha) C(alpha,gamma) Sigma^(|gamma|) (1 + |alpha|)`. The mismatch symbol
      starts in slot ONE here, so `Limit.coeffPairing_gevreyMul_symbMul_symm` moves it to slot two
      first and the constant arrives conjugated, which is the label's own `conj(i^|beta|)`."
tags:
  - landau-damping
  - p22
  - p08
  - mismatch
  - error-terms
  - forcing
  - coefficient-carrier
---

# `LandauDamping/Limit/Forcing/QuadMismatch.lean`

P22 moment-cancellation Layer D, part 4: `eq:P08-Sin` and `eq:P08-Sout`, both from one estimate.

## Main definitions

None; this module states only theorems.

## Main theorems

- `mul_row_le`, `mul_nx_le`, `gevreyNormB_le_gammaEner` — the per-row arithmetic.
- `symbMul_shearDot_dtMoment_eq` — the `1 + d` Leibniz split with the mismatch factor slid into
  each piece's multiplier.
- `abs_re_pairing_symbShear_le` — the estimate both families reduce to.
- `abs_re_pairing_Sout_le`, `abs_re_pairing_Sin_le` — `eq:P08-Sout` and `eq:P08-Sin`.

## Mathematical role

After the slot move has put the mismatch constant and symbol into the second slot (`S^in`; in
`S^out` they are there already), both families are `<B x, B (c . pi_gamma . Sh'_beta)>` with
`x = a_(alpha-gamma)`, `beta = alpha` for `S^in` and `x = a_alpha`, `beta = alpha-gamma` for
`S^out`. `abs_re_pairing_symbShear_le` proves that once: the `1 + d` Leibniz split, the factor
`c . pi_gamma` slid into each piece's multiplier, and `Limit.abs_re_shearMul_pairing_le` applied
`1 + d` times.

The transport piece's multiplier bound is `||c|| Sigma^(|gamma|) <t>` -- the mismatch symbol paying
for the streaming symbol's growth (`eq:P08-symbol-pays`), **available only at `gamma != 0`** --
which multiplied by `lem:P08-T0`'s own `<t>` gives `<t>^2`. The `d` drop pieces have constant
multipliers of size `||c|| Sigma^(|gamma|) beta_j` and one `<t>`, padded by `<t> <= <t>^2`. The
total weight is `||c|| Sigma^(|gamma|) (1 + |beta|)`, the source's own.

## Compatibility notes

- **At `gamma = 0` the transport bound is FALSE.** The left side grows like `<k,eta>`, and the
  `gamma = 0` row is exactly the one `lem:P08-drift`(ii) eats. The hypothesis `gamma != 0` is
  therefore not a convenience; it is the architecture of `prop:P08-decomp`.
- **Both families are proved from ONE lemma**, which is why the two `partial` rows differ only in
  their weight and in whether the slot move was needed.

## Page status

`production`. Zero `sorry`, zero custom axioms. The hypotheses are the two licence bundles
(`Limit.QuadEstLicence`, `Limit.RegQuadLicence`), `ass:P08-W`'s decay, and `gamma != 0` /
`|beta| <= floor(m)`, all of which are the layer's standing assumptions.

## Downstream users

`Limit/Forcing/QuadMain.lean`: `eq:P08-step3err` adds the three families and collapses their
weights to `Omega_m`.

## Deferred tasks

None.
