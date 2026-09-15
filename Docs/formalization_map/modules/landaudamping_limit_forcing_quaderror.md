---
module_path: LandauDamping/Limit/Forcing/QuadError.lean
import_path: LandauDamping.Limit.Forcing.QuadError
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-Sindef
    declaration: coeffPairing_gevreyMul_symbMul_symm
    status: partial
    divergence: "Not the label's definition of `S^in_alpha`, but the single move that produces
      its constant -- a complex scalar and a real symbol crossing the pairing together, the scalar
      arriving CONJUGATED. THE SIGN CONVENTION, stated once and cross-referenced: `Limit.sepsMomentTerm` (`Limit/Smoothing/Term.lean`) carries `(-i)^|gamma|` where `eq:P08-vSeps` carries `i^|beta|`, because this project's velocity-moment normalization is the opposite Fourier convention (`c_alpha = (-1)^|alpha| (v^alpha h)^`). So the conjugated constant this move produces is `conj((-i)^|gamma|) = i^|gamma|`, which sits where the label writes `conj(i^|beta|) = (-i)^|beta|` -- the two are NOT the same complex number, they are the same term once the flip is applied consistently on both sides. The landed constants are correct; the flip is recorded here because it was previously described as an equality and it is not one.
      Stated at an arbitrary constant, an arbitrary real multiplier and an arbitrary pair of
      fields; the label's `alpha`, `beta` and `sigma_eps` do not occur."
  - label: eq:P08-symbol-pays
    declaration: norm_symbMul_dtSymbol_le
    status: partial
    divergence: "The label is `|d^beta_eta sigma_eps| . |eta - t k| <= Sigma^(|beta|) <t>`, landed
      in THIS repository as
      `Nonlinear.abs_euclidCoordDerivFamily_sepsSymbol_mul_norm_sub_smul_le`
      (`Gevrey/Nonlinear/SymbolPays.lean`) -- it is NOT in `AnalysisBase`, which has no twin of
      it; this declaration is
      its CONSUMPTION against the streaming symbol `Nonlinear.dtSymbol`, whose norm is one
      coordinate of `eta - t k` and hence below that norm, with an extra complex constant carried
      through. The hypothesis `gamma != 0` is the label's own and is what makes the bound true."
  - label: eq:P08-V
    declaration: abs_re_pairing_V_le
    status: partial
    divergence: "The label's estimate on the coefficient carrier, at `Limit.dtMoment`'s `+` sign
      convention rather than the display's `-` (see `Limit/Forcing/QuadDecomp.lean`), with
      `eq:P08-M`'s constant `P` spelled as `shearPieceConst . latticeFieldConst . S_q` (three
      carrier-side factors, the `sqrt 2` unspent and `latticeFieldConst` carrying the component sum
      and punctured-lattice comparison the source's vector notation hides), and under the standing
      analytic licences of `Limit.QuadEstLicence`. TWO FURTHER DIFFERENCES the earlier text omitted.
      (a) The time weight is `<t>^2` where the label's `eq:P08-V` carries `<t>^1`: the `V` row has
      no streaming symbol and so only one power of its own, and the padding `<t> <= <t>^2` is spent
      here so that all three error families share one exponent before `eq:P08-step3err` adds them.
      That is a weakening of the constant, in the direction the assembly needs. (b) The left-hand
      side is `|Re Sum_j <.,.>|` where the label's is `|V_alpha|`, the modulus of the complex
      pairing; the real-part shape is forced by the exact cancellation this chain runs on and is
      what the consumer needs. See `landaudamping_limit_forcing_quadmain.md`'s `eq:P08-main` row."
tags:
  - landau-damping
  - p22
  - p08
  - error-terms
  - forcing
  - coefficient-carrier
---

# `LandauDamping/Limit/Forcing/QuadError.lean`

P22 moment-cancellation Layer D, part 3: the slot moves, the multiplier bounds, the estimate
licence bundle, and `eq:P08-V`.

## Main definitions

- `ShearPairAbs` — `Limit.abs_re_shearMul_pairing_le`'s `habs` slot at one shape, named so the
  bundle carries one line per row.
- `QuadEstLicence` — the analytic licences of the three error estimates (the *estimate* half of
  GATE P22-D; the *identity* half is `Limit.RegQuadLicence`).

## Main theorems

- `coeffPairing_gevreyMul_const_mul_right` — a scalar leaves the second slot unconjugated.
- `coeffPairing_gevreyMul_symbMul_symm` — a complex scalar and a real symbol change slots
  together, the scalar arriving conjugated.
- `constSymbMul_shearMulCoeff`, `sepsMomentTerm_eq_constSymbMul` — the mismatch factor slides into
  `Limit.shearMulCoeff`'s own multiplier slot.
- `norm_dtSymbol_le_shift`, `norm_symbMul_dtSymbol_le`, `norm_symbMul_drop_le` — the multiplier bounds.
- `norm_sepsMomentConst`, `norm_conj_sepsMomentConst` — the mismatch constant's norm, `C(alpha,gamma)`, before and after conjugation.
- `gevreyNormB_le_enerFun`, `jbr_le_jbr_sq` — a single moment below `E(t)`, and the time padding.
- `gevreyNormB_sepsMoment_le_of_licence`, `weightedCoeffSq_sepsMoment_ne_top_of_licence`, `aestronglyMeasurable_sepsMoment_of_licence` — items A5/A6 and fibre measurability, read off the bundle.
- `mul_seven_le_of_le` — the one product comparison, isolated.
- `abs_re_pairing_V_le` — `eq:P08-V`.

## Mathematical role

`eq:P08-decomp` leaves three error families, and the blueprint's table shows that all five shapes
that occur are the **same** pairing at a bounded outer multiplier, which Layer B priced once. This
module performs the substitutions for the first of them and supplies the algebra the other two
need.

The single most important fact here is `constSymbMul_shearMulCoeff`: it is why item B1 evaluates
`mu` at the **outer** frequency. `eq:P08-Sindef` and `eq:P08-Soutdef` put the mismatch symbol
`pi_gamma` there, and it has to reach `mu` for `eq:P08-symbol-pays` to be spendable against the
streaming symbol.

## Compatibility notes

- **The constant is moved WITH the symbol, never extracted first.** Extracting it separately
  (`Limit.coeffPairing_gevreyMul_const_mul_left`) multiplies the pairing by a unimodular complex
  number, and `|Re(u z)| <= |Re z|` is FALSE for `|u| = 1`; the estimate would then have to leave
  the `|Re .|` shape that `Limit.abs_re_shearMul_pairing_le` is stated in. Items C1 and C2 remain
  separate declarations and are still the statement of where each factor lives.
- **`gamma != 0` is load-bearing in `norm_symbMul_dtSymbol_le`.** At `gamma = 0` the bound is false
  -- the left side grows like `<k,eta>` -- and the `gamma = 0` row is exactly the one the exact
  cancellation eats. That is the whole architecture of `prop:P08-decomp`.
- **`QuadEstLicence`'s `hfin`/`hmeas` are stated at the DATA family only**; the smoothed family
  inherits both, through items A5 and `Limit.aestronglyMeasurable_sepsMoment_fibre`.

## Page status

`production`. Zero `sorry`, zero custom axioms. The three slot-move theorems and the multiplier
bounds are unconditional; `abs_re_pairing_V_le`'s hypotheses are `ass:P08-W` and ONE standing
licence bundle, `Limit.QuadEstLicence` (`Limit.RegQuadLicence` enters only at the assembly, in
`Limit/Forcing/QuadMain.lean`)
and `ass:P08-W`, the same class as everywhere else in this layer.

## Downstream users

`Limit/Forcing/QuadMismatch.lean` (the other two families) and `Limit/Forcing/QuadMain.lean`
(`eq:P08-step3err` and `eq:P08-main`).

## Deferred tasks

None.
