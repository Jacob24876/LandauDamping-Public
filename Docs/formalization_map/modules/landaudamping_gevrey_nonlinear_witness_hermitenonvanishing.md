---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/HermiteNonvanishing.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.HermiteNonvanishing
namespace: LandauDamping.Nonlinear
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - gaussian
  - hermite
  - regularizer
---

# P08 Stage C slice S13c -- the `S^in` coefficient does not vanish

`witness_nondegenerate` proves ten of its eleven clauses by the calculus of
`Witness/Nonvanishing.lean`: at the isolated mode `2 l0` every factor is nowhere zero, a nonzero
constant, affine in the frequency, or the velocity monomial `v^gamma`, and
`exists_ne_zero_of_perturb` puts them all on one point. **`TinB beta gamma` is the one object that
route does not reach**, and this module is what reaches it.

## Main definitions

- `onesFreq` -- the all-ones frequency direction, the line the two Gaussian factors are separated along.

## Main theorems

- `natDegree_hermiteP_le`, `coeff_hermiteP_self`, `hermiteP_ne_zero` -- **`h_n` is a nonzero polynomial, by the explicit leading coefficient `2^n`**.
- `finite_setOf_eval_affine_eq_zero` -- a nonzero polynomial has finitely many roots on a nondegenerate line.
- `eventually_notMem_of_finite` -- the punctured line eventually avoids a finite set.
- `onesFreq_apply` -- the direction's coordinates.
- `eventually_hermitePoly_line_ne_zero` -- `H_beta` is eventually nonzero along the punctured all-ones line.
- `eventually_sepsDerivSymbol_line_ne_zero` -- **`d^beta_eta sigma_eps(k, .)` is eventually nonzero along that line**.
- `toVel_witUu_ne_zero`, `exists_toSchwartz_witUu_ne_zero` -- `u_gamma = v^gamma f_eps(t)` is nonzero, read on the velocity side.
- `exists_toSchwartz_witTin_ne_zero` -- the two frequency-side factors are simultaneously nonzero.
- `witTinB_elt_ne_zero` -- **`B T_{d^beta sigma_eps} u_gamma != 0`: the `S^in` term of `eq:P08-decomp` has content**.

## Mathematical role

**Why the ten-clause route does not reach this one.** `T_{d^beta sigma_eps} u_gamma` carries **two**
frequency-side factors with unknown zero sets -- `d^beta_eta sigma_eps(k,eta)` against
`d^gamma_eta` of the base Gaussian. The velocity-side reading that handles every other `v^gamma`
in the slice does not survive, because `sepsSymbol` is a Fourier-side multiplier and multiplication
by it is a convolution on the velocity side. `exists_ne_zero_of_perturb` needs one factor nonzero
*at a point* and the other nonzero *along a line through it*, so one of the two has to be
controlled on a line.

**Which one, and what controls it.** The factor that can be controlled is `d^beta_eta sigma_eps`,
and slice 3b already computed it in closed form:
`GaussianSymbol.euclidCoordDerivFamily_sepsSymbol`
(`Base/FieldTrace/FiberSobolev/SymbolDeriv/SigmaDeriv.lean`, `eq:P08-sigma-chain`) says

`d^beta_eta sigma_eps(k,eta) = (-1)^{|beta|} eps^{|beta|} e^{-eps^2(1+|k|^2)} H_beta(eps eta) e^{-|eps eta|^2}`,

with `H_beta(y) = prod_j h_{beta_j}(y_j)` the product form of
`Base/FieldTrace/FiberSobolev/SymbolDeriv/Hermite.lean`.
Every factor but `H_beta` is a nonvanishing exponential or a power of `eps`, so the whole question
is whether the **polynomial** `h_n` vanishes. It does not: `h_{n+1} = 2X h_n - h_n'` gives
`natDegree <= n` and `coeff n = 2^n`, so `h_n != 0` by an explicit coefficient. Restricted to the
line `r -> a + r eps` with `eps != 0` each factor is then a nonzero polynomial in `r`, and the
finite union of root sets is avoided on a punctured neighbourhood of `0`.

**No density statement, no root counting in `d` variables, and no bridge to Mathlib's
`Polynomial.hermite`** appears anywhere in the argument.

**Where `eps != 0` is spent, and that it is necessary.** At `eps = 0` the symbol `sigma_eps` is
identically `1`, so `d^beta_eta sigma_eps = 0` for every `beta != 0` and the `S^in` coefficient is
genuinely zero -- the clause is false there, not merely unproved. It is the same hypothesis
`witSepsLg_elt_ne_witLg_elt` spends, and **`witnessMainData` does not carry it**.

**Strictly stronger than the clause it serves.** `witTinB_elt_ne_zero` holds at **every** `beta`
and `gamma`, `beta = 0` included, at every mode of the profile set and every multi-index; the
restriction to `(Iic alpha).erase 0` in `witness_nondegenerate` is `calSin`'s index set, not a
limitation of the proof.

## Downstream users

`Witness.lean`'s `witness_nondegenerate`, whose eleventh and last clause this is.

## Compatibility notes

**`natDegree_hermiteP_le`, `coeff_hermiteP_self` and `hermiteP_ne_zero` are stated in
`LandauDamping.Nonlinear` rather than beside `hermiteP` itself**, which since 2026-08-10 is
`Hermite.hermiteP` in `Base/FieldTrace/FiberSobolev/SymbolDeriv/Hermite.lean`
(`PROM-P08-sigmaderiv`). That module is about the *bounds* `kappa_beta` of `eq:P08-Sigma` and sits
under the whole P08 tree, while the degree of `h_n` is used by nothing but this nondegeneracy.
Moving them beside the definition later is a file move **plus** a namespace rename to `Hermite`,
not a file move alone; nothing outside this file cites them.

**The register's filed closure route for `MATH-P08-witness-Sin-nondegenerate` was wrong on a
measurable point and is corrected here.** That entry says the Hermite module carries
`hermiteP` and `hermitePoly` but "**no** identity tying them to `CoordSobolev.euclidCoordDerivFamily`
or to `CylinderFourier.etaDerivMulti`", and prices supplying that identity at 400-700 lines in the
`CylinderFourier`/`Polynomial` layer. The identity exists and has since slice 3b:
`Hermite.euclidCoordDerivFamily_gaussian` (`SymbolDeriv/GaussianDeriv.lean`) and
`GaussianSymbol.euclidCoordDerivFamily_sepsSymbol` (`SymbolDeriv/SigmaDeriv.lean`). What was
actually missing was `h_n != 0`,
about forty lines. The entry also asked for a *density* statement; nothing here proves one, because
a line suffices.

**Nothing in `Witness/Nonvanishing.lean` or `Witness/ProfileDeriv.lean` changed** when this module
landed: `exists_ne_zero_of_perturb` and `eventually_ne_nhdsNE` are consumed here exactly as they
stand. *(Both have since moved: on 2026-08-09 the `PROM-P08-base` batch promoted them, unchanged
and under the same names, to `AnalysisBase/HarmonicAnalysis/GaussProfileNonvanishing.lean` and
`AnalysisBase/HarmonicAnalysis/GaussProfileDeriv.lean`. The sentence above described their
promotion status as still owed; it is delivered, and this module's call sites did not change.)*

## Deferred tasks

None. The one clause this module exists for is proved, and it is the clause that closed
`MATH-P08-witness-Sin-nondegenerate` and `MATH-P08-decomp-nonvacuity`.
