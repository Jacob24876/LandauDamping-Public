---
module_path: LandauDamping/Gevrey/Background/Equilibrium.lean
import_path: LandauDamping.Gevrey.Background.Equilibrium
namespace: LandauDamping.Background
dependency_layer: Asymptotics
status: production
source: p07-energy-linear-background
alignment:
  - label: eq:P07-identity
    declaration: phiOf
    status: partial
    divergence: only the definition of the velocity-weighted profile displayed inside
      `eq:P07-identity`, and it is built from an abstract derivative family standing for the
      multi-index derivatives of the transform of `f0` (gate G2-a) rather than from `f0` itself; the
      identity of `eq:P07-identity` is in `Gevrey/Background/Identity.lean`.
  - label: eq:P07-Theta-alpha
    declaration: ThetaAlpha
    status: proved
    divergence: two-layer definition -- the honest measure-theoretic square is `thetaAlphaSq` and
      the real quantity is its square root, which is zero when the integral diverges; downstream
      hypotheses are therefore stated on the square, where finiteness is carried rather than
      silently assumed.
  - label: eq:P07-Theta0
    declaration: ThetaZero
    status: proved
    divergence: two-layer definition, as for the previous row; the maximum over multi-indices is a
      `Finset.sup'` over the finite index set, nonempty because it contains the zero multi-index.
  - label: lem:P07-Phi
    declaration: norm_phi_le
    status: partial
    divergence: display `eq:P07-Phi-bound` only, with the sum taken over all coordinates rather
      than the source's restriction to coordinates where the multi-index is positive; the omitted
      terms carry the factor zero, so the two sums are the same real number. The closing bound on
      the Gevrey quantity is in `Equilibrium/Bounds.lean`.
tags:
  - landau-damping
  - gevrey
  - equilibrium
  - multi-index
  - leibniz
  - asymptotics
---

# P07 slice 4 -- the equilibrium side

`ass:P07-f0`, `eq:P07-Theta0`, `eq:P07-Theta-alpha` and the pointwise half of `lem:P07-Phi`.

## Main definitions

- `phiOf` -- the velocity-weighted profile of `eq:P07-identity`, built componentwise by the two-term Leibniz formula `eq:P07-leibniz`. The second term is automatically absent where the multi-index vanishes, since its coefficient is a cast.
- `thetaAlphaSq`, `ThetaAlpha` -- `eq:P07-Theta-alpha`, in its measure-theoretic and real layers. The integrand is written with the residual weight of `eq:P07-split`, so it is literally what the velocity integral of `eq:P07-step3` produces.
- `thetaZeroSq`, `ThetaZero` -- `eq:P07-Theta0`, likewise, with the exponent two orders above the previous one: correction (C3) of the source, consistent with `eq:P07-Phi-bound`.

## Main theorems

- `mixedBracket_zero_eq_jbr` -- the Japanese bracket on a velocity frequency **is** the mixed bracket at zero lattice frequency. The bridge that makes `eq:P07-split`'s residual factor literally the source's.
- `sobolevGevreyWeight_zero_sq` -- the display identity for the square of that residual weight.
- `phiOf_apply`, `ThetaAlpha_nonneg`, `ThetaZero_nonneg`, `sqrt_thetaZeroSq_le_ThetaZero` -- unfolding and bookkeeping.
- `norm_euclidean_le_sum_norm` -- the ell-2 norm is below the ell-1 norm.
- `sum_abs_le_sqrt_dim_mul_norm` -- the Cauchy-Schwarz step of `lem:P07-Phi`.
- `norm_phi_le` -- **`eq:P07-Phi-bound`**, the pointwise bound.

## Mathematical role

The whole equilibrium input to `C_star` enters through these two Gevrey quantities: the factor
`sqrt d + m` is created by `lem:P07-Phi` and `Theta^0` is `ass:P07-f0`(F0b) itself.

## Downstream users

`Gevrey/Background/Equilibrium/Bounds.lean`, `Gevrey/Background/Estimate.lean` (item 17, through
`thetaAlphaSq`), `Gevrey/Background/Identity.lean`.

## Compatibility notes

**Gate G2-a.** `ass:P07-f0`(F0b) is a hypothesis about the multi-index derivatives of the transform
of `f0`. It is carried as an abstract derivative family, exactly as `Ener_eps`/`Rho_eps` take their
coefficient families abstractly, and the profile is *built* from it by `eq:P07-leibniz`. That
decoupling is what keeps this slice independent of the Fourier convention question and of the
integrability-versus-Schwartz hypothesis of `lem:P07-calculus`(ii). The theorem `eq:P07-leibniz`
itself is `LandauDamping.Base.CoordSobolev.Leibniz`.

**Two layers, and why.** The real quantities are square roots of `toReal` of Lebesgue integrals, so
they are **junk (zero) at infinity**. An inequality between the real versions alone is *satisfied
vacuously* whenever the left integral diverges, and every consumer would be unsound. Hence the
measure-theoretic layer, on which the downstream hypotheses are stated.

## Deferred tasks

- **`MATH-P07-F2`.** `ass:P07-f0`(F0b) must be assumed, not derived. P00 states the equilibrium
  bound with the velocity weight *inside* the Gevrey multiplier; P07 consumes finiteness of a
  Gevrey norm with the weight *outside*, and no lemma in either repo commutes the two, in either
  direction, with or without a constant. The nearest candidate, `noCommutatorBridge`, is named for
  *avoiding* exactly this interchange. `ThetaZero_le_of_pointwise_gevrey` in `Equilibrium/Bounds`
  is the checkable sufficient condition the source supplies instead, and it is the non-vacuity
  witness for (F0b).
- **`MATH-P07-normseam`.** The optional `hg` link of gate G2-a -- identifying the abstract family
  with iterated coordinate derivatives -- is not stated, because `iteratedCoordDerivX` lives on the
  sup-normed carrier while this module lives on the ell-2 one.
- **`MATH-P07-maxwellian`.** `ex:P07-maxwellian` is not formalized.

No `sorry`/`admit`/`axiom`.
