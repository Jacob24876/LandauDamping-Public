---
module_path: LandauDamping/Limit/Existence/EnvelopeLipschitz.lean
import_path: LandauDamping.Limit.Existence.EnvelopeLipschitz
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:P00-lin-lip
    declaration: envBound_regBg_sub
    status: partial
    divergence: "The linear half of the Lipschitz estimate in the pointwise envelope on the
      coefficient carrier, not in `X_*`, and at the multi-index `alpha = 0` (the equilibrium factor
      is `(grad_v f^0)_0`). The constant is the ball estimate's own, because the term is linear in
      the datum."
  - label: eq:P00-quad-lip
    declaration: envBound_regQuad_sub
    status: partial
    divergence: "The bilinear half of the Lipschitz estimate in the pointwise envelope on the
      coefficient carrier, not in `X_*`. Same shape as the label — the constant is proportional to
      the sum of the two data's envelopes, i.e. a Lipschitz bound on a ball rather than a global
      one."
tags:
  - landau-damping
  - p20
  - reg-profile
  - existence-theory
  - envelope
---

# `LandauDamping/Limit/Existence/EnvelopeLipschitz.lean`

P20 Layer C: the **difference (Lipschitz) form** of the envelope closure table. P18 landed the ball
estimate for `eq:reg-profile`'s vector field and **no** difference form; this is it, and it is the
contraction's engine.

## Where the linearity comes from, and what it costs

The vector field is bilinear in the datum, once through the field `F_eps[c]` and once through the
sheared family, so every difference splits by the two-term telescope
`E.u - E'.u' = E.(u-u') + (E-E').u'`. That is an identity between **finite** sums, because `Pi_eps`
supports both fields on the same finite mode set, so **no summability hypothesis appears anywhere in
this module** — contrast `Limit/Profile/Algebra.lean`'s five-term telescopes, which carry one
`Summable` hypothesis per summand.

The one genuine analytic input is linearity of the field in its datum: `F_eps` factors through
`J_eps`, a Bochner integral, and `int(f-g) = int f - int g` needs both integrands integrable.
`integrable_heat_mul_fibre_of_envBound` supplies that from the **envelope plus fibrewise
measurability**, which is what an envelope-only class has;
the landed `FieldTrace.Jeps_sub` and `Limit.fieldCoeff_sub_fun` instead require
`FieldTrace.MixedCoeffL2`.

## Main theorems

- `integrable_heat_mul_fibre_of_envBound` — the heat-convolution integrand is integrable, dominated
  by `S . Theta_eps(eta - .)`.
- `Jeps_sub_of_envBound` — `J_eps` is additive on envelope-bounded, fibrewise measurable data.
- `fieldCoeff_sub_of_envBound` — the regularized field is additive in its datum, pointwise in the
  mode and component.
- `norm_fieldCoeff_sub_le_of_envBound` — the difference of two regularized fields is bounded by the
  difference's envelope, with the same `eps`-free, `t`-free constant `C_W`.
- `shearDot_bilinear_telescope_of_support` — the two-term bilinear telescope, on a common finite
  mode support. No summability hypothesis.
- `envBound_regBg_sub` — the background term is Lipschitz in the datum, with the same constant as
  the ball estimate (it is linear).
- `envBound_regQuad_sub` — the quadratic term is Lipschitz **on a ball**, with the two-term bilinear
  constant.

## Mathematical role

Together with `Limit/Existence/Rhs.lean` this is the whole Lipschitz half of the contraction. The
constant is proportional to the two data's envelopes, which is what makes the local existence time
depend on the ball radius.

## Downstream users

`Limit/Existence/Rhs.lean`, and through it the Picard iteration.

## Compatibility notes

- The measurability hypotheses are fibrewise (`AEStronglyMeasurable (c k) volume`), which is what
  `Limit.RegIterZero.hfib` supplies for free from continuity. No product-measure hypothesis on
  `coeffMeasure` appears.

## Deferred tasks

None of its own.
