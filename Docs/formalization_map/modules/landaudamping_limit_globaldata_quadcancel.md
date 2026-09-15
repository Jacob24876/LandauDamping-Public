---
module_path: LandauDamping/Limit/GlobalData/QuadCancel.lean
import_path: LandauDamping.Limit.GlobalData.QuadCancel
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - p22
  - global-data
  - cancellation
  - licence
  - gevrey
---

# `LandauDamping/Limit/GlobalData/QuadCancel.lean`

P22 **Layer E part 3** — `Limit.ShearCancelLicence` discharged at the regularized field.

## Main theorems

- `mixedBracket_mul_norm_gevreyMul` — one power of the mixed bracket is one Sobolev order.
- `exists_norm_shearPairingIntegrand_exp_le` — the `(k, ℓ)`-integrand's stretched-exponential
  majorant, with the `ℓ`-dependence exactly the field row `Σ_j‖Ê(ℓ)_j‖`.
- `lintegral_enorm_shearPairingIntegrand_ne_top` — the fibre mass of one integrand is finite.
- `integrable_shearPairingIntegrand_of_gevBound` — that integrand is Bochner-integrable.
- `shearCancelLicence_of_gevBound` — **all nine fields** of `Limit.ShearCancelLicence`, at
  `Limit.fieldCoeff ε W c t` and a datum with an every-radius Gevrey envelope at `P.s`.

## Mathematical role

P21's Bβ5 (`Limit.re_inner_symbolB_shear_eq_re_inner_comm`) is the exact cancellation `eq:P08-decomp`
runs on, and it carries nine analytic hypotheses bundled as `Limit.ShearCancelLicence`. Until this
module its **only** inhabitant was a vanishing field coefficient
(`Limit.shearCancelLicence_of_field_eq_zero`); here eight of the nine are proved at a genuinely
nonzero field, and the ninth (`hconj`) is a pre-existing registered licence.

The mechanisms, field by field: `h1`, `h2` are `Π_ε`'s finite mode support; `hmeas` is
`Limit.aestronglyMeasurable_shearPairingIntegrand`; `hint` and `hIA` are finite mode support plus
the fibre majorant below; `habs` is that majorant **factorized** as
`(field row at ℓ)·(fibre integral at k)`, so `Summable.mul_of_nonneg` applies on the product;
`hIC` and `hSC` are the landed `Limit.exists_norm_gevreyMul_mul_commCoeff_exp_le` and
`Limit.summable_norm_integral_comm_pairing`.

The one estimate proved here is

    ‖conj(𝖡ĝ(k,η))·Σ_j Ê(ℓ)_j p_j(k,η) 𝖡ĝ(k−ℓ,η−tℓ)‖
      ≤ (Σ_j‖Ê(ℓ)_j‖)·C·e^{−λ'⟨k,η⟩^{P.s}} ,

the `(k, ℓ)`-integrand majorized in the **outer** frequency alone. The streaming symbol's `⟨k,η⟩` is
absorbed by raising the outer carrier's Sobolev order by one, and the *shifted* carrier is bounded
by its own constant. That is far too lossy for `eq:P08-main` — it discards every region gain — and
exactly right here.

## Downstream users

`Limit/GlobalData/QuadForcing.lean` (`Limit.RegQuadLicence`'s `hCancel` field).

## Compatibility notes

- **`hconj` is the only hypothesis, and it is not new.** It is `MATH-P08-Wreal` /
  `MATH-P08-conjsym-open`, supplied one level up by `Limit.fieldCoeff_conj`
  (`Limit/Existence/Barrier/Cancellation.lean`) from the potential's reflection symmetry and the
  datum's. Do **not** file it again.
- **`hIC` needed a hoist inside a landed file.** `Limit.summable_norm_integral_comm_pairing`
  computed its pointwise product bound inline; `Limit.exists_norm_gevreyMul_mul_commCoeff_exp_le`
  is that block extracted, with the landed theorem's statement unchanged and its proof re-pointed at
  the extraction. The alternative was a second copy of sixty lines.
- **`hρ` and `γ_W ≥ 0` enter only through `hIC`/`hSC`**, i.e. through the two landed lemmas; the
  seven fields proved from finite mode support need neither.
- **No sign condition on `t`.**
- **R2 Stage B retyped the datum hypothesis** of `exists_norm_shearPairingIntegrand_exp_le` and
  `shearCancelLicence_of_gevBound` from `GevBound lam' P.sstar G g` to
  `Limit.GevBoundEveryRadius P.s g`, and dropped the now-unused `lam'`, `G` and `hlam'` arguments
  of the latter entirely. The workhorse the old shape fed
  (`Limit.exists_sobolevGevreyWeight_gevBound_exp_le`) is **false** at `P.sstar = P.s`
  (`MATH-MAIN-same-exponent`); the replacement is
  `Limit/GlobalData/ModulusSameExponent.lean`. The only caller,
  `Limit.regQuadLicence_of_gevBound`'s `hCancel`, feeds an `S_ε`-regularized `Limit.sepsMoment`,
  which has an every-radius envelope by `Limit.gevBoundEveryRadius_sepsMoment` -- so the retype
  cost the call site nothing. The two integrand helpers moved from `P.sstar` to `P.s` with them.
  The margin is now the full `λ'` rather than `λ'/4`, `λ'` being a free parameter of the
  statement rather than a radius read off the datum; `shearCancelLicence_of_gevBound` runs it at
  `λ' := 1`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **No `alignment:` rows.** `lem:P08-drift`'s row sits on
  `landaudamping_limit_forcing_commutator.md`, where the identity is stated; this module discharges
  its hypotheses and formalizes no displayed statement of its own.
- **`HYG-axioms-audit-hard-cap`** — not added to `Meta/AxiomsAudit.lean`.
