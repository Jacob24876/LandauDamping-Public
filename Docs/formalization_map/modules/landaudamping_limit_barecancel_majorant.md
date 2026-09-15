---
module_path: LandauDamping/Limit/BareCancel/Majorant.lean
import_path: LandauDamping.Limit.BareCancel.Majorant
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - uniqueness
  - shear
  - streaming
  - pointwise-bound
---

# The pointwise majorant of the exact-cancellation integrands, unregularized

## Main definitions

- `shearRowMass` — the `ℓ¹` row mass `Λ(ℓ) = Σ_j ‖E(ℓ)_j‖` of a field at one lattice site.
- `cancelMajorantConst` — the constant `C(t,S) = 2(1+|t|)S²` of the pointwise majorant.

## Main theorems

- `shearRowMass_nonneg`, `summable_shearRowMass` — positivity of the row mass, and its summability from componentwise `ℓ¹` mass.
- `cancelMajorantConst_nonneg` — the constant's positivity lemma.
- `envelope_descent` — **the only way the envelope is ever used**: `⟨k,η⟩^{σ}‖ĝ‖ ≤ S⟨k,η⟩^{τ}` whenever `σ − p ≤ τ`.
- `norm_sobolevMulCoeff` — the Sobolev-rescaled field's norm, unfolded.
- `norm_sobolevMulCoeff_le` — the flat bound the **shifted** copy is read with.
- `norm_shearPairingIntegrand_le_bare` — the majorant of the top-order pairing integrand: `Λ(ℓ)·C(t,S)·⟨k,η⟩^{−2ρ}`.
- `norm_commTerm_le_bare` — the **same** majorant for one `ℓ`-term of the commutator pairing.

## Mathematical role

`Limit.cancelLicense_reg` discharges all nine analytic slots of `eq:P15a-exact-cancel` at the
*regularized* field, and `MATH-P15a-uniqueness-assembly` records why that proof does not transfer:
it spends `Π_ε`'s finite mode support and the Gaussian symbol `σ_ε`, which supplies the decay
`⟨k,η⟩^{−2(d+1)}` the `η`-integral and the `k`-sum need. `Limit.bareFieldCoeff` has neither.

What replaces the Gaussian here is not a substitute symbol but a stronger hypothesis on the datum,
and it is the only thing this module asks for:

    ⟨k, η⟩^{2q + 1 + 2ρ} · ‖ĝ(k, η)‖  ≤  S ,        d < ρ .

Reading the integrand's factors from the right: the shifted copy spends `q` (bounded outright, no
decay asked, which keeps the estimate free of any relation between `k` and `ℓ`); the streaming
symbol spends `1`, at the **outer** frequency, so it is a constant of the lattice sum; the
commutator weight spends a further `q`, crudely, by `|A − B| ≤ A + B ≤ 2A`; the outer copy spends
`q`, and what is left over is the decay `⟨k,η⟩^{−2ρ}`. Total spent `2q + 1`.

**Both integrands therefore carry the same majorant**, which is why every one of the seven open
slots of `Limit.CancelLicense` is one integration or one summation of a single inequality.

## Compatibility notes

No cancellation is used in the commutator bound and none is needed for integrability: the crude
`|A − B| ≤ 2A` is what fixes the exponent of the hypothesis at `2q + 1 + 2ρ` rather than
`q + 1 + 2ρ`. Sharpening it with `lem:P15a-commutator` would lower the exponent but is not needed
for any licence.

The `(1 + |t|)` factor inside `cancelMajorantConst` is `Limit.norm_dtSymbol_le`'s own disclosed
departure from the source (planner finding M1), inherited verbatim.

## Interval and regime

Every real `t` with no sign condition and no horizon, every `d`, every Sobolev order `q ≥ 0`, every
`ρ ≥ 0` (the threshold `d < ρ` is read by the consumers, not here), every lattice mode, every
velocity frequency, every field `E`. The constant `C(t,S)` is bound outside every quantifier over
`k`, `ℓ`, `η`, `j`.

## Downstream users

`Limit/BareCancel/Dominated.lean`, `Limit/BareCancel/License.lean`.
