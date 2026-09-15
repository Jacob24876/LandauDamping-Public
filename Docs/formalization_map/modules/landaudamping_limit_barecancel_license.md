---
module_path: LandauDamping/Limit/BareCancel/License.lean
import_path: LandauDamping.Limit.BareCancel.License
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - uniqueness
  - shear
  - integrability
  - measurability
---

# `Limit.CancelLicense`, derived at the unregularized field

## Main theorems

- `envBound_flat_of_decaying` — the decaying envelope contains the flat one at order `q`, which is what the summability slots `h1`/`h2` consume.
- `shearPairingIntegrand_latticeDominated`, `commPairingTerm_latticeDominated` — the two majorants of `Limit/BareCancel/Majorant.lean`, reassociated into the shape `Limit/BareCancel/Dominated.lean` consumes.
- `norm_shearPairing_le_bare` — the `(k,ℓ)`-term of the pairing, majorized in a product-separated form, which is what `habs`'s product lattice needs.
- `cancelLicense_of_envBound` — **`MATH-P15a-uniqueness-assembly` residual (a), the `CancelLicense` half**: all nine analytic slots of `eq:P15a-exact-cancel` at the bare field, from `ℓ¹` lattice mass, fibrewise measurability, and a decaying pointwise envelope.

## Mathematical role

`Limit.cancelLicense_reg` (`Limit/Existence/Barrier/Energy.lean`) discharges all nine slots at the
*regularized* field, and the register entry records precisely why that proof does not transfer: it
spends `Π_ε`'s finite mode support (which makes four of the slots finite sums) and the Gaussian
symbol `σ_ε` (which supplies the decay the `η`-integral and the `k`-sum need).
`Limit.bareFieldCoeff` has neither.

This module discharges all nine at the bare field, from three hypotheses and nothing else: the
field's finite `ℓ¹` lattice mass (the landed `Limit.UnregClass.summable_bareFieldCoeff`, i.e. class
data), a.e.-strongly measurable velocity fibres of the datum (class data), and the decaying
pointwise envelope `⟨k,η⟩^{2q + 1 + 2ρ}·‖ĝ(k,η)‖ ≤ S` with `d < ρ`.

Nothing here is regularized, Gevrey, exponential or solution-specific; every hypothesis is a
statement about one coefficient field, so the licence is available for *whichever* member of a
compared pair — or for their difference — it is asked of. That symmetry is the point: in
`Limit.hkm_uniqueness_pointwise` only one of the two compared solutions can be the `ε` limit, and
every slot reads either the other solution's field or the difference of the two.

## Compatibility notes

**The one cost, computed rather than guessed.** `Limit.UnregClass` supplies a pointwise envelope at
order `q₀` and no better (`Limit.UnregClass.envBound_moment`), because the Sobolev sup trace spends
`d + 1` orders of the class's `L²` datum and that datum sits at `p_mid = q₀ + d + 1`. At `q := q₀`
the hypothesis asks for order `2q₀ + 1 + 2ρ` with `ρ > d`, and since an envelope at order `p` costs
an `L²` datum at order `p + d + 1`, the class's `hL2` would have to move from `q₀ + d + 1` to more
than `2q₀ + 3d + 2`. That is a class-parameter enlargement, not a new estimate; it is carried as a
visible hypothesis by `Limit/EpsilonLimit/HkmClass/PairCancel.lean` rather than performed as an edit
to a landed structure.

## Interval and regime

Every real `t`, with no sign condition and no horizon; every `d`; every Sobolev order `q ≥ 0`;
every `ρ` above the threshold `d`. The constant `S` and the row masses are bound outside every
quantifier over `k`, `ℓ`, `η`, `j`.

## Downstream users

`Limit/EpsilonLimit/HkmClass/PairCancel.lean`.

## Deferred tasks

* **The envelope hypothesis is not discharged here**, by design: this module states the licence at
  the order it actually needs. The class-order enlargement that supplies it is measured on
  `Limit.UnregClassAtOrder` and recorded on `MATH-P15a-uniqueness-assembly`.
* **Residual (b) is untouched.** `Limit.unreg_cauchy_stability`'s `henergy` slot needs an integrable
  dominating function for the frequency-wise energy derivative, which also requires an envelope of
  the *right-hand side* `Limit.unregDiffRhs` — a shear, whose envelope needs a weighted `ℓ¹` mode
  sum of the field rather than the flat one used here.
