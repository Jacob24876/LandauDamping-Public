---
module_path: LandauDamping/Limit/DatumBridge/Datum.lean
import_path: LandauDamping.Limit.DatumBridge.Datum
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
alignment:
  - label: thm:MV
    declaration: PhysicalInitialDatum
    status: partial
    divergence: >-
      The source's displayed datum functional is
      `ε = ∑_{|α| ≤ m}‖e^{λ₁⟨∇_{x,v}⟩^{s}}(v^α h_in)‖_{L²_{x,v}}`; `PhysicalInitialDatum` reads it
      through the transform of the literal `h_in` and differs in exactly three recorded ways. (i)
      The weight carries a Sobolev factor `⟨k,η⟩^{r}` with `2d + 2 ≤ r`, where the source's carries
      none — the same sharp weight the repository already measures the datum at downstream
      (`Limit.SmallData` / `Density.gevreyNormSharp`), owned by `MATH-R11-smalldata-sharp-weight`,
      and here it is what buys the `S3` bundle's `L¹` clause with no radius spent. (ii) The
      hypothesis is asked at every velocity-moment order rather than at the source's `|α| ≤ m`,
      forced by `Limit.MomentData`'s untruncated fields (GATE P20b-B,
      `DEC-P20b-data-allorder`). (iii) The moment sum is read per lattice mode, which is *weaker*
      than the source's lattice-summed display and is proved so by
      `physicalDatumModeSum_le_physicalDatumGevreySum` — whose own `hsummable` hypothesis is the
      finiteness the source's display asserts, and is where the `tsum` junk-value guard on
      `physicalDatumGevreySum` is asked for. The identification of the functional with
      the source's `ε` is through Parseval, and with this repository's normalizations it leaves
      **no constant at all**: `physCompetitorFamily u α k η` is the mass-one torus coefficient of
      the unnormalized velocity transform of `v^α u`, so the lattice-summed velocity integral of
      its square is exactly the `L²(Q_d × ℝ^d)` norm of `v^α u`. The Parseval step itself is a
      reading rather than a Lean theorem, exactly as on the equilibrium side
      (`Limit.physicalMomentSum`); were a constant present it would be absorbed by the free
      budget `Ein` and would change no class of data covered. The periodicity field `hper` is the source's own — its `h_in` is
      a function on the torus times velocity space — and is what makes the bridge's initial-trace
      reading (`Limit.profileReconstruction_physCompetitorFamily_zero_eq`) the literal `h_in`
      rather than a periodization of it.
  - label: thm:MV
    declaration: physicalDatumGevreySum
    status: partial
    divergence: >-
      This is the source's displayed datum functional read on the coefficient carrier through
      Parseval, at the weight order `r`; the source's own display is the case `r = 0`, and the
      Parseval step itself is the standing convention by which this repository states a
      physical-space `L²` hypothesis on the Fourier side (compare `Limit.physicalMomentSum` for
      the equilibrium).
tags:
  - datum-bridge
  - gevrey
  - envelope
---

# The datum bridge, Layer C — the datum hypothesis, and the two envelopes it produces

## Main definitions

- `datumEmbedOrder`, `datumSupOrder` — the two order constants: the embedding runs at `r − (d+1)`
  and at Sobolev order `q = d + 1`.
- `physicalDatumModeSum`, `physicalDatumGevreySum` — the source's displayed datum functional, per
  lattice mode and summed over the lattice.
- `PhysicalInitialDatum` — the datum hypothesis itself: the source's smoothness and periodicity
  binder plus its displayed Gevrey `L²` bound.
- `physDatumConst` — the amplitude of both envelopes.

## Main theorems

- `d_lt_two_datumSupOrder`, `envOrder_le_datumEmbedOrder`, `datumEmbedOrder_nonneg`, `datumEmbedOrder_add`, `datumEmbedOrder_le`, `d_lt_two_slack` — the order arithmetic.
- `sobolevGevreyWeight_mono_order`, `integrable_sq_weight_of_le`, `sqrt_integral_sq_weight_mono` —
  the weight and its `L²` data are monotone in the Sobolev order.
- `physicalDatumModeSum_nonneg`, `physicalDatumModeSum_le_physicalDatumGevreySum` — the per-mode
  reading is weaker than the source's display.
- `physDatumConst_nonneg`, `physDatumConst_mono` — the constant's positivity and monotonicity.
- `continuous_momentFibre`, `isVelocityMomentFamily`, `contDiff_fibre`, `physDatumConst_nonneg'` — `PhysicalInitialDatum`'s regularity conclusions and its budget's positivity.
- `momentShift` — **the moment-shifted datum is again an admissible datum**.
- `weightedSup_le` — the single application of the Layer A engine.
- `gevBound` — `GevData`'s datum envelope, at every multi-index.
- `envBound` — `MomentData`'s datum envelope, at every multi-index.

## Mathematical role

The embedding is run **once**, at the Gevrey parameters `(λ₁, s)` and the reduced Sobolev order
`datumEmbedOrder d r = r − (d+1)`; `Limit.exp_le_sobolevGevreyWeight` and
`Limit.rpow_le_sobolevGevreyWeight` then read the Gevrey and polynomial envelopes off the same
pointwise bound. Higher moments are handled by `Limit.physCompetitorFamily_velMoment`, which makes the
`β`-th moment of the datum's family the zeroth moment of the family of `v^β·h_in`; the price is
that the budget is read `d + 1` moment orders higher, which is `lem:P11-sup`'s own Sobolev
threshold `d < 2(d+1)`.

## Downstream users

`LandauDamping/Limit/DatumBridge/Classes.lean`.
