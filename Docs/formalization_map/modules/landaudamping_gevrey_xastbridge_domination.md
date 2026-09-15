---
module_path: LandauDamping/Gevrey/XastBridge/Domination.lean
import_path: LandauDamping.Gevrey.XastBridge.Domination
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p14-global-bootstrap-closure
alignment:
  - label: lem:P14-Xast-domination
    declaration: xastDomConst
    status: partial
    divergence: the tex's `C_br(α) = Ξ_M^μ·2^{|α|}·Ξ_br` is replaced by the constant the landed
      Leibniz lemma produces, which carries `iicCard d q` and
      `√(card (multiIndexLeDeg d q))` in place of the tex's sharper `2^{|α|}`; flag F4
      disclaims sharpness.
  - label: lem:P14-Xast-domination
    declaration: gevreyNormB_le_xastMoments
    status: partial
    divergence: the constant is `xastDomConst`'s, and the statement is the tex's
      one-directional domination only, uniform in `t` -- never an equivalence of norms
      (flag F1). Three hypotheses are added relative to the source, none of them
      mathematics the source owes: `hname` names `a α` as the `α`-th coordinate derivative
      of `μ^{-1}·(μ ĥ_k)` (the source's Leibniz step, which cannot be a definition because
      `v^α h` need not be in `L²`); `hmeas` is per-`k` a.e. measurability of the moment
      fibres, needed because a lower Lebesgue integral is superadditive, not subadditive,
      without it; and `hfin` is the junk-value guard `toReal ⊤ = 0`, which the blueprint
      asked for in the weaker `Integrable` spelling that does not in fact bound the
      lattice sum.
  - label: lem:P14-Xast-domination
    declaration: gevreyNormB_le_xastNorm
    status: partial
    divergence: `hF` is the `MeasureSpace UnitAddCircle` instance-diamond bridge
      (`MATH-torus-instance`), carried as a real-number equation exactly as
      `CarrierDomination.xast_normSq_le_Ener_eps_sq` already carries it; it becomes
      `fun _ _ => rfl` once the instance paths are unified and owes no mathematics.
      This statement also inherits `gevreyNormB_le_xastMoments`' added `hname` and `hmeas`
      (its `hfin` is discharged here, from `parseval_mixed`).
tags:
  - bootstrap-quantities
  - carrier
  - gevrey
  - xast
  - domination
  - plancherel
  - landau-damping
---

# `lem:P14-Xast-domination` — the bootstrap weight is dominated by the `X_*` norm

The converse of `LandauDamping.Gevrey.CarrierDomination`. There the bootstrap energy dominates
the carrier norm; here `gevreyNormB P t (a α)` — the bootstrap weight applied to the `α`-th
velocity moment — is dominated by `‖x‖_{X_*}`, with a constant **independent of `t`**. That
`t`-uniformity is the point: it is what makes the bootstrap quantities finite on `X_*` data
along the whole time interval.

## The four steps, each with a landed engine

1. **Leibniz against `μ⁻¹`.** `FieldTrace.norm_iteratedCoordDerivX_weightMul_le` at
   `Ψ := μ⁻¹ = sobolevGevreyWeight 0 (−r_*) s_*`. This is where blueprint item 18's
   `psiSup`-generalization is spent: the rate is **negative**, and the landed lemma accepts it
   only because `rem:P14-sign` dropped `0 ≤ μ`.
2. **The bridge.** Multiply by `𝖡(t,k,η) ≥ 0` and apply `symbolB_mul_muInv_le`; the `t`-dependence
   disappears into `bridgeConst`.
3. **Chebyshev.** `sq_sum_le_card_mul_sum_sq`, at the cost of the `√(card)` in `xastDomConst`.
4. **`∑'_k`, `∫⁻_η`, `toReal`, `√`.** The `γ`-sum commutes out of the fibre integral
   (`lintegral_finset_sum'`, then `ENNReal.tsum_mul_left` and `Summable.tsum_finsetSum`), and each
   `∑'_k ∫ ‖b γ‖²` is one nonnegative summand of the `X_*` square.

Step 4 is the `k`-summed analogue of
`FieldTrace.sqrt_integral_norm_iteratedCoordDerivX_sq_le`, rewritten in the `ℝ≥0∞`/
`weightedCoeffSq` spelling rather than the Bochner one.

## `μ⁻¹` needs no new declaration

`CylinderFourier.sobolevGevreyWeight_inv` already proves
`(sobolevGevreyWeight σ λ s)⁻¹ = sobolevGevreyWeight (−σ) (−λ) s`, so the `μ⁻¹` of `cor:P14-mu-deriv`
is the landed weight at `(0, −r_*, s_*)` with `neg_zero` between the two spellings. Nothing here
re-derives it.

## The carrier side, and `MATH-torus-instance`

`gevreyNormB_le_xastNorm` takes the cylinder-side moment family `F` with
`hF : ‖A_γ x‖ = ‖F γ‖`, an equation between **real numbers** — `CarrierDomination.lean`'s idiom,
copied rather than reinvented, because `RegularizedVP.Aalpha`'s codomain and `CylinderL2 d d`
differ by a `MeasureSpace UnitAddCircle` instance argument and a term identity does not typecheck.
The Gevrey multiplier is never built as an operator, so `DEC-7`/`D-5` stay untouched.

## Main definitions

- `xastDomConst` — `(iicCard d q · 2^q · symbolDerivConst q (−r_*) s_* 0) · Ξ_br · √(card)`, the
  constant this formalization's engines produce for the tex's `C_br(α)`.

## Main theorems

- `xastDomConst_pos` — positivity of the constant; inherits `bridgeConst_pos`'s `0 < sstar`.
- `gevreyNormB_le_xastMoments` — **coefficient side**: `gevreyNormB P t (a α)` is at most
  `xastDomConst` times `√(∑_{|γ| ≤ q} 𝓜(b γ))`, uniformly in `t ≥ 0` and `|α| ≤ q`.
- `gevreyNormB_le_xastNorm` — **carrier side**: the same bound against `‖x‖_{X_*}`, for
  `q ≤ M`.
- `gevreyNormB_le_xastNorm_of_carrier` — **`P16a` item 8b**: the same, with the instance-diamond
  hypothesis gone. The moment family is `fun γ => coeffFieldOf (Aalpha d M γ x)`, at which both
  bridging inputs `hF` and `hbF` are `fun _ _ => rfl`; before `P16a` item 1 that instantiation did
  not typecheck at all. The genuine naming/regularity content (`hvel`, `hsm`, `hname`, `hmeas`) is
  untouched.

## Downstream users

`LandauDamping.enerModulus_of_xast_curve` (`Gevrey/GlobalClosure/EnerModulus.lean`), which is the
live consumer: it turns an `X_*`-continuous dominating curve into `LandauDamping.EnerModulus`, the
modulus-of-continuity field of `GlobalDataEner`. Any consumer that needs a bootstrap quantity to be
finite on `X_*` data also lands here.

⚠ **Re-pointed 2026-08-22 (P19 Layer A).** The consumer used to be `GlobalDataEner.hdiff`, a
*field* of the headline's input bundle. That field is gone: reading
`continuousOn_gevreyNormB_curve`'s proof showed the `X_*` triple was consumed at exactly one place
to build one `Tendsto`, so the bundle now carries that `Tendsto` directly and the `X_*` form is a
landed *sufficient condition* for it. This module is therefore off the critical path but **not**
orphaned — register entries `DEC-P19-ener-modulus` and `MATH-P16-smoothing-xast`.

## Compatibility notes

- **`hfin` replaces the blueprint's `hL2`.** The blueprint asked for
  `∀ γ ∈ multiIndexLeDeg d q, ∀ k, Integrable (fun ξ => ‖b γ k ξ‖ ^ 2)`. That bounds each fibre
  integral but *not* the lattice sum `∑'_k`, so it does not make the right-hand side finite and
  does not close the junk-value gap it was introduced to close. The landed hypothesis is the
  finiteness that is actually needed, `weightedCoeffSq 1 (mixedCoeffUncurry (b γ)) ≠ ⊤`, in the
  `≠ ⊤` idiom `CarrierDomination.norm_sq_le_gevreyNormB_sq` already uses — and it is
  *discharged*, not carried, on the carrier side.
- **`hmeas` is an added hypothesis with no blueprint counterpart.** Step 4 pulls a finite sum out
  of a lower Lebesgue integral. `∫⁻` is a supremum over simple functions below the integrand and
  is therefore **superadditive**; `∫⁻ (∑ f) ≤ ∑ ∫⁻ f` is false without measurability, as
  `AnalysisBase`'s own `Weighted/CoeffSq.lean` docstring records. Per-`k`, `volume`-a.e.-in-`η`
  is the weakest shape that discharges it and is what a genuine `L²` moment family supplies.
- **`hname` is blueprint risk 2's own fallback.** The `IsVelocityMomentFamily` predicate names the
  moment family of the *weighted* field `b`, which is what the Leibniz engine's `hvel` consumes;
  `a` is the moment family of the un-weighted one, so its naming equation is different and is
  carried separately. The `i^{|α|}` is explicit and costs nothing (`‖i^{|α|}‖ = 1`).
- `b γ` is curried (`MixedCoeffField d d`) and `a α` is not (`CoeffIndex d d → ℂ`);
  `FieldTrace.mixedCoeffUncurry` is the bridge, and `hbF : ∀ γ, b γ = coeffFieldOf (F γ)` is
  stated curried for that reason.

## Deferred tasks

- No `sorry`/`admit`/`axiom`; clean under both `check_scratch.py` and `lake build`.
- **Unify the `MeasureSpace UnitAddCircle` instance path** (`MATH-torus-instance`), after which
  `hF` is `fun _ _ => rfl` and `gevreyNormB_le_xastNorm` loses a hypothesis. Same task as the one
  `CarrierDomination.lean` records; neither module can do it alone.
- **Discharge `hmeas` on the carrier side** — register entry `DEBT-P14-xastdom-hmeas`. It is
  derivable there: `coeffFieldOf (F γ)` is an `Lp` class over `coeffMeasure = count ⊗ volume`, and
  `AEStronglyMeasurable.prod_mk_left` plus "a counting-measure null set is empty" gives the
  per-`k` slice. It is carried rather than discharged only because that product-measure slicing
  API was not on this packet's critical path; the sibling `hfin` *is* discharged here, from
  `parseval_mixed`, which is the pattern to copy.
- The tex's sharper `2^{|α|}` is not recovered; flag F4 disclaims it and no consumer reads the
  value of `xastDomConst`.
