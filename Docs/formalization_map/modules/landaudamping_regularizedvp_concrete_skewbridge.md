---
module_path: LandauDamping/RegularizedVP/Concrete/SkewBridge.lean
import_path: LandauDamping.RegularizedVP.Concrete.SkewBridge
namespace: RegularizedVP
dependency_layer: Kinetic
status: partial
source: p00b-xast-continuation
alignment:
  - label: lem:P00B-skew-cancellation
    declaration: skewBridge_of_lift
    status: partial
    divergence: >
      The per-time skew-bridge datum, constructed rather than assumed, but **from
      hypotheses**: six of `L2SkewBridgeData`'s twelve fields are derived here
      (`hu_per`, `hF_smooth`, `hdivfree`, `hIBP`, `htransport`, `hL2_eq`) and the rest
      are carried by the input structure `QuadraticSkewLift`. The carried ones are a
      smooth `2π`-periodic representative of `S_ε A₀ f(t)` together with the descent of
      its shifted derivative against the field (nothing in either repository supplies
      one -- `MATH-P16-seps-smooth-lift`), real-valuedness of the field
      (`MATH-P08-Wreal`, `MATH-P08-conjsym-open`), and the integrability package of
      `ShiftedDivIBPIntegrable`. The source proves the cancellation outright; this
      reduces it to those inputs. Also `0 < d` is required, where the source's argument
      is dimension-free, because `fundamentalDomain d P` is empty at `d = 0`.
  - label: eq:P00-continuation
    declaration: regularizedVP_quadratic_gwp_of_lift
    source: p00-reg-vp-gwp
    status: partial
    divergence: >
      The P00 GWP headline for the quadratic equation with the twelve-field per-time
      bridge structure replaced by the analytic inputs of `QuadraticSkewLift` -- a
      strictly weaker and much more concrete hypothesis, but still a hypothesis, so the
      headline is conditional. Budget `M = 0`, the inclusion `physRep`, and `0 < d`, all
      inherited from `Concrete/Quadratic.lean` and from the construction above. The
      additive form of the bound is the one `mr4_continuation_global` derives, not the
      source's `sup_{0≤t≤T}` display.
tags:
  - regularized-vp
  - skew-cancellation
  - quadratic-term
  - box-lift
  - integration-by-parts
  - landau-damping
---

# The skew bridge for the quadratic bundle

Register entry `MATH-P16-seps-smooth-lift`. This module builds a term of
`L2SkewBridgeData (2π) (quadraticBundle …) f t` — the per-time datum `mr4_L2_ceiling` needs — from
the analytic inputs the packet genuinely cannot supply, and thereby closes the **second**
obstruction that entry records while leaving the first one open and named.

## Main definitions

- `transportField` — the free-transport pullback of a real field on the position space,
  `F(z,v) = E(z + t·v)`. This is the shape `hdivfree` is discharged in.
- `QuadraticSkewLift` — **the input structure**: a smooth `2π`-periodic representative of the
  smoothed physical state, a real representative of the field, and the descent of their product
  onto the carrier. Every field is a statement about `f t` alone, so the same datum serves every
  quadratic bundle over the same field data.
- `skewBridge_of_lift` — **the bridge datum**, from those inputs.

## Main theorems

- `zPeriodicLift_of_isBoxLift` — a box lift is automatically `2π`-periodic in the position block;
  periodicity is a property of the cover `boxToTorus` and of nothing else.
- `transportField_apply`, `transportField_zero_snd` — the pullback unfolded, and its value at zero
  velocity, which is how the real field is recovered from the transported one.
- `contDiff_of_re_slice` — a real field recovered as the real part of a `PhaseSupW` field at a
  fixed velocity is `C^∞`. Stated over an arbitrary `PhaseSupW` element so that the heavy
  `FepsTotal` term never enters the smoothness argument's elaboration.
- `physicalOf_zero_neg_SepsXast` — `A₀(−S_ε x) = S_ε^{phys}(A₀(−x))`, the equation `hL2_eq` needs,
  with the sign of `L₂` and the two `map_neg`s spelled out.
- `Efield_eq`, `contDiff_Efield`, `contDiff_transportField` — the real field is the real part of
  the bundle's field at `v = 0`, hence `C^∞`, hence so is its pullback. (These and the five below
  live in the `QuadraticSkewLift` namespace.)
- `shiftedDivergence_eq_zero` — **`hdivfree`**, from
  `Nonlinear.shiftedDivergence_realTransport_eq_zero` (`lem:P08-annih`).
- `zPeriodicLift_u` — **`hu_per`**.
- `transportField_periodic` — the field's periodicity transported to the pullback, which is
  `shiftedDivIBP_of_integrable`'s `hFper`.
- `shiftedDivIBP` — **`hIBP`**, by `Concrete/IBP.lean`.
- `liftL2Transport` — **`htransport`**, by
  `Nonlinear.Witness.liftL2Transport_of_isBoxLift`.
- `regularizedVP_quadratic_gwp_of_lift` — the quadratic headline over the analytic inputs.

## The obstruction that is closed here

`MATH-P16-seps-smooth-lift`'s restatement found that `L2SkewBridgeData` is **unsatisfiable** for
any bundle whose `physRep` is not an isometric identification, and that the reason is a genuine
non-commutation rather than a missing lemma. Writing `m(D)⁻¹ := physRep`: `hf_rep` pins the lift to
`S_ε m(D)⁻¹ (f t)`, while `hL2_eq`'s left-hand side is `m(D)⁻¹ S_ε (𝓕 · 𝒟ₜ S_ε (f t))`; a Fourier
multiplier commutes with `S_ε` and with `𝒟ₜ` but not with multiplication by the field `𝓕`, a
function of `(z,v)`. Routing the freedom through `descend` moves the same obstruction into
`htransport`.

Gate `G3` has since been reverted to branch **(P-A)**: `physRep = physicalOf` is the plain
inclusion `A₀` (`DEC-7`, reopened). At `M = 0` that inclusion is norm-preserving and coincides with
`xastZeroIso`, so the only fact `hL2_eq` needs about it is the intertwining
`A₀ ∘ S_ε = S_ε^{phys} ∘ A₀` — an identity, not an approximation. The triple
`hf_rep`/`hL2_eq`/`htransport` is therefore coherent, and `skewBridge_of_lift` constructs it.

## What is assumed, clause by clause

Each carried field is exactly a clause of what stays open:

- `u`, `hu_smooth`, `hu_box`, `hf_rep` — a smooth `2π`-periodic representative of `S_ε A₀ (f t)`
  descending onto it. Nothing in either repository supplies one: `SepsXast`/`SepsPhysCLM` are
  bounded multipliers on `L²` and every statement about them is at the level of a.e. classes. This
  is the obstruction the entry was **originally** filed for.
- `Efield`, `hE_field`, `hE_per` — the field is real-valued. `fieldCoeff_conjSymmetric`
  (`Gevrey/Nonlinear/Cancellation/Realness.lean`) is the coefficient-level conjugate symmetry, but
  no lemma carries it through `inverseFourierSeries` to realness of `field`; that is
  `MATH-P08-Wreal` with `MATH-P08-conjsym-open`, both open and both named by the blueprint as live
  prerequisites of this layer. `hE_per` is a separate field only because `fourierMode_periodic` was
  deliberately **not ported** into `Base/FieldTrace/Field.lean` (its own docstring records the
  omission); given it, `hE_per` would follow from `field_eq_finsum`.
- `hskew_box`, `hskew_rep` — the pointwise product of the lift's shifted derivative with the field
  descends onto the carrier product. Again a statement about `u`, so part of the same residual.
- `hint`, `hdecay` — the integrability package of `ShiftedDivIBPIntegrable`, and the `v`-boundary
  flux. `Concrete/IBP.lean` retired `VDecayFlux` as a *necessary* input for the `v`-half, but the
  structure still carries the field.

## A sign, recorded rather than smoothed over

`L₂ = −S_ε(𝓕 · 𝒟ₜ S_ε f)` carries a minus sign that `hL2_eq` does not, so the structure's `F` is
**minus** the bundle's field: `hE_field` says
`((transportField Efield t z v j : ℝ) : ℂ) = −(Feps … .toFun z v j)`. Nothing is lost — `hdivfree`
and `hIBP` are invariant under `F ↦ −F`, and `l2_skew_cancellation`'s conclusion is a vanishing
real part — but the reading "`F` is the field" is off by a sign in the landed interface, and that is
worth knowing before someone tries to instantiate `F := 𝓕`.

## Compatibility notes

- Repeats `Concrete/Smoothing.lean`'s `attribute [-instance] SetLike.GradeZero.inst*` erasure, for
  the same reason every module at literal budget `M = 0` does.
- `Nonlinear.Witness.descend` typechecks as the structure's `descend` field with **no** transport:
  `H_phys d = CylinderFourier.CylinderL2 d d` by `rfl` after `P16a` item 1
  (`hPhys_eq_cylinderL2`).
- `zPeriodicLift_of_isBoxLift` is a general fact about `Nonlinear.Witness.IsBoxLift` and would sit
  more naturally beside it in `Gevrey/Nonlinear/Witness/Descent.lean`; it is here because that file
  is imported by 40-odd modules and this is a two-line consequence of `zPeriodicLift_dtLift`.
- `contDiff_of_re_slice` and `physicalOf_zero_neg_SepsXast` exist to keep the heavy `FepsTotal`
  term and the `Xast`/`Lp` instance forwarding out of tactic blocks: `set` on the former timed out
  at `whnf`, and `simp only [map_neg]` does not fire across the latter (the `Xast` module instances
  are forwarded through `inferInstanceAs`, so the `-` is not syntactically `Lp`'s). Both are the
  traps `Concrete/Product.lean`'s docstring and `AGENTS.md` record.

## Downstream users

None yet. `regularizedVP_quadratic_gwp_of_lift` is the module's headline.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `MATH-P16-seps-smooth-lift` — narrowed to the smooth lift itself (with the descent of the skew
  integrand), field realness, and the integrability package. The non-commutation half is resolved.
- `MATH-P08-Wreal` / `MATH-P08-conjsym-open` — live prerequisites of `hE_field`.
- `HYG-P16-fourier-mode-periodic` — `fourierMode_periodic` is unported, which is why `hE_per` is
  an input rather than a consequence of `hE_field`.
