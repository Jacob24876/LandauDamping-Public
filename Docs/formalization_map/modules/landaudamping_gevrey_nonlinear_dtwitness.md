---
module_path: LandauDamping/Gevrey/Nonlinear/DtWitness.lean
import_path: LandauDamping.Gevrey.Nonlinear.DtWitness
namespace: LandauDamping.Nonlinear
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: ass:P08-S
    declaration: DtEnvelope
    status: partial
    divergence: `ass:P08-S` says the profile is smooth in the position variable and **Schwartz in
      the velocity**, so that `D_t S_eps f_eps` is too; this bundle asks only that `D_t` of the
      representative be dominated by one fixed function of the velocity that is both integrable and
      square integrable, uniformly in the component and in the position, and that it be jointly
      measurable on the cylinder. That is strictly weaker than Schwartz decay. Joint measurability
      is a genuine addition rather than a weakening -- `DtBridgeRegular` carries only slicewise
      measurability on the torus -- and so is the decay itself, since `DtBridgeRegular`'s bounds are
      sup bounds and Lebesgue measure on the velocity space is infinite for `d >= 1`.
  - label: def:P08-field
    declaration: exists_isDtCoeff_of_dtEnvelope
    status: proved
    divergence: `def:P08-field` reads `D_t := grad_v - t grad_z`, "a Fourier multiplier with symbol
      `i(eta - tk)` componentwise". This declaration proves that clause **with the multiplier's
      image exhibited rather than assumed**: from a `DtBridgeRegular` bundle and an
      integrable-and-square-integrable velocity envelope on the same representative it constructs
      the family `Dth`, proves `IsDtCoeff t h Dth` pointwise in the frequency, and bounds each
      `Dth j` in norm by the envelope's `L^2` norm. The construction is `MemLp.toLp` of
      `memLp_dtField`, so the `L^2` obligation that `isDtCoeff_of_shiftedVelocityDeriv` left with
      the caller is discharged here; that bridge is reused verbatim and unchanged.
tags:
  - landau-damping
  - transport-operator
  - fourier-multiplier
  - lp-membership
  - envelope
  - satisfiability-witness
  - cylinder-measure
---

# `D_t` of a profile is an `L^2` class, and `IsDtCoeff` is inhabited at nonzero data

`Gevrey/Nonlinear/DtBridge.lean` proves `def:P08-field`'s multiplier identity from a differential
operator but leaves the `L^2` obligation with the caller. This module discharges it, so
`IsDtCoeff` acquires a term at nonzero data.

## Main definitions

- `dtField` -- `D_t G = grad_v G - t grad_z G` read on the torus, with the position leg presented as the descent `Dz` that `DtBridgeRegular.pos_descend` pins.
- `DtEnvelope` -- the `L^2`-synthesis half of `ass:P08-S`: joint measurability plus one integrable-and-square-integrable envelope of the velocity dominating `D_t G`, bound **before** the component, the position and the velocity.
- `schwartzEnvelope` -- the explicit envelope for the separable witness, the velocity derivatives of `chi` summed over components plus `|t| (sum_i |ell_i|) |chi|`.

## Main theorems

- `dtField_boxToTorus` -- `dtField` **is** `CoordSobolev.shiftedVelocityDeriv t (dtLift G)` on the box, so the `MemLp` below is about the honest operator and not a proxy. This is the `hDt` hypothesis of `isDtCoeff_of_shiftedVelocityDeriv`, discharged once.
- `memLp_dtField` -- **the deliverable**: `MemLp (fun p => dtField t G Dz j p.1 p.2) 2 (cylinderMeasure d d)`, together with the norm comparison, from the envelope bundle.
- `profileSliceRegular_dtField` -- `ass:P08-S`'s three integrability consequences derived rather than assumed for a class presented by an envelope-dominated representative, with the `L^1` bound `integral Phi` uniform in the mode by construction.
- `exists_isDtCoeff_of_dtEnvelope` -- `def:P08-field` with the multiplier's image exhibited: `Dth` exists, satisfies `IsDtCoeff`, is identified a.e. with `dtField`, satisfies `ProfileSliceRegular` componentwise, and is norm-bounded by the envelope.
- `memLp_profile_of_dtEnvelope` -- the profile itself is in `L^2` from an `L^2` velocity envelope; needed only so that a witness can produce an `h`.
- `memLp_two_and_integrable_schwartzEnvelope` -- the separable envelope is in `L^1` and in `L^2`.
- `dtEnvelope_of_mFourier_mul_schwartz` -- **`DtEnvelope` is satisfiable**, at the separable profile `e_ell(x) chi(v)` at an **arbitrary** lattice mode.
- `exists_isDtCoeff_of_mFourier_mul_schwartz` -- **`IsDtCoeff` is inhabited**, at every `t`, every `d`, an arbitrary lattice mode and an arbitrary Schwartz profile.
- `norm_isDtCoeff_witness` -- the witness's profile has `|h| = |chi|_{L^2}`, so "at nonzero data" is literal rather than moral.

## Mathematical role

The synthesis is direct. A representative of `D_t` dominated by **one** integrable and square
integrable function of the velocity alone is in `L^2(cylinderMeasure d d)`, because the position
factor is a probability measure (`CylinderFourier.memLp_two_of_velocity_envelope`); `MemLp.toLp`
produces the class and `isDtCoeff_of_shiftedVelocityDeriv` is reused verbatim.

**The multiplier route was costed and rejected at the human gate**, and the reason is the finding
worth keeping. `exists_unique_realizes_of_tsum_lintegral_lt_top` at `dtSymbol` has a cheap
hypothesis -- `memLp_formalCoeff_of_weighted` converts a bracket domination in one line -- but its
conclusion is an `L^2` class related to `h` only **almost everywhere at `srcCoeff`**, while
`IsDtCoeff` is **pointwise at `srcCoeffIntegral`**, pointwise on purpose because
`PacketCFourier.prod_deriv` evaluates it at the shifted frequency `eta - t ell`, a null set.
Identifying such a class with a differential operator's image would need that image to already be an
`L^2` class, which is the obligation itself: `realize_unique` compares two `CylinderL2` elements and
"the honest derivative is one of them" is not a lemma. No `Realizes`, `multiplierApply` or dilation
appears in this module.

The mode of the witness is general and not `0` for the reason
`dtBridgeRegular_of_mFourier_mul_schwartz`'s docstring records: at `ell = 0` the position leg of
`dtField` is identically zero and the `i k_j` half of the bridge would be exercised by nothing.

## Downstream users

None yet. `commutator_coeff`, `NLeps_coeff` and `abs_inner_commutator_le` have **not** been
re-pointed at this witness; they still take `IsDtCoeff` and `ProfileSliceRegular` as hypotheses,
which are now satisfiable rather than unexhibited.

## Compatibility notes

`DtBridge.lean` was not changed: no statement there was weakened or strengthened, and
`isDtCoeff_of_shiftedVelocityDeriv` is applied exactly as written.

`ProfileSliceRegular.slice_integrable` **was** changed, in `Interface.lean`, from `forall v` to
`forall-almost-every v` (gate G2-a). No class built by `MemLp.toLp` can meet the `forall v` form --
`Lp.coeFn` is an arbitrary member of the a.e. class -- and both consumers
(`srcCoeffIntegral_transported_mul`, `srcCoeffIntegral_transported_sum_mul`) spend the hypothesis
exclusively inside an `almost-every v` step, so nothing downstream weakened. The corresponding
sentences are on those two pages' rows.

## Deferred tasks

<a id="MATH-P08-Seps-dtbundle"></a>**Nothing derives the `DtBridgeRegular`-plus-`DtEnvelope` bundle
for `S_eps f_eps` itself.** `exists_isDtCoeff_of_dtEnvelope` constructs `Dth` *from* a
representative bundle, and `dtEnvelope_of_mFourier_mul_schwartz` exhibits the bundle at a separable
Schwartz profile. Propagating `ass:P08-S`'s "smooth in position, Schwartz in velocity" through the
Gaussian regularizer **at the level of a representative** is formalized nowhere --
`SepsWitness.lean` produces only an abstract `L^2` class -- so a consumer at the packet's own
profile must carry the bundle as a hypothesis. That is faithful (`ass:P08-S` assumes exactly that
`D_t S_eps f_eps` is Schwartz in the velocity) but it is the recurring shape of this packet: the
relation is proved, the object satisfying it at the packet's own data is not exhibited. **No gate can
see this.** Register entry `MATH-P08-Seps-dtbundle`.

**What this landing does NOT clear**, so that it is not re-read as an unblocking: item 69 still needs
that representative for `S_eps f_eps`; item 57's six gated hypotheses (`VDecayFlux`,
`ShiftedDivIBP`, two `LiftL2Transport`, a descent and a.e. realness) are untouched, and item 57 takes
`ContDiff ℝ ⊤` rather than any `H^1` hypothesis; items 72-75 are not in the tree (items 69-71
landed 2026-08-07 and carry the `D_t` bundle as hypotheses `hDt`/`hDtw` of
`Nonlinear.B_velocityMul_Lg_eq`, which is exactly what `MATH-P08-Seps-dtbundle` predicted; item 68
landed
2026-08-07 in `Gevrey/Nonlinear/Decomposition/{FieldSum,ShearSum,L2}.lean`, but it carries the
`S_eps` link as the hypothesis `hSeps` and does not use this module);
`hSeps` at `f_eps` is still open (`MATH-P08-Seps-witness`) and `MATH-P08-Seps-fibre-L1` is unchanged;
`IsWeightCoeff` is exhibited nowhere and nothing exhibits `IsDtCoeff` and `IsWeightCoeff` jointly at
one datum; and nothing here concerns the *literal* `H^1(T^d x R^d)` of the source, for which no
weak-derivative theory exists in either repository or in Mathlib. `thm:P08-main` and
`prop:P08-decomp` remain unproved.

**Deliverable B of the blueprint (its items 7-17) was not built**, deliberately: the coefficient-side
characterization of `H^1` on the cylinder is register entry `MATH-P08-cylinder-H1-char`.
