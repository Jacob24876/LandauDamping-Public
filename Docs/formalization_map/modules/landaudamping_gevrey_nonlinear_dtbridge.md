---
module_path: LandauDamping/Gevrey/Nonlinear/DtBridge.lean
import_path: LandauDamping.Gevrey.Nonlinear.DtBridge
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: def:P08-field
    declaration: isDtCoeff_of_shiftedVelocityDeriv
    status: partial
    divergence: the profile is presented through an explicit representative `G` on the cylinder
      together with an a.e. identification of `h` with it, and through the canonical `2pi`-periodic
      lift `dtLift G` on `Geometry.X d` on which `CoordSobolev.shiftedVelocityDeriv` acts; the
      derivative image `Dth` is supplied by the caller as an `L^2` class, together with an a.e.
      identification of each `Dth j` with the descent `Dt j` of `shiftedVelocityDeriv t (dtLift G)`,
      where the source's `D_t h` is a determined object. The regularity is the repository's disclosed
      form - measurability, differentiability of the lift in position and of the profile in velocity,
      and globally uniform bounds on both coordinate derivatives with each constant bound outside the
      component, the position and the velocity - where `def:P08-field` states no regularity at all
      and defers it to `ass:P08-S`. Two further deviations from the approved blueprint, both
      disclosed here rather than silently taken. (i) The lift hypotheses are stated a.e. against
      `cylinderMeasure d d` with an explicit representative `G`, not against
      `boxCylinderMeasure d d`; the box form is equivalent through `map_boxToCylinder` but the
      pointwise fallback the blueprint offered is **not satisfiable by any available means** -
      `Lp.coeFn` of a class is only a.e. equal to any representative. (ii) The two fibre lemmas
      (`hasDerivAt_fiberCoeff_of_dominated`, `euclidCoordDerivX_fiberCoeff_eq`) are stated for the
      bare function `G` rather than for `Nonlinear.fiberCoeff h k`, for the same reason - a
      differentiability hypothesis on `Lp.coeFn h` is not something a caller can supply. That is a
      generalization, not a weakening, and the `fiberCoeff` instance is recovered a.e.
  - label: ass:P08-S
    declaration: DtBridgeRegular
    status: partial
    divergence: the standing regularity is carried as the five side conditions the bridge actually
      spends, on the branch where the fibre is Schwartz. Its `fibre_schwartz` field is `ass:P08-S`'s
      "Schwartz in `v`" reified - every torus-Fourier fibre of the profile *is* a Schwartz function of
      the velocity, and **exactly**, not merely a.e., because `euclidCoordDerivX` is not an a.e.
      notion. Its `pos_diff`/`pos_descend` fields are the consequences of "smooth in `z`" that the
      position leg spends, namely differentiability of the `2pi`-periodic lift and the existence of
      the descent of its coordinate derivative; full smoothness in `z` is not formalized. Two
      additional fields have no counterpart in the source at all: the measurability of the slices,
      and the globally uniform bounds on the two coordinate derivatives. The bound shape is a
      deliberate decision - a single constant bound before the component, the position and the
      velocity, rather than a neighbourhood- or compact-uniform bound - taken so that no constant
      becomes point-dependent at the use site; `dtBridgeRegular_of_mFourier_mul_schwartz` exhibits the
      whole bundle at an arbitrary lattice mode, so it is satisfiable rather than vacuous and the
      position leg is exercised at the exhibited instance rather than degenerating to `0 = 0`.
      `fibre_schwartz` asks for **exact** pointwise equality of every fibre with `b k`, which is
      strictly stronger than `AnalysisBase`'s a.e. `SchwartzPositionCoeff`, i.e. than (S5) as the
      blueprint wrote it; that is forced rather than chosen, because `euclidCoordDerivX` is not an
      a.e. notion, and it means a caller holding only `SchwartzPositionCoeff h b` cannot feed the
      bundle. The door for such a caller is `isDtCoeff_of_schwartzPositionCoeff`.
tags:
  - transport-derivative
  - dt-symbol
  - carrier-seam
  - fourier-multiplier
  - fibre-coefficient
  - uniform-constants
  - satisfiability-witness
---

# `D_t = grad_v - t grad_z` is the Fourier multiplier with symbol `i(eta - tk)`

Closes the seam `MATH-P08-Dt-carrier-seam`: `CoordSobolev.shiftedVelocityDeriv` lives on the
sup-normed `Geometry.X d` while the transform's position variable is the quotient
`UnitAddTorus (Fin d)`, and until now no declaration related them.

## Main definitions

- `dtLift` -- the canonical `2pi`-periodic lift of a cylinder profile to
  `Geometry.X d -> Geometry.X d -> C`, the carrier `CoordSobolev.shiftedVelocityDeriv` acts on.
- `DtBridgeRegular` -- the regularity bundle, the blueprint's (S1)-(S5) as one hypothesis with one
  accessor per field.
- `modeCLM` -- the lattice functional `y |-> <l, y>` on the `2pi`-box, complexified, as a continuous
  linear map; it is its own derivative, which is what makes the mode `e^{i<l,y>}` differentiable with
  no computation beyond `HasFDerivAt.cexp`.

## Main theorems

- `fiberCoeff_eq_schwartz` -- `AnalysisBase`'s `SchwartzPositionCoeff` in the `fiberCoeff` spelling,
  with no hypothesis (`coeFn_positionCoeff` discharges its own `MemLp` internally).
- `hasDerivAt_velocityLine`, `hasDerivAt_velocityLine_shift` -- a derivative along a velocity
  coordinate line from plain differentiability, and the translation of its base point.
- `hasDerivAt_fiberCoeff_of_dominated` -- the parametric-integral engine of
  `Base/TorusLineDeriv/Engine.lean` run with the velocity line as parameter.
- `euclidCoordDerivX_fiberCoeff_eq` -- **V1**: the torus fibre commutes with `d_{v_j}`, at every
  velocity. This is what `VelocityWeight.lean`'s own docstring warned was missing.
- `dtSymbol_eq_sub` -- `dtSymbol t k eta j = i eta_j - t (i k_j)`, the one line that adds the two
  legs up, written as its own lemma so the addition is visible in the assembly.
- `shiftedVelocityDeriv_dtLift` -- `D_t` of the canonical lift, leg by leg; the declaration that
  makes `def:P08-field`'s operator visibly the thing being transformed.
- `fibre_eq`, `slice_meas_translate` -- (`DtBridgeRegular` accessors) the fibre is the Schwartz
  representative as functions; the position slices stay measurable after a translation.
- `mFourierCoeff_pos_leg`, `euclidCoordDerivX_fibre` -- (`DtBridgeRegular` accessors) the two legs
  per fibre, from `Base/TorusLineDeriv/Multiplier.lean` and from `euclidCoordDerivX_fiberCoeff_eq`.
- `srcFourier_congr_ae`, `srcFourier_eq_srcFtCLM` -- `srcFourier` sees only the a.e.-class of its
  argument; on a Schwartz argument it *is* `AnalysisBase`'s `srcFtCLM`.
- `isDtCoeff_of_fiberCoeff_ae` -- the assembly, with the profile's own fibres supplied as an a.e.
  identification with the Schwartz family. Everything the bridge does happens here.
- `isDtCoeff_of_shiftedVelocityDeriv` -- **the deliverable**: `Nonlinear.IsDtCoeff t h Dth`,
  pointwise in `(k, eta)`, which is what `prod_deriv`, `NLeps_coeff` and `commutator_coeff` consume.
- `isDtCoeff_of_schwartzPositionCoeff` -- the same conclusion for a caller holding `AnalysisBase`'s
  reified `ass:P08-S` (`SchwartzPositionCoeff h b`) instead of a representative identification. This
  is the only consumer of `fiberCoeff_eq_schwartz`, and the reason that lemma exists.
- `modeCLM_apply`, `modeCLM_single`, `hasFDerivAt_mFourier_boxToTorus_mul`, `coordDerivX_mFourier_boxToTorus_mul` -- the mode on the box is differentiable and
  `d_{y_j} e^{i<l,y>} = i l_j e^{i<l,y>}`. **This is the factor the position leg multiplies by**, and
  it is nonzero exactly when `l_j != 0`. A constant pulls out of the velocity derivative by
  `CoordSobolev.euclidCoordDerivX_const_mul`, which already existed in
  `Base/CoordSobolev/Separable.lean`.
- `dtBridgeRegular_of_mFourier_mul_schwartz` -- the satisfiability witness for `DtBridgeRegular`, the
  separable product `e_l(x) . chi v` at an **arbitrary** lattice mode `l` and an arbitrary Schwartz
  `chi`.

## Mathematical role

`Nonlinear.srcCoeffIntegral_eq_srcFourier_fiberCoeff` factors the mixed coefficient through the
velocity transform of the torus fibre definitionally and with no hypotheses, so the seam splits into
three independent fibrewise facts: the position leg
(`Base/TorusLineDeriv/{Engine,Multiplier}.lean`), the commutation of the fibre with `d_{v_j}` (here),
and the velocity transform of a derivative (`Base/CoordSobolev/SrcFourierDeriv.lean`).
`dtSymbol_eq_sub` adds the two symbols.

The assembly runs entirely on the Schwartz representative: the transported fibre is exhibited as the
Schwartz map `d_{e_j} (b k) - (t i k_j) * b k`, so linearity of the transform is `map_sub`/`map_smul`
of a continuous linear map and no integrability side condition appears in the last step.

**The witness is at a general mode on purpose.** At `l = 0` the position factor is `1`, so `Dz = 0`
and the position-leg identity `mFourierCoeff (Dz j . v) k = i k_j . mFourierCoeff (G . v) k`
degenerates to `0 = 0` for every `k != 0` -- the `i k_j` half of the bridge, which is the half the
translation-subgroup argument of `Base/TorusLineDeriv/Engine.lean` exists to prove, would then be
exercised by nothing in the tree. At `l != 0` the descent is a genuinely nonzero object obtained by
differentiating `e^{i<l,y>}`, and `DtBridgeRegular.mFourierCoeff_pos_leg` at that instance *derives*
the orthogonality `mFourierCoeff (e_l) k = 0` for `k != l` rather than assuming it.

## Downstream users

None yet. `Nonlinear.IsDtCoeff` is consumed by `prod_deriv_of_shear` (item 64) and
`commutator_coeff` (item 65); this module is what lets a caller supply it from a differential
operator rather than as an assumption. Item 69 (`prop:P08-decomp`) is its intended consumer.

## Compatibility notes

Every bound in `DtBridgeRegular` is globally uniform: one constant bound before the component, the
position and the velocity (`exists C, forall j x v`, never `forall v, exists C`). Neighbourhood- and
compact-uniform bounds were both available; the global one was taken because it is what this branch
delivers -- the position variable ranges over a compact quotient, and on the Schwartz branch the
velocity derivative of the profile is globally bounded by a Schwartz seminorm, which is what
`dtBridgeRegular_of_mFourier_mul_schwartz` exhibits. The consequence is that `DtBridgeRegular` acquires **no
point-dependent constant** and uniform-by-type holds at the use site as well as at the statement
site.

## Deferred tasks

<a id="MATH-P08-Dth-memLp"></a>**`MATH-P08-Dth-memLp`.** This module does **not** construct `Dth`,
and it does **not** prove `MemLp (shiftedVelocityDeriv t g . . j) 2 (cylinderMeasure d d)`. The
caller supplies `Dth` as an element of `CylinderL2 d d` together with `hDh`; the `L^2` obligation
stays with the caller by design. **Updated 2026-08-07: that `MemLp` is now proved**, one module over,
in `Gevrey/Nonlinear/DtWitness.lean` (`Nonlinear.memLp_dtField`), from an `L^1`-and-`L^2` velocity
envelope on the representative; `dtField_boxToTorus` identifies the field with
`CoordSobolev.shiftedVelocityDeriv t (dtLift G)` on the box, so the object is the honest operator's
image and not a proxy, and `exists_isDtCoeff_of_mFourier_mul_schwartz` exhibits an `IsDtCoeff` at
every `t` and every `d`. This paragraph used to end "**So no `IsDtCoeff` at nonzero data exists
anywhere yet**"; that sentence is false as of that landing. **What is still owed, narrowly:**
nothing derives the `DtBridgeRegular`-plus-`DtEnvelope` bundle for `S_eps f_eps` itself, so item 69
must carry the bundle as a hypothesis and the nonvacuity witness sits at a separable Schwartz
profile rather than at the packet's own profile (register entry `MATH-P08-Seps-dtbundle`). That
residue is the same shape as the closed `MATH-P08-PacketC-nonvacuity` and as
`MATH-P08-Seps-fibre-L1`, and **no gate can see it**: `check_axioms` inspects the proof term, not
whether the hypotheses are meetable. No statement in *this* module changed.

`hasDerivAt_fiberCoeff_of_dominated` and `euclidCoordDerivX_fiberCoeff_eq` mention nothing
P08-specific once stated for a bare `G`; they are second-round promotion candidates once a base
consumer exists. So are five more that sit in this high-level module only because their first
consumer does: `hasDerivAt_velocityLine`, `hasDerivAt_velocityLine_shift` and `srcFourier_congr_ae`
are `Base/`-shaped as written, and `modeCLM` with its three companions
(`modeCLM_apply`, `modeCLM_single`, `hasFDerivAt_mFourier_boxToTorus_mul`,
`coordDerivX_mFourier_boxToTorus_mul`) is `boxToTorus` calculus that belongs beside
`Base/TorusLineDeriv/`. Not moved now; noted so the next promotion round does not have to
rediscover them.

`thm:P08-main`, `prop:P08-decomp` and items 69-75 remain unproved, and nothing here may be cited as
the nonlinear energy estimate. Items 67 and 68 landed 2026-08-07 in
`Gevrey/Nonlinear/Decomposition.lean` and its submodules; item 67 (`lem:P08-leibniz`) is an identity
and item 68 (`lem:P08-L2`) is four `L^2` memberships, neither uses this module, and neither bears on
`MATH-P08-Dth-memLp`.
