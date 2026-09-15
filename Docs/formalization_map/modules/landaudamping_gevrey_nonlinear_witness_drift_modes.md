---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/Drift/Modes.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.Drift.Modes
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - fourier
  - orthogonality
  - schwartz-space
  - integrability
---

# P08 Stage C slice S10a -- the two one-leg vanishing statements

`RegularizedVP.ShiftedDivIBP` is an integration-by-parts identity over one period box times the
whole velocity space. The witness discharges it **without a divergence theorem**: the shear field
slides inside `D_t` (`Witness/Drift.lean`), and what is left is the integral of `D_t` applied to a
finite sum of *mode tensor Schwartz* terms `e^{i<m,z>} psi(v)`. This module proves that every such
integral is `0`, one leg at a time.

**No `alignment:` rows.** No labelled statement is formalized here; every blueprint item of this
slice carries `faithfulness: helper`.

## Main definitions

- `boxMode` -- the lattice mode read on the `2 pi` cover, `e^{i<m,y>}`, with **no `2 pi`**.
- `schwartzMul` -- the product of two Schwartz maps, as a Schwartz map.
- `modeDtSchwartz` -- the velocity factor `D_t` produces from a mode term: `d_j psi - i t m_j psi`.

## Main theorems

- `boxMode_def`, `boxMode_eq_exp`, `continuous_boxMode`, `norm_boxMode` -- the mode's defining formulas, continuity, and that it is unimodular.
- `boxMode_add`, `boxMode_neg` -- the mode is a character of the lattice.
- `boxMode_transport` -- **the shear split**: along `x = z + t v` a mode factors into its position mode times a velocity chirp.
- `integral_sourceBox_boxMode` -- **mode orthogonality on the `2 pi` box**: a nonzero mode integrates to `0` over one period box.
- `integral_sourceBox_coordDerivX_mFourier_eq_zero` -- **V54**, the position leg, for **every** mode.
- `srcFtCLM_zero_eq_integral` -- the source transform at frequency `0` is the integral, with no constant.
- `integral_euclidCoordDerivX_schwartz_eq_zero` -- **V53**, the velocity leg: a Schwartz coordinate derivative integrates to `0`.
- `schwartzMul_apply`, `modeDtSchwartz_apply` -- the two constructors' pointwise formulas.
- `shiftedVelocityDeriv_boxModeTerm` -- **`D_t` maps a mode tensor Schwartz term to another one, at the same mode**.
- `integrable_boxModeTerm` -- a mode term is integrable against the cover's reference measure.
- `integral_boxProd_boxModeTerm` -- the cover integral of a mode term factorizes, by Fubini for a product measure.
- `integral_boxProd_shiftedVelocityDeriv_boxModeTerm` -- **the two legs combined**: the integral of `D_t` of a mode term is `0`.
- `integrable_boxProd_shiftedVelocityDeriv_boxModeTerm` -- and it is integrable, which is what lets a finite sum be integrated term by term.

## Mathematical role

The **velocity leg** is `int_{R^d} d_{v_j} psi = 0` for Schwartz `psi`. It is proved through the
Fourier transform: `int psi = srcFt psi 0` (`srcFtCLM_zero_eq_integral`, no constant), and
`srcFt (d_j psi) eta = i eta_j srcFt psi eta` (`AnalysisBase`'s `srcFtCLM_lineDeriv`) kills it at
`eta = 0` because the factor `eta_j` is zero there. **No fundamental theorem of calculus, no
Fubini with a boundary term.**

The **position leg** is `int_{Q_d} d_{z_j} e^{i<m,z>} = i m_j int_{Q_d} e^{i<m,z>}`, and it
vanishes for *every* mode: at `m != 0` by orthogonality (`Background.integral_mFourier`
transported by `Internal.TorusBox.integral_torus_eq_inv_boxVolume_smul_integral_box`, whose
`(2 pi)^d` is invertible and cancels), and at `m = 0` because the prefactor `m_j` is `0`. This is
**mode orthogonality, not FTC on a box**, which is what keeps the slice out of `Measure.pi`
slicing.

The two combine because the class is closed under `D_t`:
`D_t (e_m tensor psi)_j = e_m tensor (d_j psi - i t m_j psi)`, and the product integral of that
factorizes into (position factor) times (velocity factor). At `m != 0` the first vanishes; at
`m = 0` the second is `int d_j psi - 0 = 0`. Neither factor can survive.

`boxMode_transport` is where the shear enters, and it is the reason `t` may be arbitrary: the
velocity factor it produces is a **chirp**, a temperate multiplier, so it maps Schwartz maps to
Schwartz maps whatever `t` is.

## Downstream users

`LandauDamping/Gevrey/Nonlinear/Witness/Drift.lean`.

## Compatibility notes

`integral_euclidCoordDerivX_schwartz_eq_zero` and `schwartzMul` mention no Landau-damping object.
Both were measured absent from `AnalysisBase`, from this repository and from Mathlib -- the
nearest, `SchwartzMap.integral_smul_lineDerivOp_right_eq_neg_left`, needs *two* Schwartz factors,
so `g == 1` is not available, and Mathlib has no multiplication on `SchwartzMap`. They live here
because the slice needed them and the cross-repository round trip is a scheduled batch
(`PROM-P08-base`) -- the same arrangement as `Gevrey/Background/Tensor.lean` and
`Witness/Lift.lean`'s `coordDerivX_finset_sum`. The blueprint anticipates this for V53 and says so.

`boxMode` is a named abbreviation for `UnitAddTorus.mFourier m . Internal.TorusBox.boxToTorus`,
introduced because the whole slice is bookkeeping about that composite; `boxMode_def` is `rfl`, so
the landed lemmas about `mFourier ... (boxToTorus ...)` (`coordDerivX_mFourier_boxToTorus_mul`,
`hasFDerivAt_mFourier_boxToTorus_mul`) apply to it directly.

Every statement is at **arbitrary real `t`** and arbitrary mode; nothing inspects the size of `t`.

## Deferred tasks

None.
