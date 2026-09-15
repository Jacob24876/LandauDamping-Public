---
module_path: LandauDamping/Base/CoordSobolev/SrcFourierDeriv.lean
import_path: LandauDamping.Base.CoordSobolev.SrcFourierDeriv
namespace: CylinderFourier
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: def:P08-field
    declaration: srcFtCLM_lineDerivOp
    status: partial
    divergence: the **velocity leg** of the clause only, and on the Schwartz branch. It proves
      `srcFtCLM d (d_{v_i} g) = i * (v_i * srcFtCLM d g)` for `g` a Schwartz function of the
      velocity, with no further hypothesis; it says nothing about the position leg or about the sum,
      both of which enter only in `Nonlinear.isDtCoeff_of_shiftedVelocityDeriv`. `g` Schwartz is the
      blueprint's side condition (S5), which is `ass:P08-S` ("smooth in `z`, Schwartz in `v`")
      itself, so no regularity beyond the source's own standing assumption is added.
tags:
  - velocity-fourier-transform
  - schwartz
  - line-derivative
  - source-normalized
  - two-pi-cancellation
  - sign-surface
  - promotion-candidate
---

# The source-normalized velocity transform of a velocity derivative

`srcFtCLM d (d_{v_j} g) eta = i eta_j * srcFtCLM d g eta`, with **no hypothesis** beyond `g` Schwartz
and **no `2pi`**.

## Main theorems

- `smulLeftCLM_inner_single_twoPiInv` -- the mirror of `AnalysisBase`'s
  `smulLeftCLM_inner_twoPiInv_single`, with the `(2pi)^{-1}`-dilation on the **other** side of
  `smulLeftCLM`; pushing the dilation past the coordinate functional produces `(2pi)^{-1}`.
- `srcFtCLM_lineDerivOp` -- **the velocity leg of `def:P08-field`**, at the operator level.
- `srcFtCLM_lineDerivOp_apply` -- its pointwise form, which the assembly consumes.
- `euclidCoordDerivX_schwartz` -- on a Schwartz function the `l^2`-carrier coordinate derivative
  `CoordSobolev.euclidCoordDerivX j` **is** the Schwartz line derivative `d_{e_j}`.

## Mathematical role

`AnalysisBase`'s `lineDerivOp_srcFtCLM` and `etaDerivWord_srcFtCLM` are tex B Thm 3: the derivative
is on the **frequency** side, `d_eta^alpha fhat = (-i)^{|alpha|} (v^alpha f)hat`.
`LandauDamping.Background.calculus_deriv_fourier` and `calculus_fourier_velocityMonomial` are the
same direction. **Neither repository had the dual** -- derivative on the *velocity* side -- and this
module is it.

Mathlib closes the underlying gap: `SchwartzMap.fourier_lineDerivOp_eq` is
`F (d_m f) = (2 pi i) * smulLeftCLM E (inner R . m) (F f)`, with no hypothesis at all. `srcFtCLM` is
Mathlib's `F` composed with the `(2pi)^{-1}`-dilation of the frequency, and the dilation contributes
exactly `(2pi)^{-1}`, so the constant is `(2 pi i)(2pi)^{-1} = i` -- the mirror image of the `-i`
that `lineDerivOp_srcFtCLM` derives.

## Downstream users

`Gevrey/Nonlinear/DtBridge.lean`: `srcFtCLM_lineDerivOp_apply` closes the last step of
`Nonlinear.isDtCoeff_of_fiberCoeff_ae`, and `euclidCoordDerivX_schwartz` is what converts the
`euclidCoordDerivX` spelling the fibre lemmas produce into the `d_{e_j}` spelling that step needs.

## Compatibility notes

**The `label: def:P08-field` row above must be re-homed when this module promotes.** The
row records that `srcFtCLM_lineDerivOp` formalizes one leg of a P08 clause, which is true
here and would be nonsense in `AnalysisBase` -- that repository formalizes no P08 source. On
promotion the row moves onto the LandauDamping consumer that cites the leg
(`Gevrey/Nonlinear/DtBridge.lean`), and only the declaration travels.

Everything is stated through `AnalysisBase`'s `CylinderFourier.srcFtCLM`, which *is* the
source-normalized velocity transform, rather than through `LandauDamping.Background.srcFourier` --
because `Background.srcFourier` lives in `Gevrey/` and this is a `Base/` module. The two are
`rfl`-equal on a Schwartz argument (both are `F . ((2pi)^{-1} * eta)`) and that `rfl` is
`Nonlinear.srcFourier_eq_srcFtCLM`. There is deliberately **no** second, `srcFourier`-spelled copy of
the results here: one was written and removed, because a re-spelling nothing consumes is a drift
surface and its docstring had already drifted.

The `+i` here is a sign surface paired with the `+i k_j` of `Base/TorusLineDeriv/Engine.lean`; both
are checked against `sympy` in the blueprint's `math-check:` line.

## Deferred tasks

**Namespace/path smell, noted and not fixed.** This module sits at a `Base/CoordSobolev/` path and
declares everything in the `CylinderFourier` namespace, including `euclidCoordDerivX_schwartz`, whose
subject is `CoordSobolev.euclidCoordDerivX`. The namespace is right for promotion (every other object
involved is `CylinderFourier`'s) and the path is right for discovery (it is `CoordSobolev` calculus),
so the two disagree. Resolve it in the promotion round, when the file moves to `EtaDeriv.lean` and
the path stops being a claim about the namespace.

This module is the exact mirror of `AnalysisBase`'s `EtaDeriv.lean:208-280`, and `EtaDeriv.lean` is
its natural home: it is ~40 lines of new content against 200 lines of `AnalysisBase` internals it
must re-import. Promotion candidate, and the recommendation is to land it **directly** in
`AnalysisBase` rather than promote later (same shape as `PROM-P07-polarized`).
