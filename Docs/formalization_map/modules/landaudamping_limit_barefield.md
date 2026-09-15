---
module_path: LandauDamping/Limit/BareField.lean
import_path: LandauDamping.Limit.BareField
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15-epsilon-limit-scattering
alignment:
  - label: def:P00-field
    source: p00-reg-vp-gwp
    declaration: bareFieldCoeff
    status: partial
    divergence: "the regularizer-free reading of the field symbol that `lem:P15-field` states
      its estimate for: the landed `FieldTrace.fieldCoeff` with the regularizer argument
      removed, so that `fieldCoeff eps W a t = bareFieldCoeff W (Jeps eps a) t` holds by `rfl`
      and every P15 statement can be made without mentioning `eps`."
  - label: def:P00-field
    source: p00-reg-vp-gwp
    declaration: barePullbackField
    status: partial
    divergence: "the same removal for the free-transport pullback; `pullbackField eps W a t =
      barePullbackField W (Jeps eps a) t` by `rfl`."
tags:
  - landau-damping
  - p15
  - fourier
---

# `LandauDamping/Limit/BareField.lean`

The regularizer-free trace/field/pullback triple, and the four `rfl` bridges to the landed
regularized ones.

## Main definitions

- `bareTrace` — `b |-> b(k, t·k)`, `densityTrace` with the regularizer stripped.
- `bareFieldCoeff` — `E[b](t,k)_j = -i k_j W(k) b(k, t·k)`.
- `bareField` — `E[b](t,x) = sum_k E[b](t,k) e^{ikx}`, componentwise.
- `barePullbackField` — `F[b](t,z,v) = E[b](t, z + t·v)`.

## Main theorems

- `densityTrace_eq_bareTrace`, `fieldCoeff_eq_bareFieldCoeff` — two of the four bridges, `rfl`.
- `field_eq_bareField`, `pullbackField_eq_barePullbackField` — the other two, also `rfl`.
- `bareFieldCoeff_zero` — the zero mode vanishes identically (the `k_j` factor), so the mode sums
  of `lem:P15-field` agree over the full and the punctured lattice.
- `norm_bareFieldCoeff` — the modulus factors as `|k_j| · ‖W(k)‖ · ‖b(k,t·k)‖`.
- `barePullbackField_apply` — the defining evaluation.

## Mathematical role

`lem:P15-field` is stated for an **arbitrary** coefficient field `u`, and `cor:P15-field-appl`
reads it off twice — once at `u := J_eps f_eps(t)` and once at a difference of two
regularizations. For that to be a composition rather than a re-derivation, the field triple has to
exist in a form with no `eps` in it. That is what this module is; the bridges being `rfl` is the
statement that the landed definitions apply the regularizer to the datum and do nothing else.

## Downstream users

`LandauDamping/Limit/FieldUniform.lean` (Step 4 of `lem:P15-field`),
`LandauDamping/Limit/FieldModeSum.lean` (Steps 1–3), and every Layer F/G statement, which is
therefore regularizer-free.

## Compatibility notes

`bareField` is `Fin d -> ℂ`-valued (a sup-normed `Pi`), matching the landed `FieldTrace.field`;
it is **not** `EuclideanSpace`-valued, so `AnalysisBase`'s `fieldSymbol` API does not apply
directly. `fourierMode` carries the normalization `(2*pi)^{-d/2}`, not `1`.

## Deferred tasks

None.
