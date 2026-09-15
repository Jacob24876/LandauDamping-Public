---
module_path: LandauDamping/Limit/Domination.lean
import_path: LandauDamping.Limit.Domination
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: rem:P15-Xlow-domination
    declaration: xlowNorm_le_enerFun
    status: partial
    divergence: "carries the standing finiteness `weightedCoeffSq (sobolevGevreyWeight
      (sigma+1) (lam P t) P.s) (h alpha) != top` for every admissible `alpha`, which the
      source leaves implicit in `h` belonging to the space; without it the dominating side
      takes the junk value `0` and the real-valued inequality is false."
  - label: eq:P15-Xlow-dom
    declaration: sobolevNormQ_le_gevreyNormB
    status: proved
  - label: lem:P15-interp-lowhigh
    declaration: xmidNorm_interp
    status: partial
    divergence: "same explicit finiteness hypothesis as `xlowNorm_le_enerFun`, plus
      measurability of each moment; the constant is the source's `1` and the interpolation
      exponent is the source's, but the proof route differs (finding M5: Hölder is applied on
      the multi-index set exactly once, keeping both families varying, where the source's
      two-step route would produce an uncontrolled factor `(#{alpha})^theta`)."
  - label: eq:P15-interp-lowhigh
    declaration: sobolevNormQ_pmid_interp
    status: proved
tags:
  - landau-damping
  - p15
  - interpolation
---

# `LandauDamping/Limit/Domination.lean`

`rem:P15-Xlow-domination` and `lem:P15-interp-lowhigh`: the two comparisons between the P15
classes and the Gevrey energy `E_t`.

## Main definitions

- `thetaOf` — the interpolation exponent `theta = (p_mid - q_0)/(sigma + 1 - q_0)` of
  `lem:P15-interp-lowhigh`.

## Main theorems

- `sobolevWeight_le_sobolevGevreyWeight` — the pointwise comparison
  `<k,eta>^q <= B(t,k,eta)` for `q <= sigma+1`, from monotonicity of the bracket in the exponent
  and `exp(lam(t) <k,eta>^s) >= 1` (which holds for **every** real `t`, since `lam_pos` is
  unconditional).
- `sobolevNormQ_le_gevreyNormB` — `eq:P15-Xlow-dom` at a single multi-index.
- `xlowNorm_le_enerFun` — `rem:P15-Xlow-domination`, summed. No combinatorial factor: the two
  sums run over the same index set.
- `thetaOf_mem_Ioo`, `thetaOf_pos`, `thetaOf_lt_one` — `theta` lies in `(0,1)` under
  `pmidAdmissible`.
- `thetaOf_exponent` — the exponent identity `(1-theta)q_0 + theta(sigma+1) = p_mid`, the content
  of the source's own item S1.
- `sobolevNormQ_pmid_interp` — the single-multi-index interpolation, at constant `1`.
- `xmidNorm_interp` — `lem:P15-interp-lowhigh`, at constant `1`.

## Mathematical role

`X_mid` is the space in which the Cauchy-stability argument would like to run, and the whole point
of `lem:P15-interp-lowhigh` is that a bound in `X_mid` costs a *fractional* power of the (small)
`X_low` norm against a fractional power of the (merely bounded) energy. The constant matters,
because the interpolation is applied inside a Grönwall.

The interpolant weight is `<k,eta>^{p_mid} e^{theta lam(t) <k,eta>^s}`, **not** `<k,eta>^{p_mid}`:
the geometric mean of the `X_low` weight and `B(t,·)` carries the exponential to the power `theta`.
The bare `X_mid` weight is dominated by it, and that domination is the one inequality in the chain
that is not an identity.

## Downstream users

`prop:P15-cauchy` (out of scope for this packet — see register entries
`MATH-P15-cauchy-derivloss` and `MATH-P10-regprofile`) and `cor:P15-field-appl`(b), which reads
the field bound at `P = p_mid`.

## Compatibility notes

The per-multi-index half is `CylinderFourier.weightedCoeffSq_interp_of_mul`, landed in
`AnalysisBase` (`HarmonicAnalysis/Cylinder/Weighted/Interp.lean`) because it states a fact about
two arbitrary weights on the cylinder coefficient space and contains no Landau-damping content;
the index-set half is `FunctionSpaces.sum_rpow_interp_le`, likewise in `AnalysisBase`.

## Deferred tasks

None.
