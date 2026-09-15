import LandauDamping.Gevrey.XastBridge.Bridge
import LandauDamping.Gevrey.XastBridge.Domination

/-!
# The `X_*` bridge — re-export shell

**This module declares nothing.** It is the single import point for P14 Part 3, the layer that
connects the coefficient-side bootstrap weight `𝖡(t,·)` to the physical carrier norm `‖·‖_{X_*}`,
in the direction `𝖡 ≲ X_*`. Per `CONTRIBUTING.md` §"re-export shells" and the
`formalization_index.py check` rule, a zero-declaration shell carries no module page; the
layer-level record is here.

## The two submodules

* `LandauDamping.Gevrey.XastBridge.Bridge` — **`lem:P14-bridge`**. The scalar estimate
  `𝖡(t,k,η)·μ(k,η)⁻¹ ≤ Ξ_br`, uniform in `t ≥ 0`, `k`, `η`, with the source's own closed-form
  constant `bridgeConst` (blueprint gate **G-C**, branch B: the *sharp*
  `Analysis.rpow_mul_exp_neg_le`, not the crude `polyExpSupConst`). Declares `bridgeConst`,
  `bridgeConst_def`, `bridgeConst_pos`, `symbolB_mul_muInv_le`. Both `alignment:` rows are
  `proved`.
* `LandauDamping.Gevrey.XastBridge.Domination` — **`lem:P14-Xast-domination`**, in its
  coefficient-side and carrier-side forms. Declares `xastDomConst`, `xastDomConst_pos`,
  `gevreyNormB_le_xastMoments`, `gevreyNormB_le_xastNorm`. Rows are `partial`: the constant is
  the one the landed Leibniz engine produces rather than the tex's sharper `Ξ_M^μ 2^{|α|} Ξ_br`,
  and the carrier form carries the `MATH-torus-instance` bridge hypothesis `hF`.

The seam between them is exactly the seam of the source's proof: everything scalar and
`(k,η)`-pointwise lives in `Bridge`, everything that sums over `k` and integrates over `η` lives
in `Domination`.

## Direction, and what this is *not*

This is the **converse** of `LandauDamping.Gevrey.CarrierDomination`, which proves
`‖x‖²_{X_*} ≤ Ener_ε²`. Neither is an equivalence of norms (packet flag F1), and neither builds
the Gevrey multiplier as an operator — `DEC-7`/`D-5` remain untouched. Both directions are stated
in the `g`-parametrization of `RegularizedVP/Carrier/Weight.lean` and both carry `hF` for the
same `MeasureSpace UnitAddCircle` instance diamond.

Gate **G-D** keeps `(rstar sstar : ℝ)` free throughout this layer; the call sites pin
`rstar := P.lam1`, `sstar := P.sstar`.
-/
