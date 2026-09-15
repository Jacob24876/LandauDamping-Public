---
module_path: LandauDamping/Limit/GlobalData/Transcribe.lean
import_path: LandauDamping.Limit.GlobalData.Transcribe
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: ass:P00-potential
    declaration: norm_W_le_rpow_neg_two
    status: partial
    divergence: "`eq:P00-potential-decay` is `|W(k)| <= C_W |k|^{-1-gamma_W}` with `gamma_W >= 1`;
      this is that bound coarsened to the fixed exponent `-2` that `GlobalData13.hW'` states,
      which is exactly the assumption's own Coulomb reading. The coarsening is an implication, not
      a weakening of what is proved: the hypothesis is the source's, the conclusion is P13's."
tags:
  - landau-damping
  - p23
  - global-data
  - potential-decay
  - gevrey
---

# `LandauDamping/Limit/GlobalData/Transcribe.lean`

P23 **Layer J item J1**: two of the small transcription facts the `GlobalData` assembly needs and
that no landed declaration supplied.

## Main theorems

- `norm_W_le_rpow_neg_two` — **item J1(b)**, `GlobalData13.hW'` at `C_W' := C_W`:
  `‖W l‖ ≤ C_W · latticeNorm l ^ (-2)` off the zero mode, from the existence layer's
  `‖W k‖ ≤ C_W · latticeNorm k ^ (-(1+γ))` and `1 ≤ γ`.
- `hfin_of_solution` — **item J1(c)**, `GlobalDataEner.hfin`: the weighted square is finite at the
  **base-time** Gevrey radius `lam P 0`, at every `t ≥ 0` and every admissible multi-index.

## Mathematical role

Three of `GlobalData`'s seventy-four leaf fields are pure transcription — they restate data the
assembly already carries in the shape the bundle asks for — and the blueprint priced them as items
J1(a)–(c). J1(a) turned out to be landed already (see below); the other two are here.

`hW'` is the `−2`-exponent reading of `ass:P00-potential`. Every existence-side theorem in this
repository carries the decay in the `−(1+γ_W)` shape, and P13 states it at `−2`; since `γ_W ≥ 1`
the exponent only has to be raised, which `Real.rpow_le_rpow_of_exponent_le` does at base
`1 ≤ latticeNorm l` (`Limit.one_le_latticeNorm`, off the zero mode).

`hfin` is the finiteness of `𝓜_{Ψ_{σ+1, λ(0), s}}(𝖡 f_ε(t)_α)`. It is what
`LandauDamping.GlobalDataEner` needs so that the modulus-of-continuity data is about a finite
quantity.

## ⚠ `hfin` does NOT follow from `GlobalData13.hfinA`, and the umbrella blueprint's step runs the
wrong way

`_formalization/p22_globaldata_construction.blueprint.md` §3 prices `hfin` as "`hfinA` at radius
`lam P 0` — one `sobolevGevreyWeight` monotonicity step in `lam` (`lam_le_lam_zero`)". That is
backwards, and the register entry `DEBT-P23-enermodulus-hfin-direction` records it:

* `GlobalDataEner.hfin` asks for finiteness at radius `lam P 0`;
* `GlobalData13.hfinA` supplies it at radius `lam P tau`;
* `LandauDamping.lam` is **antitone** on the half-line (`LandauDamping.antitone_lam`), so
  `lam P tau ≤ lam P 0` and the radius asked for carries the **larger** weight.

A finiteness statement does not transfer up a weight. The route taken instead spends the *Gevrey*
envelope, whose exponent `P.sstar` strictly exceeds the Sobolev weight's `P.s`
(`LDParameters.hs`), so the exponential gap absorbs **any** weight radius — which is precisely why
`Limit.weightedCoeffSq_ne_top_of_gevBound_order`'s radius slot is free. Roughly forty lines, not
zero.

## ⚠ Item J1(a) was already landed

The blueprint prices `GlobalData13.hW` (`latticeNorm l · ‖W l‖ ≤ C_W`) at ~25 lines.
`Limit.latticeNorm_mul_norm_W_le` (`Limit/Existence/Envelope.lean`) is that statement, and has been
in the tree since the existence layer; the elaborator found the collision on the first
`check_scratch` run. The assembly cites the landed name. Nothing was written twice.

## Interval and regime

The punctured lattice `l ≠ 0` at `0 ≤ C_W`, `1 ≤ γ` for J1(b); `Set.Ici (0 : ℝ)` and the truncated
range `MultiIndex.multiIndexLeDeg d ⌊P.m⌋` at the energy Sobolev order `P.sigma + 1` and the
base-time radius `lam P 0` for J1(c). Every `d`, every `ε`, every `W`.

## Compatibility notes

- **`hfin_of_solution` reads its `hgev` at a single window.** It takes the window-uniform envelope
  `Limit.gevWindow_of_solution` supplies and uses it at `T := t`, so a per-time envelope would do
  equally well; the window shape is taken because that is what the assembly has to hand.
- **`FieldTrace` must be opened** for `mixedCoeffUncurry`, which lives in
  `LandauDamping.FieldTrace` (`Base/FieldTrace/FiberSobolev/Plancherel.lean`) rather than in
  `CylinderFourier`. Found by the elaborator, not by reading.

## Downstream users

- `Limit.exists_globalData_of_classes` (`Limit/GlobalData/Assembly.lean`), which uses
  `norm_W_le_rpow_neg_two` for `GlobalData13.hW'` and `hfin_of_solution` for
  `GlobalDataEner.hfin`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`; both declarations are probed in
  `Meta/AxiomsAudit/GlobalData.lean`.

## R2 — the same-exponent datum migration (`MATH-MAIN-same-exponent`, closed 2026-09-04)

J1(c)'s `hgev` is at `P.s` with `lam P 0 < lam'`, and the finiteness comes from
`Limit.weightedCoeffSq_ne_top_of_gevBound_sameExponent` -- the **radius**-gap lemma -- rather than
from `Limit.weightedCoeffSq_ne_top_of_gevBound_order`, whose free weight radius was bought with the
exponent gap `P.s < P.sstar`. The conclusion `GlobalDataEner.hfin` is character for character what
it was.
