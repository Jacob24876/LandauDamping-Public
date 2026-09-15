---
module_path: LandauDamping/Limit/Forcing/Pairing.lean
import_path: LandauDamping.Limit.Forcing.Pairing
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-q
    declaration: ennL2_latticeBracket_rpow_neg
    status: proved
  - label: eq:P08-T2
    declaration: l1L2Norm_gevreyMul_le
    status: partial
    divergence: "The `l^1_k` half of the label's trilinear estimate -- the step that makes the
      label's weight placement on `G` affordable -- isolated as its own statement, and generalized
      over the datum's polynomial order `r` (any `r` with `q + r <= sigma + 1`) where the label
      uses one. The label is the full trilinear bound
      `sum_k sum_l int F(X) H(l) G(Y) <= S_q ||H||_{l^2} ||F|| ||<k>^q G||`; this declaration is
      only its `||<k>^q G|| <= ||B w||` clause, in the equivalent `l^1_k L^2_eta` form
      `||G||_{l^1_k L^2} <= S_q ||B w||_{l^2_k L^2}`, with the `<k>^q` traded against
      `<k> <= <k,eta>` and the surplus `sigma + 1 - q - r` of the Gevrey datum simply discarded. The
      trilinear estimate itself is not stated here; `Limit/Forcing/Assembly.lean` assembles it from
      this clause, `Limit.tsum_lintegral_mul_le_ennMixedL2_mul` and the landed
      `Limit.ennMixedL2_shearConv_l2_le`."
  - label: eq:P08-T2
    declaration: l1L2Norm_gevreyMul_one_le
    status: partial
    divergence: "`Limit.l1L2Norm_gevreyMul_le` at `r = 1`, i.e. at the label's OWN datum
      `G(Y) = <Y> e^(lam(t)<Y>^s) |w(Y)|`, which is what Region I produces after GATE P22-A moved
      the outer streaming symbol from the lattice side to the datum side
      (`DEC-P22-density-order`). It inherits the general statement's scope divergence -- one clause
      of the label's trilinear bound, not the bound itself -- and nothing else; the side condition
      `q <= sigma` is `Limit.qOrder_le_sigma`, from the parameter hierarchy alone."
tags:
  - landau-damping
  - p21
  - p08
  - pairing
  - cauchy-schwarz
  - ennreal
  - coefficient-carrier
  - forcing
---

# `LandauDamping/Limit/Forcing/Pairing.lean`

P21 Part B, branch (beta): the `[0, infinity]` pairing layer — Cauchy-Schwarz for the absolute
pairing, the descent from the signed pairing to it, and the `l^1_k` embedding that Region I's
lattice factor runs on.

## Main definitions

None; this module states only theorems.

## Main theorems

- `tsum_lintegral_mul_le_ennMixedL2_mul` — Cauchy-Schwarz in `[0,oo]`:
  `sum'_k int^- F G <= ||F||_{l^2_k L^2} ||G||_{l^2_k L^2}`.
- `ofReal_abs_re_coeffPairing_le` — `|Re <a,b>|` is dominated by the absolute pairing, at the cost
  of `habs` (absolute convergence of the mode series of fibre integrals).
- `enorm_gevreyMul`, `ennMixedL2_gevreyMul_sq` — the weighted datum in `[0,oo]`, and its squared
  mixed norm as `weightedCoeffSq`.
- `aestronglyMeasurable_gevreyMul`, `aemeasurable_enorm_gevreyMul` — fibrewise measurability of the
  weighted datum, inherited from the datum because the weight is continuous.
- `ennL2_latticeBracket_rpow_neg` — `S_q` of `eq:P08-q`, read as an `l^2` norm in `[0,oo]`.
- `l1L2Norm_gevreyMul_le`, `l1L2Norm_gevreyMul_zero_le`, `l1L2Norm_gevreyMul_one_le` — **the
  `l^1_k` embedding** at datum order `r` with `q + r <= sigma + 1`, and its two instances:
  `||<.>^r e^(lam<.>^s) w||_{l^1_k L^2} <= S_q ||B w||_{l^2_k L^2}`. Region I consumes `r = 1`.

## Mathematical role

The landed real-valued `Limit.abs_re_coeffPairing_le` is not usable for `eq:P08-main`. The majorant
of the commutator splits into three pieces which pair against **two different left factors** — the
energy carrier `B w` and the dissipation carrier `<grad>^(s/2) B w` — and a single application of
Cauchy-Schwarz to the signed pairing as a whole cannot see that split. Splitting first requires the
*absolute* pairing `sum'_k int^- ||a|| ||b||`, which is what this module bounds and which is total
in `[0, infinity]`: no summability, no integrability, `⊤` a legitimate value.

`l1L2Norm_gevreyMul_le` is what lets Region I's lattice factor be measured in `l^2` rather than
`l^1`. Its datum is `B w` divided by `<k,eta>^(sigma+1-r)`; spending `q = floor(d/2)+1` of those
unused powers against `<k> <= <k,eta>` and Cauchy-Schwarz in `k` gives the `S_q` embedding, and the
remaining `sigma + 1 - q - r` are discarded. Without it the `l^1` route would demand
`gamma_W > 1 + d/2` on the potential, excluding the Coulomb case.

## Compatibility notes

- **`habs` is load-bearing, not bureaucratic.** `Limit.coeffPairing` is a `tsum` of Bochner
  integrals; on a non-absolutely-convergent mode family it is Mathlib's junk value `0`, so the
  descent inequality would be a true-but-useless `0 <= ...` and the chain it heads would be false
  at a finite bound. The landed `Limit.abs_re_coeffPairing_le` pays the same price in a different
  currency (two `weightedCoeffSq /= ⊤` hypotheses).
- **The Hölder step is Mathlib's**, `ENNReal.lintegral_mul_le_Lp_mul_Lq` at `p = q = 2`, followed
  by `CylinderFourier.ennL2_tsum_mul_le` in the mode index — the same two steps the landed
  `Limit.ennMixedL2_tsum_le` uses internally, which is `private` there.
- **No file outside `Limit/Forcing/` was edited.** `Limit/CauchyRepair/{MixedNorm, Pairing}.lean`
  are consumed as they stand.
- **`aestronglyMeasurable_gevreyMul` and `aemeasurable_enorm_gevreyMul` arrived here from
  `Limit/Forcing/Assembly.lean`** at the P22 moment-cancellation Layer A landing, names and
  statements unchanged. They are facts about `gevreyMul`, not about `eq:P08-main`, and
  `Limit/Forcing/MomentNorm.lean` needs them without needing the P21 assembly. `Assembly.lean`
  still sees them through its import of this module, so no proof there changed.
- **The order `r` became a parameter at GATE P22-A.** `l1L2Norm_gevreyMul_zero_le` is retained as
  the `r = 0` instance and is unchanged as a statement; `l1L2Norm_gevreyMul_one_le` is the new
  instance Region I consumes.

## Page status

`production`. Everything except `ofReal_abs_re_coeffPairing_le` is hypothesis-free apart from
measurability; the only parameter restriction is `q + r <= sigma + 1`, which at the orders used
here (`r = 0` and `r = 1`) is derived from the hierarchy by `Limit.qOrder_le_sigma`.

## Downstream users

`Limit/Forcing/Assembly.lean`.

## Deferred tasks

None.
