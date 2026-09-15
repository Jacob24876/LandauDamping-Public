---
module_path: LandauDamping/Gevrey/Density/InitialNb.lean
import_path: LandauDamping.Gevrey.Density.InitialNb
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: partial
source: p11-density-source-easy-terms
alignment:
  - label: thm:P11-initial
    declaration: Nb_Hin_le
    status: partial
    divergence: the constant is `Cin` below rather than `eq:P11-Cin`'s exact value, and five
      hypotheses are carried that the source's display does not write -- item 11a's `hL2`
      junk-value guard, item 12's `hint` and `hbdd`, and the naming/regularity pair `hvel`/`hreg`.
      The conclusion is otherwise the source's, an inequality with a constant depending on
      `(d, q, sigma, b, s, lambda_1)` alone.
  - label: eq:P11-Cin
    declaration: Cin
    status: partial
    divergence: `sqrt (pi/2)` replaces the source's `sqrt (35 pi/256)` -- a majorant for the same
      time integral rather than its exact value -- and the `Csup` factor is this repository's
      explicit constant rather than `eq:P11-Csup`'s closed form. Both are explicit and both preserve
      the only properties any consumer reads: finiteness and independence of `T`, `eps`, `lambda`
      and the datum.
tags:
  - landau-damping
  - p11
  - gevrey
  - density-source
  - volterra
  - ennreal
---

# `thm:P11-initial` — the initial-layer density source is small (P11 item 14)

## Main theorems
- `jbr_rpow_two_mul` — `⟨t⟩^{2b} = (⟨t⟩^b)²`.
- `jbr_rpow_neg_five_sq` — `(⟨t⟩^{-5})² = ⟨t⟩^{-10}`.
- `lintegral_jbr_rpow_neg_ten_le` — **the time integral, with the packet's majorant**:
  `∫⁻_{(0,T]}⟨t⟩^{-10} ≤ π/2`, uniformly in `T` including `T ≤ 0`.
- `ofReal_iSup_le` — `ofReal (⨆ f) ≤ ⨆ ofReal ∘ f`, **unconditionally**, with no `BddAbove`.
- `tsum_kstar_le_tsum` — relaxing a mode sum from `kstar` to all of `ℤ^d` only increases it.
- `zero_le_sigma_add_b_add_five`, `lam1_pos`, `sstar_pos`, `sstar_lt_two` — the parameter facts
  this item needs and nothing in its import closure already carries. The three `P.s` facts it also
  spends are **not** re-declared: `0 < P.s` and `P.s <= 1` are `LandauDamping.s_pos` and
  `LandauDamping.s_le_one`, and `P.s < 2` is discharged inline (`Density.s_lt_two` exists, in
  `Gevrey/Density/EasyHeat.lean`, which this file does not import).
- `sobolevGevreyWeight_mono_exponent` — the Sobolev–Gevrey weight is monotone in its **Gevrey
  exponent**, at a fixed order and a nonnegative radius. General-purpose; see the compatibility
  note on its promotion debt.
- `bddAbove_weighted_fibre_s`, `integrable_weighted_fibre_sq_s` — item 12's `hbdd` and item 11b's
  `hL2`, weakened from the `s★` shape `Limit.InitialClass` exports to the `P.s` shape this chain
  now runs at. No constant.
- `CinAt`, `Cin` — **`eq:P11-Cin`** at a general Gevrey datum radius `mu`, and its value at the
  source's own `lambda_1` (which is the landed constant, unchanged); both with the majorant
  constant.
- `CinAt_pos`, `Cin_pos` — those two constants are positive under `d < 2q` and `0 <= mu`.
- `CinAt_le_Cin` — the datum radius only makes the constant smaller: `Gamma_*` and `C_sup` are
  both nondecreasing in it (`FieldTrace.GammaStar_mono_mu`, `FieldTrace.Csup_mono_mu`), so R11
  Part A's reduced-radius estimate implies the landed `lambda_1` one verbatim.
- `Nb_Hin_le` — **`thm:P11-initial` (`eq:P11-initial`), the deliverable.**

## Mathematical role
`N_b[H^in](T) ≤ C_in·ε₀` with `C_in` independent of `T`, of `ε`, of `λ` and of the datum. This is the
packet's first deliverable and what items 11–13 exist for. Per mode `k ≠ 0` and time `t`: item 13
turns `⟨t⟩^b𝒜(t;k,kt)` into `𝖣^♯(k,kt)⟨t⟩^{-5}`; item 12 strips the regularizer; the `t`-integral
factors off against `π/2`; the mode sum is relaxed from `kstar` to `ℤ^d`; item 11b and
`SmallData.budget` finish.

## Compatibility notes

**The constant uses a majorant, by decision.** `eq:P11-Cin` carries `√(35π/256)`, the exact value of
`∫_0^∞⟨t⟩^{-10}`. This file uses `√(π/2)`, from the already-landed `setIntegral_jbr_rpow_neg_two_le`
(built for item 21's column bound) after `⟨t⟩^{-10} ≤ ⟨t⟩^{-2}`. The exact value needs a Wallis-type
reduction that this repository does not have, and **no consumer of `C_in` reads its value** — only
finiteness and independence of `T`, `ε`, `λ` and the datum, all of which the majorant preserves. Same
precedent as `C_sup`'s constant. Recorded as a `divergence:` row rather than absorbed.

**The `kstar → ℤ^d` relaxation must come last, and the landed `Nb_le_NbAll` cannot do it.** Item 13
needs `k ≠ 0` — at `k = 0` the time-bracket domination `⟨t⟩ ≤ ⟨k,kt⟩` is false for `t > 0` — so the
`k = 0` mode has no pointwise bound to contribute. The relaxation therefore happens *after* the
per-mode estimate, on the already-bounded summand, which is what `tsum_kstar_le_tsum` does.
`Nb_le_NbAll` relaxes before the estimate and so is unusable here.

**`ofReal_iSup_le` is the seam between items 12 and 11b, and it needs no boundedness.** Item 12
concludes with a **real** `⨆` (junk value `0` when unbounded); item 11b's hypothesis is an
`ℝ≥0∞`-valued `⨆` (no junk value). The inequality `ofReal (⨆ f) ≤ ⨆ ofReal ∘ f` holds
unconditionally: if the family is unbounded the left side is `ofReal 0 = 0`, and if it is bounded then
`U.toReal` is an upper bound for the family. So item 12's `hbdd` does **not** have to be threaded
through the seam — which it would have to be under the obvious `BddAbove`-based argument.

**`0 < T` is not needed and is omitted**, unlike the blueprint's signature: the time window
`Ioc 0 T` is empty at `T ≤ 0` and `lintegral_jbr_rpow_neg_ten_le` covers that case uniformly. A
strengthening.

**`hHin` is a naming hypothesis, not a definition.** `H^in` is an abstract mode function *named* by
its formula, which is what makes this item independent of whether the regularizer `m` is `σ_ε` or
`Π_ε`, and hence independent of slice 3's repair. Slice 3 instantiates it twice.

**The whole chain runs at the source's exponent `P.s`, since 2026-09-04**
(`MATH-MAIN-same-exponent`, R2 Stage A). `SmallData`/`gevreyNormSharp` were retyped from `P.sstar`
to `P.s` in `Gevrey/InitialBounds.lean`; that broke this file, because the proof multiplies
`SmallData`'s budget against item 11b's output, which was at `s★`. The resolution moves the chain
rather than bridging between exponents:

* item 13 (`Density.jbr_rpow_mul_streamSymbolA_le_sharp`) is now stated at `P.s` and is **strictly
  stronger** than the `s★` form it replaces — its only Gevrey step was `λ(t) ≤ λ₁`, and the extra
  `⟨K⟩^s ≤ ⟨K⟩^{s★}` widening it used to spend was never needed;
* items 11b/12 (`FieldTrace.tsum_fiber_sup_le`, `Density.sup_conv_le_of_symbol_le`) were already
  generic over any exponent in `(0,1]`, so `P.s` costs nothing there;
* `hbdd`/`hL2` are still taken at `s★` (the shape `Limit.InitialClass` exports for the packets that
  read the datum envelope at `s★`) and weakened internally, for free, by
  `bddAbove_weighted_fibre_s`/`integrable_weighted_fibre_sq_s`;
* `hreg` had to move to `P.s` in the statement. Item 11b applies the Sobolev sup-embedding to the
  *weighted* fibre, so `S3RegX` must sit at the conclusion's own weight, and `S3RegX`'s
  `Integrable`/`MemLp` conjuncts are conditions on iterated coordinate derivatives — changing the
  weight inside them is a Leibniz/Faà-di-Bruno development, not a free domination in either
  direction. This is the one place the retype propagates upward, through
  `Gevrey/GlobalClosure/Data.lean`'s `GlobalData13.hregin` to `Limit.InitialClass.hregin`; it
  *weakens* those classes, since `W_{·,λ₁,s} ≤ W_{·,λ₁,s★}` pointwise.
- **`hL2`/`hbdd` moved too, on the same day, in R2 Stage C.** `Nb_Hin_le` used to take them at `s★`
  and weaken them on entry with `integrable_weighted_fibre_sq_s` / `bddAbove_weighted_fibre_s`;
  `Limit.InitialClass.hL2in`/`hbddin` and `GlobalData13.hL2in`/`hbddin` are now stated at `P.s`, so
  the theorem takes them at `P.s` and that step is gone. The two transfer lemmas are kept as the
  recorded certificate that the retype only *weakens* the datum classes — nothing else in the tree
  proves that — and are no longer applied on the `N_b[H^in]` path.

`Cin` moved to `P.s` with the chain. No consumer reads its value, so that is invisible downstream.

**`sobolevGevreyWeight_mono_exponent` is general-purpose and is parked here.** It is the exponent
companion of the base's `sobolevGevreyWeight_mono_sigma`/`_mono_lam` and belongs beside them in
`AnalysisBase/HarmonicAnalysis/Cylinder/Multiplier/Weight.lean`; it is kept in this file only
because editing the base rebuilds both trees. Promotion is registered as
`DEBT-R2-weight-mono-exponent`.

**Why this page is `status: partial`.** `hvel`, `hreg`, `hL2`, `hint` and `hbdd` are undischarged
here: slice 3 supplies them when it instantiates `H^in` at the two concrete regularizers. `SmallData`
is not in that list — it is the source's own smallness assumption on the datum, and the item is meant
to be conditional on it.

## Downstream users
Item 29's two instantiations (slice 3), and through them `thm:P11-assembly-flat` (item 30).

## R11 Part A -- `thm:P11-initial` at a parameter datum radius (2026-09-11)

`Nb_Hin_le` gained `{lam' : R} (hlamlo : lam P 0 <= lam') (hlamhi : lam' <= P.lam1)` and reads its
three datum hypotheses `hreg`/`hL2`/`hbdd` at `lam'`. **Its conclusion is unchanged**: the
constant is still `Cin d (floor P.m) P`, which is now the abbreviation
`CinAt d (floor P.m) P P.lam1`, and `CinAt_le_Cin` returns the reduced-radius estimate to it
because both `GammaStar` and `Csup` are nondecreasing in the Gevrey radius
(`FieldTrace.GammaStar_mono_mu`, `FieldTrace.Csup_mono_mu`). So **no consumer's statement moves**,
and the reduced-radius form is strictly stronger than the landed one.

The one real edit inside the proof is `hbudget`: `SmallData`/`gevreyNormSharp` stay at `lambda_1`
(`Gevrey/InitialBounds.lean` is deliberately untouched), so the `lam'`-typed requirement is
dominated by the `lambda_1`-typed budget through
`CylinderFourier.weightedCoeffSq_mono_weight` composed with
`CylinderFourier.sobolevGevreyWeight_mono_lam`. That direction is what makes the bridge run at
all, and it is why the datum radius must sit **below** `lambda_1`.

## R12 Packet B radius migration (2026-09-13)

The theorem now reads SmallDataAt P mu directly under lam P 0 <= lam' <= mu <= P.lam1. The profile fields remain at lam'; mu <= P.lam1 preserves the published Cin constant. No full-radius smallness bridge is used.
