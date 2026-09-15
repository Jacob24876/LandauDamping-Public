---
module_path: LandauDamping/Gevrey/Nonlinear/Regions.lean
import_path: LandauDamping.Gevrey.Nonlinear.Regions
namespace: LandauDamping.Nonlinear, CylinderFourier, LandauDamping
dependency_layer: Asymptotics
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: lem:P08-Zlower
    declaration: mixedBracket_onLine_sq_sub_jbr_sq
    status: proved
    divergence: the identity half of `eq:P08-Zlower` only; the inequality and the nonpositive-power
      clause are the next two rows.
  - label: lem:P08-Zlower
    declaration: jbr_le_mixedBracket_onLine
    status: proved
    divergence: the inequality half of `eq:P08-Zlower`, with `l != 0` carried as an explicit
      hypothesis rather than as P01's index convention -- the statement is false at the zero mode.
  - label: lem:P08-Zlower
    declaration: mixedBracket_onLine_rpow_le_jbr_rpow
    status: proved
    divergence: the final clause of `eq:P08-Zlower`, at a real (rpow) exponent, with `l != 0`
      explicit.
  - label: lem:P08-Dt
    declaration: norm_sub_smul_le_jbr_mul_mixedBracket
    status: proved
    divergence: the second half of `eq:P08-Dt`, and it is proved for every real `t` where the
      source states nonnegative `t`, since the sign of `t` is not consumed.
  - label: lem:P08-Dt
    declaration: norm_sub_smul_le_jbr_mul_mixedBracket_shifted
    status: proved
    divergence: the first half of `eq:P08-Dt`, likewise for every real `t`.
  - label: lem:P08-regionI
    declaration: regionI_sobolevGevreyWeight_le
    status: proved
    divergence: stronger than the source on two axes, both because neither is consumed: proved for
      every real `t` where the source states nonnegative `t`, and under `0 <= lam` where the source
      has `lambda(t) > 0`.
  - label: lem:P08-regionII
    declaration: regionII_sobolevGevreyWeight_le
    status: proved
    divergence: same two strengthenings as `regionI_sobolevGevreyWeight_le` -- every real `t`, and
      `0 <= lam` for the source's `lambda(t) > 0`.
  - label: lem:P08-split-s
    declaration: mixedBracket_rpow_split_regionII
    status: proved
    divergence: same two strengthenings as `regionI_sobolevGevreyWeight_le`.
  - label: lem:P08-core
    declaration: abs_sobolevGevreyWeight_sub_commutator_le
    status: proved
    divergence: the same statement as the repository's `abs_symbolB_sub_commutator_le`, with the
      four sign conditions `0 <= lam`, `0 < s < 1`, `0 <= sigma` free hypotheses instead of derived
      from an `LDParameters` -- which is a strengthening, not a weakening, and is the point of the
      row (`LDParameters` bundles `m > d/2`, the dependency the source forbids). Also proved for
      every real `t`, as the four rows above are.
  - label: lem:P08-core
    declaration: abs_symbolB_sub_commutator_le'
    status: proved
    divergence: the `LDParameters` reading of `eq:P08-core`, derived from the bare statement above;
      it exists for callers who already hold an `LDParameters` and is the only declaration in the
      P08 layer that mentions one. Note what it costs: this is statement-identical to the
      pre-existing `Commutator.abs_symbolB_sub_commutator_le`, so the repository holds **two**
      declarations of this estimate, each derived separately from `symbolBE_commutator_core`. That
      duplication is the accepted price of keeping the P08 layer free of `LDParameters` without
      editing `Commutator/FieldBridge.lean`; it is not forced.
tags:
  - landau-damping
  - gevrey
  - japanese-bracket
  - commutator
  - frequency-regions
  - asymptotics
  - d1-promotion-candidate
---

# P08 slice 1 -- the on-line bracket lower bound, the two regions, and the bare commutator core

Pure scalar geometry of the mixed Japanese bracket at the P08 commutator configuration
`X = (k, eta)`, `Y = (k - l, eta - t*l)`, `Z = (l, t*l)` with `X = Y + Z`, plus the bare-parameter
restatement of the Gevrey commutator core estimate.

## Main definitions

None. Every declaration is a theorem.

## Main theorems

- `latticeToEuclidean_sub` -- additivity of the lattice embedding, so that `Y + Z = X` is visible on the lattice slot.
- `mixedBracket_neg` -- **evenness of the mixed bracket**, absent from `AnalysisBase`; everything in `lem:P08-real` will factor through it.
- `abs_mixedBracket_sub_le` -- the `mixedBracket` twin of `abs_jbr_sub_le`, also absent from `AnalysisBase`.
- `mixedBracket_onLine_sq_sub_jbr_sq` -- `eq:P08-Zlower`'s identity, `<l,tl>^2 - <t>^2 = (|l|^2-1)<t>^2 + 1`.
- `jbr_le_mixedBracket_onLine` -- `<t> <= <l,tl>` for `l != 0`. **False at `l = 0`.**
- `mixedBracket_onLine_rpow_le_jbr_rpow` -- the nonpositive-power reversal; the single source of the `<t>^{-kappa}` refund of `eq:P08-T3lem`/`eq:P08-T4lem`.
- `norm_sub_smul_le_jbr_mul_mixedBracket` -- `eq:P08-Dt`, second half.
- `norm_sub_smul_le_jbr_mul_mixedBracket_shifted` -- `eq:P08-Dt`, first half; the cancellation `(eta - t*l) - t*(k-l) = eta - t*k` is why the symbol of `D_t` is `l`-independent.
- `mixedBracket_le_shifted_add_onLine`, `exp_mixedBracket_rpow_le_mul`, `regionII_mixedBracket_bounds` -- the three shared steps of the two region estimates; the last is `eq:P08-regionII-brackets` on its own, because `lem:P08-split-s` consumes it.
- `regionI_sobolevGevreyWeight_le` -- `eq:P08-regionI`, both conclusions.
- `regionII_sobolevGevreyWeight_le` -- `eq:P08-regionII`, all three conclusions.
- `mixedBracket_rpow_split_regionII` -- `eq:P08-split-s`, the only symmetric weight distribution in the packet and the sole source of the `D(t)` term of `eq:P08-main`.
- `symbolBE_mixedEmbed_eq_sobolevGevreyWeight` -- the bridge from `Commutator/Core.lean`'s abstract engine to the base weight at Sobolev order `sigma+1`.
- `profileDerivConst_pos` -- positivity of `C_{s,sigma}`.
- `abs_sobolevGevreyWeight_sub_commutator_le` -- **`eq:P08-core` over free parameters.** The whole reason this module exists.
- `abs_symbolB_sub_commutator_le'` -- the `LDParameters` corollary.

## Mathematical role

`l != 0` is load-bearing and is `rem:P08-ellnonzero`. Inside P08's proof the restriction is forced
by a *theorem* -- `FieldTrace.fieldCoeff_zero`, i.e. `E_eps(t,0) = 0` -- not by an index
convention, and a formalization that let `l` range over all of `Z^d` and noticed the vanishing
later would lose every power of `<t>`. The hypothesis is therefore explicit on each of the three
statements that need it, never spelled `rho 0 = 0` here and a subtype sum there.

`regionI`/`regionII` are the frequency split of `cor:P08-maincomm`: Region I is where the field
frequency dominates and the weight transfers onto `Z`; Region II is the commutator regime, where
`eq:P08-core` applies because its support hypothesis `<Z> <= <Y>/8` is exactly Region II's
defining inequality.

## Downstream users

`Gevrey/Nonlinear/Constants.lean` (`profileDerivConst_pos` feeds `M1_pos`/`M2_pos`),
`Gevrey/Nonlinear/Estimates.lean` (the four trilinear estimates, which is where the two weight
comparisons are spent) and `Gevrey/Nonlinear/Commutator/RegionSplit.lean` (the region split of
`cor:P08-maincomm`, which is where the two regions are used as *complementary* rather than one at a
time). What remains unlanded downstream is items 69-75; see the shell docstring of
`LandauDamping/Gevrey/Nonlinear.lean`. Items 67 and 68 landed 2026-08-07; item 67 does not consume
this module, and item 68 consumes only `norm_sub_smul_le_jbr_mul_mixedBracket_shifted`
(`lem:P08-Dt`) from it, not either region comparison.

## Compatibility notes

The blueprint places `mixedBracket_neg` (its item 53a) in slice 6 and `abs_mixedBracket_sub_le`
(item 7a) in slice 1. Both are here, because `abs_mixedBracket_sub_le` needs evenness to
symmetrize its two triangle inequalities. Same statements, earlier file.

The blueprint offers item 10 in two forms and recommends re-proving the existing
`abs_symbolB_sub_commutator_le` in place from the bare statement. The primed corollary is landed
instead -- the blueprint's own primary spelling.

**CORRECTED 2026-08-05, at the P08 audit.** This section previously said the in-place variant "is
not available" because "the bare statement needs `jbr_mixedEmbed` and `mixedEmbed_add`, which live
in `Commutator/FieldBridge.lean`, so an in-place re-proof would be an import cycle". **That reason
was wrong, and it was the wrong shape of reason.** Both ingredients live in `FieldBridge.lean`
*itself*, beside the unprimed declaration -- which is exactly why the bare statement could be
placed there and the unprimed one re-proved from it, with no import change and no cycle. The
accurate account: the in-place variant is available, it was not taken because it edits a module
outside this packet, and the price of not taking it is that the repository now holds **two
statement-identical declarations** of the `LDParameters` form of `eq:P08-core`, each with its own
derivation from `symbolBE_commutator_core` (the four sign-condition steps are duplicated verbatim).
That is a defensible layering choice and a real drift surface; it is not a necessity.

`profileDerivConst_pos` carries `hsigma` without consuming it (`max s (sigma+1) >= s > 0` needs no
sign on `sigma`), and `Pconst` in slice 2 carries `s` without consuming it; both suppress
`linter.unusedVariables` locally with the reason in the docstring, following the
`gevrey_rpow_mul_le_exp` precedent.

## Deferred tasks

Promotion (register entries `M-batch`, `PROM-P08-base` group (a)): items 1-8 and 11 carry **no
Landau-damping content** and are proposed for `AnalysisBase`'s `Multiplier/Bracket.lean` and a new
`Multiplier/Regions.lean`. `mixedBracket_neg` and `abs_mixedBracket_sub_le` are measured
`AnalysisBase` gaps and belong there outright. Items 9-10 stay here, because `profileDerivConst`
and `symbolBE` do. No `sorry`/`admit`/`axiom`.
