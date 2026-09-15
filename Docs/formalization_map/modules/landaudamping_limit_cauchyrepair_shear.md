---
module_path: LandauDamping/Limit/CauchyRepair/Shear.lean
import_path: LandauDamping.Limit.CauchyRepair.Shear
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15a-cauchy-repair
alignment:
  - label: eq:P15a-divfree
    declaration: shearDot_dtSymbol_termwise
    status: proved
  - label: eq:P15a-divfree
    declaration: shearDot_dt_eq_shearDtDot
    status: partial
    divergence: "The blueprint's item 4 displays the right-hand side as `(sum_j p_j(k,eta)) *
      shearDot t E (fun _ => w) k eta`, which is a scalar-for-vector slip and is FALSE for `d > 1`:
      `sum_j E(l)_j p_j` is not `(sum_j p_j)(sum_j E(l)_j)`. The landed statement keeps the two
      indices paired, as the dot product `E . D_t` requires, so the right-hand side is
      `shearDtDot t E w` -- the coefficient field of `D_t . (Phi w)` in divergence form. This is
      the intended content of `lem:P15a-divfree` (`Phi . D_t w = D_t . (Phi w)`) and is what every
      consumer needs; the divergence is against the blueprint's display, not against the tex."
  - label: eq:P15a-exact-cancel
    declaration: commCoeff
    status: proved
  - label: eq:P15a-exact-cancel
    declaration: sobolevWeight_shearDot_dt_eq
    status: partial
    divergence: "Two pointwise summability hypotheses are added. The tex calls this display
      'bookkeeping, not a claim' and states it with no side condition; the identity is indeed
      termwise, but splitting one `tsum` into two requires `Summable.tsum_add`, so absolute
      convergence of each half at the point `(k, eta)` is carried explicitly. A `tsum` of a
      non-summable family is Mathlib's junk value `0`, so the hypotheses are needed for the
      statement to be true, not merely to prove it."
  - label: F1
    status: not-formalized
    divergence: "Flag `F1` -- the `v^beta` extension the tex says is 'described but not carried
      out symbol-by-symbol' -- is NOT discharged. The blueprint assigns `F1` to item 9,
      `shearDot_dt_moment`, the single affine Leibniz remainder of the streaming symbol, and that
      declaration is not landed: register entry `MATH-P15a-moment-leibniz`, blocked on complex-scalar
      linearity of `iteratedCoordDerivX`. The blueprint's faithfulness note for item 9 reads
      'flag `F1` is discharged, not deferred'; that is what did NOT happen, and the row is carried
      as `not-formalized` so the flag cannot read as covered by a neighbouring declaration.
      `isVelocityMomentFamily_shearDot` is the moment-class CLOSURE (blueprint item 8, which carries
      no source label) and is a different statement -- see its own row -- so it does not cover `F1`
      either. Items 24 and 26, item 9's two intended consumers, landed in a narrowed `alpha`-sum
      form that does not need it, which removes the pressure to close `F1` without closing it."
  - label: rem:P15a-vbeta-Jeps
    declaration: isVelocityMomentFamily_shearDot
    status: partial
    divergence: "The source's closure claim is unconditional; the Lean statement carries one
      explicit license, `hcomm`, the term-by-term differentiation of the lattice `l`-sum. That step
      is differentiation under an infinite series and genuinely needs a summable uniform bound on
      the iterated derivatives (Mathlib's `contDiff_tsum` / `iteratedFDeriv_tsum`); without it the
      `tsum` is the junk value `0` on the divergent branch and no derivative identity holds there.
      The *translation* half of the blueprint's sketch is PROVED, not assumed, from the landed
      `FieldTrace.iteratedCoordDerivX_translation` plus `ha` and a `ContDiff` regularity
      hypothesis, so `hcomm` is the only license a consumer inherits. Register entry
      `MATH-P10-shear-momentderiv`; this is what `GATE-E` of
      `_formalization/p10_regprofile_coefficient_carrier.blueprint.md` reads."
tags:
  - landau-damping
  - p15a
  - fourier
  - shear-convolution
---

# `LandauDamping/Limit/CauchyRepair/Shear.lean`

P15a Layer A: the sheared product algebra — the coefficient-side form of multiplication by a
free-transport pullback field, and the two identities that make `lem:P15a-divfree` and
`lem:P15a-exact-cancel` bookkeeping rather than analysis.

## Main definitions

- `shearDot` — the sheared product `Phi . u` in coefficients,
  `(k,eta) |-> sum_l sum_j E(l)_j u_j(k-l, eta - t.l)`; a `tsum`, hence total.
- `shearDtDot` — the coefficient field of `D_t . (Phi w)`, the streaming divergence of the sheared
  product, with the symbol at the **outer** frequency.
- `commCoeff` — `eq:P15a-exact-cancel`'s `C[w]`, the commutator coefficient
  `sum_l sum_j E(l)_j p_j(k,eta) (<k,eta>^q - <k-l, eta-t.l>^q) w(k-l, eta-t.l)`.

## Main theorems

- `shearDot_apply`, `shearDtDot_apply`, `commCoeff_apply` — the three unfolding lemmas.
- `shearDot_scalar` — the scalar slice: when every component of `u` is the same field, the `j`-sum
  collapses onto the coefficients.
- `shearDot_dtSymbol_termwise` — `eq:P15a-divfree` termwise: the streaming symbol may be moved from
  the inner (shifted) frequency to the outer one inside every term, which **is** the
  divergence-free identity in Fourier variables (the landed `Nonlinear.dtSymbol_shift`).
- `shearDot_dt_eq_shearDtDot` — `eq:P15a-divfree` assembled, `Phi . D_t w = D_t . (Phi w)`. See the
  divergence row: the blueprint's displayed form of this item is false for `d > 1`.
- `sobolevWeight_shearDot_dt_eq` — `eq:P15a-exact-cancel`'s split: multiplying by `<k,eta>^q` and
  moving the symbol inside the shear costs exactly the commutator.
- `aestronglyMeasurable_shearDot` — the velocity fibres of a sheared product are a.e.-strongly
  measurable. Carries an a.e.-summability hypothesis; see Compatibility notes.
- `isVelocityMomentFamily_shearDot` — the velocity-moment class is closed under the sheared
  product, conditionally on one named license. **Read its docstring before answering `GATE-E` of
  the P10 regprofile blueprint.**

## Mathematical role

The tex works on the physical side, where `Phi = F[u]` is the free-transport pullback of a torus
field. Two of its displayed steps have no `L^2`-based meaning there (blueprint findings M2 and M3):
the pullback of a nonzero torus field is not square-integrable over `T^d x R^d`, and its joint
Fourier transform is a lattice-supported measure rather than a function. On the coefficient carrier
both difficulties are definitions rather than subtleties — multiplication by `Phi` **is** the
sheared lattice convolution, and the field enters only through its lattice coefficients.

The transport algebra then collapses: `D_t`'s symbol `i(eta - tk)` is invariant under the shear
shift, so `Phi . D_t w = D_t . (Phi w)` exactly, and `<grad>^q` and `D_t` are both multipliers.
Hence `C[w] = D_t([<grad>^q, Phi .]w)` — one derivative gained by the commutator, one spent by
`D_t`, net zero, which is the whole mechanism of `find:I` in one line.

## Downstream users

`Limit/CauchyRepair/Cancellation.lean` (items 10–12, the exact cancellation),
`Limit/CauchyRepair/Product.lean` (items 23–24, via `shearDot` and `shearDot_scalar`),
`Limit/CauchyRepair/Commutator.lean` (items 25–27, via `commCoeff` and `commCoeff_apply`) — all
landed — and, once
`MATH-P10-regprofile` closes, P15a Layer H and `Limit/Profile/` (blueprint
`_formalization/p10_regprofile_coefficient_carrier.blueprint.md`, whose `GATE-B` makes every module
of that packet depend on this one).

## Compatibility notes

- `shearDot`, `shearDtDot` and `commCoeff` are `tsum`s and therefore **total**: no summability is
  needed to write them, and each takes Mathlib's junk value `0` where the lattice family fails to
  be summable. Summability enters only where a sum is *split*
  (`sobolevWeight_shearDot_dt_eq`) or a fibre is measured (`aestronglyMeasurable_shearDot`), and is
  carried as a hypothesis exactly there.
- `aestronglyMeasurable_shearDot`'s a.e.-summability hypothesis is **not** removable by a better
  proof at this Mathlib version: measurability of a Banach-valued `tsum` is available only for
  `ℝ≥0∞`/`ℝ≥0` (`Measurable.ennreal_tsum`), and on the divergent branch the `tsum` is `0` while the
  partial sums do not converge to it. Discharging it at a consumer is free — each holds a summable
  `ℓ^1`-majorant, which is the shape `memLp_summable_and_mixedL2_le_of_enorm_le_shearConv` consumes.
- The file does **not** `open scoped ENNReal`, deliberately: `ENNReal`'s `∞` shadows the `ContDiff`
  smoothness index needed by `isVelocityMomentFamily_shearDot`. `open scoped ContDiff` is what
  supplies the right `∞`.
- Nothing here mentions a Landau-damping object except `Nonlinear.dtSymbol`, so the layer is a
  promotion candidate beside `Gevrey/Nonlinear/Decomposition/ShearSum.lean` — register entry
  `PROM-P15a-shear`. Not promoted in this packet.
- **`isVelocityMomentFamily_shearDot`'s row is filed under `rem:P15a-vbeta-Jeps`, not under `F1`.**
  Blueprint item 8 carries no `label:` at all, and the page previously filed its `hcomm` divergence
  under `F1` — which made the flag read as covered when the declaration the blueprint assigns it to
  (item 9, `shearDot_dt_moment`) is not landed. `rem:P15a-vbeta-Jeps` is the tex remark whose
  `v^beta` half this closure claim belongs to, so the divergence keeps a home while `F1` is recorded
  `not-formalized` in its own right. Corrected 2026-08-20.

## Deferred tasks

- Blueprint item 9 (`shearDot_dt_moment`, the affine `D_t`-vs-`v^alpha` Leibniz remainder) is
  **not landed** — register entry `MATH-P15a-moment-leibniz`. It needs an `iteratedCoordDerivX`
  const-multiplication lemma at a *complex*
  scalar; the landed `iteratedCoordDerivX_const_smul`
  (`Base/FieldTrace/PullbackField/ChainRule.lean:357`) is stated for a **real** scalar `c : ℝ` and
  the private `foldr_const_smul` behind it is not reusable, so `Complex.I` cannot be pulled through
  the fold. The route is a ~40-line `foldr` induction mirroring `foldr_const_smul`, off the landed
  `coordDerivX_const_mul` (`Base/FieldTrace/FieldBound/ModeDerivatives.lean:226`) and
  `contDiff_iteratedCoordDerivX`. **Its two intended consumers, blueprint items 24 and 26, have
  since landed** (`Limit/CauchyRepair/Product.lean`, `Limit/CauchyRepair/Commutator.lean`) — but in
  a narrowed form that does not use it: each is the plain `alpha`-indexed `Finset` sum of its
  underlying estimate over an *arbitrary* family, so no moment-class closure and no differentiation
  under the lattice sum is needed. Item 9 is therefore still unlanded and flag `F1` still open, and
  the entry's framing must not be read as "no consumer exists": the consumers exist and were
  satisfied by weakening what they claim. `deferrals.yaml` was restated on 2026-08-20 for exactly
  that reason.
- `isVelocityMomentFamily_shearDot`'s `hcomm` license is register entry
  `MATH-P10-shear-momentderiv`, to be discharged from the standing energy
  (`bareFieldCoeff_l1_le_xlowNorm` plus a sup bound on the moment fibres) rather than carried.
