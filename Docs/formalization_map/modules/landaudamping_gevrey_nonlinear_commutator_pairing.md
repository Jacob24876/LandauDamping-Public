---
module_path: LandauDamping/Gevrey/Nonlinear/Commutator/Pairing.lean
import_path: LandauDamping.Gevrey.Nonlinear.Commutator.Pairing
namespace: LandauDamping.Nonlinear
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: cor:P08-maincomm
    declaration: commutatorMajorant
    status: proved
    divergence: the first display of the corollary's proof, summand by summand -- the nonnegative
      majorant of the pairing integrand. It is the Region-II estimate's integrand without the
      indicator, which is what makes the region split a comparison between named objects.
  - label: cor:P08-maincomm
    declaration: enorm_field_dot_dtSymbol_le
    status: proved
    divergence: the vector-contraction step the proof records, Cauchy-Schwarz for the Hermitian dot
      product on `C^d` against the transport symbol, where the phase of modulus one is discarded.
  - label: cor:P08-maincomm
    declaration: enorm_mul_enorm_summand_le
    status: proved
    divergence: the assembly of the previous two into the majorant: the weighted first factor is
      exactly the Gevrey majorant, the weight difference is a single nonnegative scalar, and the
      transport factor is bounded by the field modulus times the derivative factor.
tags:
  - landau-damping
  - gevrey
  - commutator
  - plancherel
  - source-normalized
  - cauchy-schwarz
  - harmonic-analysis
---

# P08 slice 9, item 66 (first half) -- the majorant of the commutator integrand

`cor:P08-maincomm`'s estimate opens with "by `lem:P08-isometry` and `eq:P08-commfourier`, then the
triangle inequality in the sum and the integral". The isometry step turns the physical pairing into a
nonnegative lattice sum of velocity integrals; this module is what is left of that sentence once the
step itself moved to the base library -- the vector contraction against the transport symbol, the
majorant of the resulting integrand, and the summand bound the four trilinear estimates are applied
to.

## Main definitions

- `commutatorMajorant` -- the pointwise nonnegative majorant of the pairing integrand: the weighted first factor, the field modulus, the derivative factor, the modulus of the weight difference, and the shifted coefficient modulus.

## Main theorems

- `enorm_field_dot_dtSymbol_le` -- the source's Cauchy-Schwarz contraction of the field vector against the transport symbol.
- `measurable_commutatorMajorant` -- measurability of the majorant in the velocity frequency, spending only the source's own measurability of the data.
- `enorm_mul_enorm_summand_le` -- the summand of the pairing integrand bounded by the majorant.

## Mathematical role

### The normalization is proved, not assumed -- and the proof is now the base library's

The source's Plancherel has constant `1`, but only in its own normalization: position over the box
of total mass `(2 pi)^d`, velocity frequency in the source's variable. The repository's cylinder
carries mass-one Haar and the Mathlib frequency convention, and the two differ by exactly `(2 pi)^n`
on the velocity leg. The base library recorded this for the **norm** only; the pairing needs it for
the **inner product**, and that lemma was proved rather than waved at, by the same frequency dilation
the base library uses on the diagonal. That is why the estimate one level up carries a visible
`(2 pi)^d` on its left-hand side: both sides of that display are then in one normalization, since the
norms on its right are the coefficient norms.

As of 2026-08-10 the lemma itself lives in
`AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Pairing.lean` -- see the section on what
left, below -- and the two powers of `2 pi` are kept apart there, where a future consumer off the
diagonal will meet them.

### Why the bound is stated against arbitrary representing families

Every statement of this slice is pointwise in the frequency pair, because the shifted frequencies of
the commutator display are null sets for an `Lp` class. The isometry step therefore takes two
families and only asks that each represent its coefficient field almost everywhere on each mode --
which the standing regularity supplies through the base library's coefficient-integral
identification. Nothing new about `Lp` representatives is needed at the call site.

### The phase of the transport symbol

The transport factor is a field vector contracted against the `D_t` symbol, whose components are `i`
times a real. Cauchy-Schwarz on `C^d` gives the field modulus times the vector norm, and the phase of
modulus one is what leaves the bare derivative factor that all three consumed estimates carry.

## Downstream users

`Gevrey/Nonlinear/Commutator/RegionSplit.lean` (the majorant and its measurability),
`Gevrey/Nonlinear/Commutator.lean` (item 66).

## Compatibility notes

The `[0,infinity]` discipline of gate G6-A is unbroken here: no summability hypothesis, no
integrability hypothesis, and infinity is a legitimate value of the right-hand side. The only
hypotheses in this module are the two a.e.-representation facts and, for measurability, the source's
own measurability of the coefficient family.

## What left on 2026-08-10

<a id="PROM-P08-srcplancherel"></a>**`PROM-P08-srcplancherel` is delivered.** Four declarations were
promoted to `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Pairing.lean`, unchanged and
under the same names, in one atomic cross-repository change; this file imports that module and every
call site in `Commutator/RegionSplit.lean` and `Decomposition/L2.lean` reads exactly as it did. Until
that date they were declared here, in a `CylinderFourier` namespace block above the
`LandauDamping.Nonlinear` one, and this page's `## Main theorems` list and `## Deferred tasks` section
carried them:

- `srcCoeff_sub` -- subtractivity of the source-normalized coefficient, the base library's additivity
  lemma at a difference;
- `integral_conj_srcCoeff_slice` -- each velocity slice of the source-normalized pairing is the
  dilated repository slice, with no integrability hypothesis;
- `plancherel_inner_sourceNormalized` -- `lem:P08-isometry` in inner-product form, with the
  normalization constant explicit;
- `twoPiPow_mul_enorm_inner_le_tsum_lintegral` -- the isometry step as the estimate uses it: the
  pairing modulus bounded by the sum-integral of the product of coefficient moduli, unconditionally
  in `[0,infinity]`.

The two `alignment:` rows for the first and last of those, both against `lem:P08-isometry` and both
`proved`, went with the code. **`lem:P08-isometry` is still claimed in this repository**, by
`ennGevreyMajorant_eq_enorm_weightMul` on `landaudamping_gevrey_nonlinear_commutator.md`; and
`AnalysisBase`'s own module page records both divergences in prose, under that repository's
source-label exemption. Checked rather than assumed: the label was enumerated across the front matter
of every page in this directory before the rows were removed.

The gap the promoted module fills was measured, not assumed: `AnalysisBase`'s
`SourceNormalized/Coefficient.lean` proved only the **diagonal** -- `tsum_integral_norm_sq_srcCoeff`,
`tsum_lintegral_enorm_sq_srcCoeff`, `plancherel_sourceNormalized` -- with no polarized or
inner-product source-normalized form anywhere, and no `srcCoeff_sub` (only `_add` and `_smul`).
Re-checked at the audit rather than taken on trust, since "not in the base library" was wrong three
times out of three in Phase 3.

**A caveat that travelled with the promotion, and that item 74 must not lose.** The two powers of
`2 pi` are conceptually distinct: the torus mass gives `(2 pi)^d` and the frequency dilation of
`srcCoeff` gives `(2 pi)^n`. They coincide in P08 only because it runs at `n = d`.
`plancherel_inner_sourceNormalized` correctly carries `(2 pi)^n`; the `d` in item 66's `(2 pi)^d` is
**not** dimension-agnostic, and a consumer that generalizes off the diagonal must keep the two apart.
That paragraph is reproduced on the destination module's page.

## Deferred tasks

None.

No `sorry`/`admit`/`axiom`.
