---
module_path: LandauDamping/Gevrey/Nonlinear/Estimates/Majorants.lean
import_path: LandauDamping.Gevrey.Nonlinear.Estimates.Majorants
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-normnotation
    declaration: ennGevreyMajorant
    status: proved
    divergence: the weight family the four trilinear estimates are stated in, as an
      extended-nonnegative majorant; `eq:P08-normnotation`'s two norms are its mixed `l^2 L^2` norm
      at the two exponents identified by `ennGevreyMajorant_symbolB` and
      `ennGevreyMajorant_bracket_half`.
  - label: eq:P08-normnotation
    declaration: ennGevreyMajorant_symbolB
    status: proved
    divergence: the certificate that the family at Sobolev exponent `sigma+1` is the outer
      multiplier times the coefficient modulus, i.e. that its mixed norm is the first of the
      display's two norms.
  - label: eq:P08-normnotation
    declaration: ennGevreyMajorant_bracket_half
    status: proved
    divergence: the certificate for the display's second norm, the one carrying the half-power of
      the bracket.
  - label: lem:P08-P05
    declaration: tsum_lintegral_l1G_le
    status: proved
    divergence: the Region-I application of `eq:P08-T2` at P08's own transport shift, with the
      bracket weight absorbed into the outer-multiplier norm; the shift instantiation is the first
      use of the free per-mode shift the base library's trilinear layer carries.
  - label: lem:P08-P05
    declaration: tsum_lintegral_l1H_le
    status: proved
    divergence: the corresponding application of `eq:P08-T1`, with both fibre exponents free so
      that the two summands of `eq:P08-T4lem` reuse it.
tags:
  - landau-damping
  - gevrey
  - trilinear
  - majorant
  - ennreal
  - asymptotics
---

# P08 slice 8, shared layer -- the majorants of the four trilinear estimates and their two norms

`eq:P08-normnotation` fixes the two norms the four trilinear estimates are stated in, and each
estimate's proof feeds the trilinear core a *nonnegative majorant* of the true integrand built from
the same weight family. This module is the one place that family is named, and the one place the two
core variants are applied.

## Main definitions

- `ennGevreyMajorant` -- the extended-nonnegative Gevrey majorant, a bracket power times the Gevrey exponential times the coefficient modulus. Four instances cover all the slots the packet needs.

## Main theorems

- `ofReal_mul_enorm` -- the workhorse turning a nonnegative scalar times an extended norm into a single extended-nonnegative scalar.
- `ennGevreyMajorant_eq_ofReal` -- the majorant collapsed into a single extended-nonnegative scalar.
- `ennGevreyMajorant_symbolB`, `ennGevreyMajorant_bracket_half` -- the two certificates that the mixed norms of the family at exponents `sigma+1` and `sigma+1+s/2` **are** `eq:P08-normnotation`'s two norms.
- `measurable_ennGevreyMajorant` -- measurability of a majorant fibre, spending exactly the source's own measurability hypothesis on the data.
- `latticeBracket_rpow_le_mixedBracket_rpow` -- the lattice bracket power dominated by a mixed bracket power of at least the same order.
- `ennWeightedMixedL2_ennGevreyMajorant_le` -- **the single Region-I weight absorption**, covering both absorptions in the packet.
- `one_le_qOrder`, `qOrder_nonneg` -- the summability order as a real exponent.
- `tsum_lintegral_l1G_le` -- the Region-I core application, `eq:P08-T2`.
- `tsum_lintegral_l1H_le` -- the Region-II and derivative core application, `eq:P08-T1`.

## Mathematical role

Factoring the two core applications out is what makes correction C6 a type error rather than a
judgement call, and what reduces each of the four estimates to "pointwise majorant, one named
application lemma, one field-factor bound, constant arithmetic".

**One weight family covers four slots.** At Sobolev exponent `sigma+1` the majorant is the outer
multiplier times the coefficient modulus, the first slot of every estimate and the shifted slot in
Region II; at `sigma+1+s/2` it is the half-bracket-weighted version, the two slots of the second
summand of the Region-II commutator estimate; at exponent zero it is the shifted slot of Region I in
the no-derivative estimate; at exponent one the shifted slot of the Region-I estimate with the outer
multiplier at the unshifted frequency. Both weight absorptions in the packet are the single lemma at
exponents zero and one.

## Downstream users

`Gevrey/Nonlinear/Estimates.lean` (all four trilinear estimates).

## Compatibility notes

**Correction C6 is enforced by the hypothesis shapes.** The two application lemmas take
*incompatible* hypotheses on the lattice symbol: the Region-I lemma wants a bound on its plain `l^2`
mass, the Region-II lemma a bound on its bracket-weighted mass. Feeding a Region-I symbol, which
carries no bracket weight, to the Region-II lemma therefore demands a bound on the density in a norm
one bracket order higher than anything the packet supplies -- which is exactly the content of the
correction. No `gcongr` selects a variant anywhere in this layer or its consumers.

**The transport shift.** The base library's trilinear layer keeps the velocity shift as a free
per-mode family and nothing in either repository had instantiated it. These two lemmas hard-code
P08's own shift, so the instantiation happens once here rather than at each of the four call sites;
shift invariance of the fibre mass is hypothesis-free.

**No measurable sets.** The estimates that consume these lemmas bound their integrand pointwise, so
neither this layer nor its consumers ever needs measurability of a frequency region.

## Deferred tasks

`ennGevreyMajorant` and its algebra are P08-specific (they mention the Gevrey weight); the two
application lemmas are P08-specific by construction. Nothing here is a promotion candidate, unlike
the extended-nonnegative core one layer down.

No `sorry`/`admit`/`axiom`.
