---
module_path: LandauDamping/Gevrey/Nonlinear/Commutator/RegionSplit.lean
import_path: LandauDamping.Gevrey.Nonlinear.Commutator.RegionSplit
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: cor:P08-maincomm
    declaration: commutatorMajorant_le_regionSplit
    status: proved
    divergence: the region split of the corollary's proof, pointwise and everywhere -- on Region I
      the source's `|B(t,X) - B(t,Y)| <= B(t,X) + B(t,Y)` splits the majorant into the two Region-I
      integrands, and on Region II the majorant **is** the Region-II integrand with no inequality
      spent. The three right-hand terms are verbatim the left-hand sides of `eq:P08-T2lem`,
      `eq:P08-T3lem` and `eq:P08-T4lem` at coinciding profile arguments, which is what makes the
      next step an application of three named lemmas rather than a re-derivation.
  - label: cor:P08-maincomm
    declaration: tsum_lintegral_commutatorMajorant_le
    status: proved
    divergence: the three estimates added and the constants collected, still in `[0,infinity]`. It
      is the estimate of `eq:P08-maincomm` with the pairing replaced by its majorant, so it carries
      the whole content of the display except the isometry step and the conversion to the reals.
      Both constants are the closed forms of `eq:P08-M`; the only inequality spent in the collection
      is the source's own comparison of the two time weights.
  - label: eq:P08-regions
    declaration: measurableSet_regionI
    status: proved
    divergence: measurability of Region I in the velocity frequency, which the source has no reason
      to state and this development does: splitting the integral across three region terms needs it,
      since the lower integral is not subadditive for arbitrary nonnegative functions.
tags:
  - landau-damping
  - gevrey
  - commutator
  - region-split
  - trilinear
  - ennreal
  - asymptotics
---

# P08 slice 9, item 66 (second half) -- the region split of the commutator estimate

`cor:P08-maincomm`'s proof, after the isometry step: split the domain into Region I and Region II, use
`|B(t,X) - B(t,Y)| <= B(t,X) + B(t,Y)` on Region I with one Region-I estimate for each summand, and
the Region-II estimate on Region II, in all three cases at coinciding profile arguments. This module
is that paragraph and nothing else.

## Main theorems

- `measurableSet_regionI` -- Region I is a measurable set of velocity frequencies, the bracket being continuous in the frequency.
- `tsum_tsum_lintegral_le_add_three` -- a double lattice sum-integral split across a three-term majorant, needing measurability of the first two terms and nothing of the third.
- `commutatorMajorant_le_regionSplit` -- **the region split, pointwise**: the majorant dominated by the sum of the two Region-I integrands and the Region-II integrand.
- `tsum_lintegral_commutatorMajorant_le` -- **the extended-nonnegative heart of item 66**: the three estimates added, with the constants of `eq:P08-M` collected.

## Mathematical role

### Correction C6 is inherited, not re-decided

The variant of the trilinear estimate is fixed per region one layer down, inside the four trilinear
estimates, and is **not** re-chosen here: this module calls the two Region-I estimates and the
Region-II estimate by name, once each, and never touches the trilinear cores. So the correction's
requirement -- that the region determine the variant, and not a tactic -- is discharged where it was
discharged before, and this layer cannot reintroduce the defect.

### Why this split needs measurability where the no-derivative estimate did not

The no-derivative estimate compares integrands pointwise and never adds two integrals, so monotonicity
of the lower integral suffices. Here the majorant is a **sum** of three region terms and the bound is
the sum of three estimates, so the integral has to be split across addition -- and the lower integral
is *not* subadditive for arbitrary nonnegative functions: complementary indicators of a non-measurable
set are a counterexample. Hence Region I is shown measurable and the two Region-I integrands with it.
The Region-II term rides along as the last summand and needs nothing.

### The constant collection

The Region-I estimate at the unshifted frequency carries the square time weight and no refund; the
other two carry the refunded weight, which is smaller because the refund exponent is nonnegative and
the time bracket is at least one. That single comparison lets the three first-bracket constants be
added into the closed form of `M_1`. The `lam`-carrying summand of the Region-II estimate keeps its
refunded weight and reproduces `M_2` exactly, with no inequality spent.

## Downstream users

`Gevrey/Nonlinear/Commutator.lean` (item 66).

## Compatibility notes

Everything here is in `[0,infinity]`, so the three norms may be infinite and no finiteness hypothesis
appears; finiteness enters one level up, in conclusion position, at the packet's single conversion
point. `tsum_tsum_lintegral_le_add_three` is stated for arbitrary extended-nonnegative families, so
the shapes of the three region integrands are determined by the pointwise split and written once.

## Deferred tasks

`tsum_tsum_lintegral_le_add_three` is a general fact about extended-nonnegative sum-integrals and is
a mild promotion candidate; it is small enough that duplicating it later would cost less than the
move, so it is not registered as owed. Everything else in this module mentions the Gevrey weight or
the region geometry and is P08-specific.

No `sorry`/`admit`/`axiom`.
