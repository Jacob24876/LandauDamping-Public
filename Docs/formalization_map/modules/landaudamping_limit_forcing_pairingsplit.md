---
module_path: LandauDamping/Limit/Forcing/PairingSplit.lean
import_path: LandauDamping.Limit.Forcing.PairingSplit
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: prop:P08-decomp
    declaration: coeffPairing_gevreyMul_realMul_symm
    status: partial
    divergence: "Step 2 of the label's proof only -- self-adjointness of a real Fourier multiplier
      across the pairing -- not the decomposition itself, which is
      `Limit.re_coeffPairing_regQuadMoment_decomp`. Stated at an ARBITRARY real multiplier, of
      which the source's `sigma_eps` and each `d^beta_eta sigma_eps` is one, and WITHOUT the
      label's standing `L^2` hypotheses: those exist in the source only to make its pairings
      defined, which `Limit.coeffPairing`'s totality already achieves."
  - label: eq:P08-Sindef
    declaration: coeffPairing_gevreyMul_const_mul_left
    status: partial
    divergence: "Not the label's definition of `S^in_alpha`, but the single algebraic move that
      produces its constant: a scalar leaving the FIRST slot conjugated. THE SIGN CONVENTION, stated once and cross-referenced: `Limit.sepsMomentTerm` (`Limit/Smoothing/Term.lean`) carries `(-i)^|gamma|` where `eq:P08-vSeps` carries `i^|beta|`, because this project's velocity-moment normalization is the opposite Fourier convention (`c_alpha = (-1)^|alpha| (v^alpha h)^`). So the conjugated constant this move produces is `conj((-i)^|gamma|) = i^|gamma|`, which sits where the label writes `conj(i^|beta|) = (-i)^|beta|` -- the two are NOT the same complex number, they are the same term once the flip is applied consistently on both sides. The landed constants are correct; the flip is recorded here because it was previously described as an equality and it is not one. Stated at an
      arbitrary constant and an arbitrary pair of fields; the label's own `alpha`, `beta` and
      multiplier do not occur."
tags:
  - landau-damping
  - p22
  - p08
  - pairing
  - coefficient-carrier
  - forcing
---

# `LandauDamping/Limit/Forcing/PairingSplit.lean`

P22 moment-cancellation Layer C, part 1: the algebra of a `Limit.coeffPairing` slot — the four
moves `prop:P08-decomp` makes across the pairing, each at the cheapest licence it admits.

## Main definitions

- `PairingSplit` — the two analytic licences that let one slot be split along a sum: fibrewise
  integrability of `conj(x) . y`, and summability of the mode series of its integrals.

## Main theorems

- `PairingSplit.finsetSum`, `pairingSplit_of_right_eq_zero`, `pairingSplit_of_left_eq_zero` —
  closure under finite sums, and the two unconditional witnesses a vanishing slot gives.
- `coeffPairing_finsetSum_right`, `coeffPairing_finsetSum_left`, `coeffPairing_add_right` —
  additivity of the pairing in either slot, at one `PairingSplit` per summand.
- `gevreyMul_finsetSum`, `gevreyMul_add` — the weighted datum distributes over a sum, because
  `gevreyMul` is multiplication by a scalar.
- `coeffPairing_gevreyMul_const_mul_left` — a scalar leaves the first slot **conjugated**, with no
  licence at all.
- `coeffPairing_gevreyMul_realMul_symm` — a real multiplier changes slots for free.

## Mathematical role

`prop:P08-decomp` is five rewriting steps and four of them move something across the pairing. This
module supplies exactly those four moves. Two of them are free: `integral_const_mul` and
`tsum_mul_left` are unconditional in Mathlib (the latter including at the junk value), and a real
multiplier leaves the two integrands *pointwise equal*, so Step 2 costs nothing. The third,
splitting a slot along a `Finset` sum, costs two licences per summand, and that price is
irreducible — `Limit.coeffPairing` is a `tsum` of Bochner integrals and both layers can fail
independently, so at Mathlib's junk values the split would be **false**, not vacuous.

The landed `Limit.coeffPairing_sub_right` pays a strictly stronger price (`MemLp` on the product
measure, for all three fields). `prop:P08-decomp` cannot afford it: its summands are shears whose
`L^2` membership is not available at this stage of the chain.

## Compatibility notes

- **`coeffPairing_gevreyMul_const_mul_left` and `coeffPairing_gevreyMul_realMul_symm` must not be
  merged.** `S^in` carries the mismatch symbol in slot one and `S^out` in slot two; the two moduli
  agree, so a wrong slot survives every modulus-level check and reaches `thm:P08-main` unnoticed
  (`Gevrey/Nonlinear/Main/Mismatch/Cores.lean`'s own docstring records that hazard). The sign move
  conjugates and the symbol move does not; keeping them separate makes the slot a *statement*.
- **`conj((-i)^n) = i^n` is content, not bookkeeping.** It is exactly `eq:P08-Sindef`'s
  `conj(i^|beta|)`, and `run_acceleration.md` section 3.2 records that leaving such a sign to
  `simp` is how this project loses one.
- This file exists separately from `Limit/Forcing/QuadDecomp.lean` because the two together would
  exceed `AGENTS.md`'s ~800-line module cap, and slot algebra is a different idea from the
  decomposition.

## Page status

`production`. Zero `sorry`, zero custom axioms. `PairingSplit` is a hypothesis carrier, and the
two theorems that consume it are the only conditional statements here; everything else is
unconditional. Non-vacuity of `PairingSplit` is `pairingSplit_of_right_eq_zero` /
`pairingSplit_of_left_eq_zero` on this page, and at a genuine datum it is
`Limit.regQuadLicence_of_field_eq_zero` one module down.

## Downstream users

`Limit/Forcing/QuadDecomp.lean` (all three splits of `eq:P08-decomp`), and Layer D's error bounds,
which use `coeffPairing_gevreyMul_const_mul_left` and `coeffPairing_gevreyMul_realMul_symm` to move
`Limit.sepsMomentTerm`'s constant and real symbol into the slot `Limit.abs_re_shearMul_pairing_le`
expects.

## Deferred tasks

None.
