---
module_path: LandauDamping/Gevrey/EnergyBootstrap/Multiplier.lean
import_path: LandauDamping.Gevrey.EnergyBootstrap.Multiplier
namespace: LandauDamping.EnergyBootstrap
dependency_layer: Asymptotics
status: partial
source: p09-energy-bootstrap-improvement
alignment:
  - label: lem:P09-Bsq-deriv
    declaration: hasDerivAt_sobolevGevreyWeight_sq
    status: proved
    divergence: stated at a general Sobolev exponent and a general differentiable radius function
      rather than at the packet's specific multiplier; instantiate at `sigma := P.sigma + 1` for
      the source's `B`. It is `HasDerivAt` rather than the source's "is `C^1` and its derivative
      is", which is the stronger pointwise statement and implies both.
  - label: lem:P09-AC
    declaration: integrated_of_differential
    status: partial
    divergence: absolute continuity on the interval is spelled as the hypothesis bundle Mathlib's
      fundamental-theorem lemma consumes -- continuity on the closed interval together with a right
      derivative at every interior point and an integrable derivative -- rather than as an
      `AbsolutelyContinuousOn` predicate, and the source's product of the radius derivative with
      the dissipation is carried as one integrand.
tags:
  - landau-damping
  - gevrey
  - energy-bootstrap
  - multiplier
  - derivative
  - asymptotics
---

# The two ingredients of the energy identity that are P09's

## Main definitions
None.

## Main theorems
- `hasDerivAt_sobolevGevreyWeight_sq` -- **`lem:P09-Bsq-deriv`**: the frequency-wise derivative of the squared Sobolev-Gevrey weight, with the constant exactly `2`.
- `integrated_of_differential` -- **`lem:P09-AC`**: a differential inequality with an absolutely continuous left side integrates to the inequality the master theorem's bundle uses.

## Mathematical role
The integrated energy inequality is *hypothesized* in `Gevrey/EnergyBootstrap/Master.lean`, because
the time-dependent-multiplier energy identity is a product rule in which **both** factors move and
the abstract-Hilbert-space statement that joins them is P00B's to make (register entry
`MATH-P00B-tdmult`). Two of its ingredients are nevertheless P09-local -- they are about the
*multiplier*, not about the solution -- and are proved here, so that what remains to be asked of
P00B is exactly one statement and not a family.

**The constant is exactly `2`, which is why "absorb half the dissipation" is right.** The bracket
power times the squared weight is the symbol of the dissipation density, so the derivative lemma
integrated against the squared transform produces twice the dissipation. Hence the left-hand side
of the energy inequality carries `2`, absorbing half of it against P08's second term leaves `1`,
and `c = 1` is the constant the packet proves for the first-pass differential inequality.

## Downstream users
None inside P09, by design. The source itself records that the integrated inequality is the
recommended interface and that the differential-to-integrated implication has **no consumer inside
the packet**; it is built here as the recorded price of the differential formulation. The
derivative lemma is an input to the P00B statement.

## Compatibility notes
The derivative lemma holds for **all** real Sobolev and Gevrey exponents and at every time; no
positivity beyond `mixedBracket_pos` is used, and the position and velocity-frequency dimensions
stay independent.

`_hT` and `_hDnn` are kept in the signature of the second theorem so its hypothesis list matches the
blueprint, and are underscore-prefixed because the proof does not consume them: the horizon
nonnegativity follows from membership in the closed interval, and the finiteness that makes moving
the dissipation integral legitimate is the integrability hypothesis, not the sign.

## Deferred tasks
The differentiation-under-the-sum-integral lemma at frozen data is deliberately **not** built here:
it has no consumer inside P09 and it is an ingredient of the P00B statement, so it belongs beside
it. Register entry `MATH-P09-frozen`.
