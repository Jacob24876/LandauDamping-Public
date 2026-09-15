---
module_path: LandauDamping/Gevrey/Background/Field.lean
import_path: LandauDamping.Gevrey.Background.Field
namespace: LandauDamping.Background
dependency_layer: Asymptotics
status: production
source: p07-energy-linear-background
alignment:
  - label: eq:P07-l2k
    declaration: streamNormA
    status: partial
    divergence: the sum runs over all of the integer lattice rather than the punctured lattice as
      `eq:P07-l2k` writes it; this enlarges the right-hand side, so every estimate that consumes it
      is a fortiori true -- the direction flag (F4) in the source itself sanctions, and register
      entry `LBL-P07-F4` tracks the convention.
  - label: lem:P07-field-l1
    declaration: field_l1_le
    status: partial
    divergence: the constant is the full-lattice weight sum rather than the source's punctured one,
      hence larger by the single term at zero frequency, and no downstream constant depends on it;
      the source's own finiteness assumption on the density norm appears as an explicit
      summability hypothesis, which is load-bearing because the norm is a `tsum` and hence zero on
      a non-summable family.
  - label: eq:P07-Efield
    declaration: fieldOfCoeff
    status: proved
    divergence: the synthesis is written against the unit-torus character family, the same
      position-side convention as the mixed coefficient of `def:P07-fourier`; the source writes the
      character on the torus of circumference two pi, which is the same character in the source's
      coordinates.
  - label: lem:P07-field-l1
    declaration: continuous_fieldOfCoeff
    status: proved
    divergence: the absolute-and-uniform convergence and continuity clauses of the lemma's last
      sentence.
  - label: lem:P07-field-l1
    declaration: norm_fieldOfCoeff_le
    status: proved
    divergence: the sup-norm clause of the lemma's last sentence.
tags:
  - landau-damping
  - gevrey
  - density-norm
  - field
  - lattice-summability
  - weierstrass
  - asymptotics
---

# P07 slice 3 -- the density norm and absolute summability of the field

`eq:P07-l2k` and `lem:P07-field-l1`.

## Main definitions

- `streamNormA` -- `eq:P07-l2k`, the fixed-time density norm, with the Gevrey symbol evaluated on the free-transport line. A `tsum`, hence **junk (zero) on a non-summable family**.
- `fieldOfCoeff` -- `eq:P07-Efield`, the field synthesized from its Fourier coefficients, complex-vector-valued on the unit torus. A `tsum`, hence junk where the coefficients are not summable.

## Main theorems

- `streamNormA_nonneg`, `streamNormA_sq_summand_nonneg` -- positivity bookkeeping.
- `latticeBracket_le_mixedBracket` -- adding velocity frequency can only increase the mixed bracket.
- `latticeBracket_rpow_le_sobolevGevreyWeight_onLine` -- the first step of the lemma's proof: the Gevrey factor is at least one and the bracket grows along the line.
- `norm_fieldSymbol_le_mul_norm` -- the field mode is bounded by the density mode times the potential constant, **for every lattice point including zero**, where the left side vanishes.
- `field_l1_le` -- **`lem:P07-field-l1`** (`eq:P07-field-l1`): absolute summability of the field with the explicit constant, under the Sobolev threshold. The one place the packet needs that threshold.
- `norm_mFourier_smul` -- each term of the synthesis has the norm of its coefficient, the characters having modulus one (`norm_mFourier_apply`, in the `Tensor` module).
- `continuous_fieldOfCoeff`, `norm_fieldOfCoeff_le` -- the last sentence of `lem:P07-field-l1`, by the Weierstrass criterion.

## Mathematical role

`field_l1_le` supplies the hypothesis of `lem:P07-identity` (finiteness of the field's mode sum),
and the sup bound is what makes the velocity-weighted forcing integrable in Step 1 of that lemma's
proof. `streamNormA` is the fixed-time slice of `Rho_eps`' summand, hence the factor P09 integrates
in time.

## Downstream users

`Gevrey/Background/Estimate.lean` (item 17), `Gevrey/Background/Estimate/Pairing.lean` (items 19,
20, 22) and `Gevrey/Background/Identity.lean`.

## Compatibility notes

**Index set.** `eq:P07-l2k` and `eq:P07-field-l1` both sum over the punctured lattice. `streamNormA`
and `latticeBracketConst` sum over all of the lattice, this repo's convention at the time this page
was written. Both divergences are recorded above; each enlarges the right-hand side, and
the zero mode of the field is genuinely zero, so nothing is lost on the left. Register entry
`LBL-P07-F4`: **P07 is the first consumer that makes the two conventions meet**, so the divergence
stops being inert. **Note (2026-08-15):** `Rho_eps` is no longer an example of the all-lattice
convention -- P14's repair R2 re-indexed it to the punctured lattice (`LBL-P07-F4`, narrowed);
`streamNormA`/`latticeBracketConst` are unaffected and still illustrate it.

**The summability hypothesis.** `lem:P07-field-l1` assumes finiteness of the density norm. The
blueprint's signature for item 9 omitted it; it is not optional. `streamNormA` is a `tsum`, so
without it the conclusion would read "the field mode sum is at most zero" and be false. It is
restored here, faithfully to the source, which states it.

The base's weighted embedding is stated for scalar coefficient families, so the vector-valued field
modes are routed through the real-valued family of their norms, carried as a complex function.

## Deferred tasks

None. No `sorry`/`admit`/`axiom`.
