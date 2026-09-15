---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/Field.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.Field
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - electric-field
  - fourier
  - summability
  - smoothness
---

# P08 Stage C slice S8 -- the witness's field

`Nonlinear.MainData` does not let the drift field be chosen freely. `hEfield` pins it to
`fieldOfCoeff (fieldSymbol W rho) . boxToTorus` and `hFpull` pins the drift to the free-transport
pullback of that, so the field is determined by the two mode families `W` and `rho`. This module
picks them, computes the field in closed form, and discharges every `MainData` field that mentions
either.

**No `alignment:` rows.** No labelled statement is formalized here; every blueprint item of this
slice carries `faithfulness: helper`.

## Main definitions

- `witW` -- this module's Fourier potential, identically `1`: real and even, as `MATH-P08-Wreal` asks. **Not the potential the datum carries** -- see "Compatibility notes".
- `witRho` -- the witness's Fourier density, the indicator of the conjugate pair `{l0, -l0}`.
- `witPhaseCLM` -- the lattice phase `x -> <l0, x>` on the `2 pi` box, as a continuous linear functional.
- `witEfield` -- the electric field `E(x)_j = 2 l0_j sin(<l0, x>)`.
- `witFdrift` -- the drift field `F(z,v) = E(z + t v)`.

## Main theorems

- `fieldSymbol_zero` -- **the zero mode of the field vanishes for every `W` and every `rho`**, so a constant nonzero drift field does not exist.
- `witW_apply`, `witPhaseCLM_apply`, `witEfield_apply` -- the three defining formulas.
- `witRho_neg` -- the density is conjugate-symmetric, which is what makes the field real.
- `witRho_eq_zero`, `fieldSymbol_wit_eq_zero` -- both vanish off the conjugate pair.
- `summable_norm_fieldSymbol_wit` -- `MainData`'s `hE`, by finite support. At `witnessMainData` the field discharged is `summable_norm_fieldSymbol_witWdecay` instead (`Witness/Data.lean`); see "Compatibility notes".
- `summable_rho_wit` -- `MainData`'s `hrho`, by finite support, at arbitrary `sigma`, `lam`, `s` and `t`.
- `ofReal_witEfield` -- **the identification `hEfield` demands**, and the place the field's sign is pinned.
- `differentiable_witEfield`, `contDiff_witEfield` -- `MainData`'s `hEdiff`, and smoothness.
- `witFdrift_apply` -- `MainData`'s `hFpull`, verbatim and by `rfl`.
- `contDiff_witFdrift` -- `MainData`'s `hFsmooth`.

## Mathematical role

**`0` is not an available field mode.** `fieldSymbol W rho l = -i l Wh(l) rhoh(l)` carries the
factor `l_j`, so `fieldSymbol W rho 0 = 0` whatever `W` and `rho` are. `hEfield` therefore forces
the field to have zero mean, and a nonzero *constant* field -- which an earlier design for this
witness wanted, because it decouples the field from the profile -- **does not exist**. The drift
field is genuinely `z`-dependent, and through `hFpull` genuinely `v`-dependent whenever `t` is
nonzero. That is the measured reason the field's mode set is `T = {l0, -l0}` with `0` excluded
(blueprint gate **G-S(a)**), and hence the reason `Packet.inner_elt`'s single-mode trap forces a
profile mode set closed enough to absorb a shift by `+- l0`.

Both summability hypotheses are **finite sums, not decay estimates**: the density is an indicator
of two modes, so every parameter of the Sobolev-Gevrey weight stays free and of either sign.

`ofReal_witEfield` is the only genuinely computational statement of the slice. The two conjugate
modes contribute `e^{i theta} (-i l0_j)` and `e^{-i theta} (i l0_j)`, whose sum is
`i l0_j (e^{-i theta} - e^{i theta}) = i l0_j (-2 i sin theta) = 2 l0_j sin theta`.

## Downstream users

`Witness/Drift.lean`, `Witness/Transport.lean`, `Witness/Data.lean`, `Witness/Nonvanishing.lean`,
`Witness/Assemble.lean` and `Gevrey/Nonlinear/Witness.lean` -- slices S9-S13 of the P08 nonvacuity
programme, all landed. *(This line read "Slices S9-S12 ...; nothing yet" until 2026-08-09.)*

## Compatibility notes

**The field's sign is `+2 l0_j sin(<l0,x>)`, and the approved blueprint's item V45 records
`2 (-l0_j) sin(<l0,x>)`.** This is a measured deviation, not a restatement: the blueprint's own
risk note for the item said "pin the sign by `#check`/`decide` before writing the `def`; a sign
error here silently makes `hEfield` unprovable". The flag was right and the sign it carried was
not; `ofReal_witEfield` is the proof, and with the blueprint's sign it would be unprovable. Nothing
else about the item changed. No `alignment:` row is affected, because V45 is a helper and carries
no source label.

Every statement holds at `l0 = 0` as well, where both sides degenerate to `0` -- so no
nonvanishing hypothesis appears anywhere in the module. `l0 != 0` is needed only downstream, where
the field must actually move a mode.

`fieldSymbol_zero` is a general fact about `AnalysisBase`'s `CylinderFourier.fieldSymbol` with no
Landau-damping content; it lives here because the approved blueprint places it here (item V43) and
because its docstring is the record of a design decision this repository owns. It is a promotion
candidate under the scheduled `PROM-P08-base` batch.

### `witW` is not the datum's potential

**Added 2026-08-09; this page presented `witW` as "the witness's Fourier potential" and carried
`## Deferred tasks: None` without it.** `thm:P08-main` requires the potential to decay,
`||What(l)|| <= C_W |l|^{-(1+gamma_W)}` with `C_W` uniform in `l`, and the constant potential
`witW = 1` satisfies that for **no** constant: the right side tends to `0` while the left is `1`.
`Nonlinear.Witness.witnessMainData` therefore carries `Witness.witWdecay l0 = witRho l0`
(`Witness/Data.lean`), which has finite support and hence arbitrarily fast decay, and discharges
`hE` by `summable_norm_fieldSymbol_witWdecay`.

**Nothing in this module changes**, and that is a measured statement rather than a hope: the field
only ever sees the product `What . rhohat` and `rhohat` is already the indicator of `{l0, -l0}`, so
`fieldSymbol_witWdecay` proves the two potentials generate the **same** field. `witEfield`,
`witFdrift` and every theorem listed above are the datum's verbatim. `witW` stays as this module's
minimal choice and as the object that comparison is stated against. The same disclosure is on
`landaudamping_gevrey_nonlinear_witness_data`, `..._witness` and in `Witness.lean`'s module
docstring; this page and `Witness/Field.lean` were the two that were not back-patched.

## Deferred tasks

None of this module's own. The six `MainData` fields this slice targets are discharged, and the
transport, the descent, the drift/IBP layer and the datum itself all landed in slices S9-S13:
`Nonlinear.MainData` is inhabited by `Nonlinear.Witness.witnessMainData` and nondegenerate by
`Witness.witness_nondegenerate` (`MATH-P08-decomp-nonvacuity`, closed 2026-08-09). *(This section
said "what remains before `Nonlinear.MainData` is inhabited is the transport, the descent, the
drift/IBP layer and the datum itself" -- true when written, and all four have since landed.)*
