---
module_path: LandauDamping/Gevrey/Background/Multipliers.lean
import_path: LandauDamping.Gevrey.Background.Multipliers
namespace: LandauDamping.Background
dependency_layer: Asymptotics
status: production
source: p07-energy-linear-background
alignment:
  - label: lem:P07-split
    declaration: sobolevGevreyWeight_split_onLine
    status: proved
    divergence: same constant as the source; the right-hand factor is the mixed Sobolev-Gevrey
      weight at zero lattice frequency, which **is** the source's residual factor, because the
      mixed bracket at zero lattice frequency is the Japanese bracket.
  - label: lem:P07-field-density
    declaration: symbolB_onLine_mul_field_le
    status: proved
    divergence: constant as in the source; the sign hypotheses on the Sobolev order, the Gevrey
      radius and the time are carried because `ass:P07-params` states them but are not consumed,
      and the mode bound of `ass:P07-W` is required only at the single lattice point in play.
tags:
  - landau-damping
  - gevrey
  - multiplier
  - peetre
  - field-density
  - asymptotics
---

# P07 slice 2 -- the two pointwise multiplier inequalities

`sec:P07-mult`: the only two inequalities the background estimate needs, both pointwise between
nonnegative reals, with no function space and no measure theory.

## Main theorems

- `sobolevGevreyWeight_split_onLine` -- **`lem:P07-split`** (`eq:P07-split`), the product multiplier rule at the moving frequency. Constant, the source's, verbatim.
- `symbolB_onLine_mul_field_le` -- **`lem:P07-field-density`** (`eq:P07-field-density`), the density-field multiplier comparison, on the punctured lattice.

## Mathematical role

These are the two steps of `eq:P07-step2`, applied in the tex's own order. Together they turn the
weight at the running frequency into (constant) times (a lattice-only factor) times (a
velocity-frequency-only factor), which is what lets Step 3's change of variables factor the
velocity integral out of the lattice sum -- correction (C4) of the source, and the reason
`lem:P07-split`'s residual factor has to be free of the lattice variable.

`rem:P07-one-t`: the field comparison carries one power of the time bracket, not two. That power is
produced by the *one* extra bracket distinguishing the multiplier `B` from `A`, and is paid for by
the *one* inverse power of the lattice norm that the Coulomb-type potential supplies.
**`1 <= gamma_W` is exactly what balances them**, which is why the hypothesis list carries
`1 <= gamma_W` and not merely positivity.

## Downstream users

`Gevrey/Background/Field.lean` (item 9) and `Gevrey/Background/Estimate.lean` (`eq:P07-step2`).

## Compatibility notes

Stated over free parameters with bare hypotheses, **not** over `LDParameters`, per
`rem:P07-unused-params`: the packet never uses the lower bound on the Gevrey exponent, the
velocity-moment threshold, or the two Sobolev/time-weight inequalities of P01, and importing the
hierarchy would make the theorems strictly weaker than the mathematics supports. No new parameter
structure is introduced.

The free-parameter engine is `LandauDamping.symbolB_prod_le_of_bare`, which lives in
`LandauDamping/Gevrey/Symbols.lean` rather than here. That placement is deliberate and forced by
the import DAG: it needs `mixedBracket_rpow_add_le`, which is in `Symbols.lean`, and the blueprint
requires the pre-existing parameter-bound `symbolB_prod_le` to be **re-proved from it in one line**,
so the two must sit in the same module or the repo would carry two proofs of one inequality.

## Deferred tasks

None. No `sorry`/`admit`/`axiom`.
