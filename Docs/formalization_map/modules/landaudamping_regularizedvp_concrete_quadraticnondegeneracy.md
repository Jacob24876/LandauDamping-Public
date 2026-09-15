---
module_path: LandauDamping/RegularizedVP/Concrete/QuadraticNondegeneracy.lean
import_path: LandauDamping.RegularizedVP.Concrete.QuadraticNondegeneracy
namespace: RegularizedVP
dependency_layer: Kinetic
status: production
source: p00b-xast-continuation
tags:
  - regularized-vp
  - non-degeneracy
  - nonvacuity
  - quadratic-term
  - bundle-instance
  - landau-damping
---

# The quadratic bundle's field does not vanish

`MATH-P16-quadratic-nondegeneracy`, **half closed**: the `Feps ≠ 0` conjunct for
`quadraticBundle`, transferred from `P16a`'s single-mode witness. The `NL_ε ≠ 0` conjunct stays
open, and this page says exactly why.

## Main theorems

- `quadraticBundle_Feps_singleMode_ne_zero` — the quadratic bundle's field is nonzero at the
  single-mode witness, at time `0`, for **every** choice of `∇_v f⁰` and of the `v`-decay class.
- `quadraticBundle_Feps_ne_zero` — the existential form: the bundle's field functional is not the
  zero one.
- `exists_quadraticBundle_Feps_ne_zero` — the three witness hypotheses on `(k₀, Ŵ)` discharged at
  concrete data (`coulombSymbol`, a unit lattice vector, `0 < ε ≤ 1`), so the statement above is
  not itself vacuous.

## Mathematical role

`Concrete/Quadratic.lean` discharges every field of `ass:P00B-imported-estimates` at a genuine,
injective `S_ε`, but a bundle whose field functional were identically zero would discharge them
too — `run_acceleration.md` §7's failure mode. `Concrete/Nondegeneracy.lean` ruled that out for the
linearized bundle; this module does it for the quadratic one.

## Why this is a wrapper, and what changed

Register entry `MATH-P16-quadratic-nondegeneracy` priced this at 150–250 lines, and the price was
for *generalizing the witness chain over an arbitrary `physRep`*: `Concrete/SingleMode.lean` and
`Concrete/Nondegeneracy.lean` were hard-wired to the inverse Gevrey multiplier
`physicalOf d 0 r s hr`, while the quadratic bundle's recovery was a separate, isometric map
(`physRepZero`). That price is gone. The reversal of gate `G3` to branch **(P-A)** (`DEC-7`,
reopened) leaves exactly **one** recovery — the carrier inclusion `physicalOf d 0` — and both
bundles use it, so `fieldAlongSection_FepsTotal_singleMode_ne_zero` applies verbatim and the whole
transfer is one `rfl` lemma (`quadraticBundle_Feps_apply`) away.

## What is not claimed

**`NL_ε ≠ 0` is not proved, deliberately.** `NL_ε = L₁ + L₂` with both summands nonzero does not
give `NL_ε ≠ 0`: cancellation between them is not excluded, and nothing in the development rules it
out. `MATH-P16-nondegeneracy` never faced this, because there `L₂` vanished identically and one
summand sufficed. A witness would need either an `L²`-independence argument for the two summands —
this repository has no machinery for it — or a smallness regime in `ε` that would make the claim
`ε`-conditional. `quadraticBundle_L2_ne_zero_of_prod_ne` (`Concrete/Quadratic.lean`) is the
reduction available meanwhile.

So the headline `regularizedVP_quadratic_gwp` is still not accompanied by a full non-vacuity
conjunct. What it *is* accompanied by: `Feps ≠ 0` (here), `S_ε` injective
(`quadraticBundle_Seps_ne_zero`), and three `rfl` lemmas pinning the bundle's data to the honest
objects. A bundle with an identically-zero field functional is ruled out.

## Compatibility notes

- Repeats `Concrete/Smoothing.lean`'s `attribute [-instance] SetLike.GradeZero.inst*` erasure:
  attribute removal is not exported, so every module working at literal budget `M = 0` has to redo
  it or pay ~10 s per declaration in `synthInstance` search.
- Imports both `Concrete/Quadratic.lean` and `Concrete/Nondegeneracy.lean`; the latter is not in
  `Concrete/Quadratic.lean`'s import closure, which is why this is its own module rather than a
  section of either.
- The witness is at `M = 0` — the budget `Concrete/Smoothing.lean` forces on the whole quadratic
  layer — and needs `0 < d`, the companion of `MATH-P08-witness-dim-positive`.

## Downstream users

None. This is a leaf; it exists so that the quadratic headline cannot be read as a statement about
a degenerate instance.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `MATH-P16-quadratic-nondegeneracy` — narrowed to the `NL_ε ≠ 0` half, which stays open and
  deliberately unpriced.
