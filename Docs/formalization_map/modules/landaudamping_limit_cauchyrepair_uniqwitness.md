---
module_path: LandauDamping/Limit/CauchyRepair/UniqWitness.lean
import_path: LandauDamping.Limit.CauchyRepair.UniqWitness
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15a-cauchy-repair
tags:
  - landau-damping
  - p15a
  - uniqueness
  - inhabitation
  - witness
---

# `LandauDamping/Limit/CauchyRepair/UniqWitness.lean`

`thm:P15a-uniqueness` is not vacuous. Blueprint item 46. `run_acceleration.md` §7 and §8.4: a
uniqueness theorem over an uninhabitable class closes nothing, and it must be inhabited **in the
same slice** as the class and the theorem — not later. §7 adds that the all-zero datum alone is not
enough, so the witness below is parametrized by an **arbitrary** zero-mode-supported velocity-moment
family, exactly as `GATE-D(b)` did in P10.

## Main definitions

*(none — this file declares only theorems)*

## Main theorems

- `shearSummable_of_eq_zero` — every shear against the vanishing field is summable, trivially.
- `coeffPairing_zero_right` — the pairing against the zero field vanishes.
- `cancelLicense_of_eq_zero` — **`eq:P15a-exact-cancel`'s eight licences, and the commutator's
  measurability, hold identically at the vanishing field**: every family in sight is the zero family,
  so the summability slots are `summable_zero`, the integrability slots `integrable_zero`, and
  `hcommmeas` is `aestronglyMeasurable_const`. This is what makes the licence bundle of
  `thm:P15a-uniqueness` satisfiable rather than merely stateable.
- `unregDiffLicense_of_homogeneous` — the pair-level licences hold for **any two** spatially
  homogeneous solutions. A zero-mode supported datum generates no bare field
  (`Limit.bareFieldCoeff_eq_zero_of_homogeneous`), so every shear in `UnregDiffLicense` is the zero
  family. Stated for two *independent* homogeneous solutions, not only for a solution against
  itself, so the bundle is seen to be inhabited on a two-parameter family and not only on the
  diagonal.
- `unregClass_of_zeroMode` — **item 46, first half**: at the stationary homogeneous family of
  `Limit.unregProfileSolution_of_zeroMode`, with the size, regularity and symmetry data of the datum
  supplied, `UnregClass` holds. Parametrized by an arbitrary zero-mode-supported velocity-moment
  family `b`.
- `unreg_uniqueness_nonvacuous` — **item 46, second half**: at such a family, **every** hypothesis of
  `Limit.unreg_uniqueness` holds simultaneously — the class, the pair-level licences, the `GATE-H1`
  energy input and the matching initial data — and the theorem's conclusion is obtained *by applying
  it*, not by restating it.

## Mathematical role

With the bare field identically zero:

- every shear is the zero family, so all ten `ShearSummable` fields of `Limit.UnregDiffLicense` are
  `summable_zero`;
- every family in `Limit.CancelLicense` is identically zero, so its eight analytic slots are
  `summable_zero` / `integrable_zero` and its `hcommmeas` is `aestronglyMeasurable_const`;
- the right-hand side of the difference equation vanishes, so the pairing does, and the family is
  stationary — hence `GATE-H1`'s energy input is `hasDerivAt_const`.

The class fields are the datum's own size, regularity and symmetry, threaded from hypotheses.

⚠ **What this does and does not show.** It shows that the *hypothesis set* of
`Limit.unreg_uniqueness` is simultaneously satisfiable on a family with one free parameter — which
is what non-vacuity means for a uniqueness statement. It does not (and cannot) exhibit two solutions
in the class that *disagree*: that is exactly what the theorem forbids.

## Downstream users

None yet. This is the packet's terminal statement for the unregularized half; the regularized half
(`prop:P15a-cauchy-repaired`, blueprint items 47-52) is deferred by `GATE-H3(A)` and will need its own
witness at the regularized solution concept.

## Compatibility notes

- Every horizon `T >= 0`, every `d >= 1`, every admissible `q_0`; **no `eps` anywhere** — the
  uniqueness half of the packet has no regularization parameter.
- `unregClass_of_zeroMode` returns `Nonempty (UnregClass ...)` rather than the class itself, the
  statement being an inhabitation claim; `unreg_uniqueness_nonvacuous` destructures it.
- The witness is *stationary*, so the energy input is discharged by `hasDerivAt_const` rather than by
  `Limit.sq_sobolevNormQ_hasDerivAt`. That is a genuine limitation of the witness, not of the
  theorem: a non-stationary instance would need the dominating function of `GATE-H1(beta)`, which
  this packet does not construct.
- ⚠ **Changed 2026-08-22 (P19 Layer B).** Both theorems lost the hypothesis `hside` (the class's
  superseded exponent condition, which at the data order `P_w := q_0` imposed `gamma_W > d/2 + 1` and
  made `thm:P15a-uniqueness` vacuous at `d = 3`, `gamma_W = 1`), gained `hbS3mid` (the datum's fibre
  bundle at the intermediate weight order `p_mid`), and now ask for `hbL2`/`hbfin`/`hf0fin` at
  `p_mid` and `hbbound`/`hf0bound` in `X_mid` rather than at `q_0`/`q_0 + 1`. Every proof is
  unchanged and still pass-through. Register entries `MATH-P15a-uniqueness-coulomb`,
  `DEBT-P19-mid-order-class`; the instantiation certificate at the Coulomb parameters is
  `Limit.unreg_uniqueness_coulomb` (`CauchyRepair/Coulomb.lean`).
- `unreg_uniqueness_nonvacuous` takes `U' := U`, so its `h0` is `rfl` and its conclusion is
  reflexive. The two-parameter content is carried by `unregDiffLicense_of_homogeneous`, which is
  stated for independent `U`, `U'`.

## Deferred tasks

- A **non-stationary** non-vacuity witness is not constructed, and would require the integrable
  dominating function of `GATE-H1(beta)` at a genuinely time-dependent family. Recorded on register
  entry `MATH-P15a-uniqueness-assembly`.
- `PROM-P15a-shear`: `shearSummable_of_eq_zero` and `coeffPairing_zero_right` mention only
  `shearDot`/`coeffPairing` and travel with them; the rest are about this project's solution concept
  and stay. Not promoted in this packet.
