---
module_path: LandauDamping/Limit/CauchyRepair/Uniqueness.lean
import_path: LandauDamping.Limit.CauchyRepair.Uniqueness
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15a-cauchy-repair
alignment:
  - label: prop:P15a-cauchy-repaired
    declaration: unreg_lin_pairing_le
    status: partial
    divergence: "The `Lin` bound at the unregularized equation only: `eps` does not occur, so this
      is the `eps = eps'` instance with the regularizer removed, not the regularized statement
      (blueprint `GATE-H3(A)`; the regularized half is items 47-52, deferred). The constant carries
      an explicit `(1+t)^{q_0+2}` where the source's is `t`-free -- planner finding M1, allowed by
      `prop:P15a-cauchy-repaired`'s own clause that the constant may depend on `T` -- and it is
      `uniqConst`, a crude sum of four group constants rather than the source's unnamed `C`. The
      statement additionally carries `UnregClass` on each solution and `UnregDiffLicense` on the
      pair, both disclosed on `CauchyRepair/UniqClass.lean`. The *displayed* statement is unchanged
      by P19 Layer B but its hypothesis set is not: the class it carries lost the field `hside` and
      gained `hS3mid`, and the commutator group inside is now applied at the intermediate data order
      `p_mid = q_0 + d + 1` rather than at `q_0` -- which is what removes the `gamma_W > d/2 + 1`
      restriction (register entries `MATH-P15a-uniqueness-coulomb`, `DEBT-P19-mid-order-class`)."
  - label: thm:P15a-uniqueness
    declaration: unreg_uniqueness
    status: partial
    divergence: "The conclusion is `coeffMeasure d d`-almost-everywhere equality of the coefficient
      fields, where the source writes `f = g`: this is the same narrowing, for the same reason, that
      register entry `MATH-P10a-uniqueness-ae` records for `thm:P10a-uniqueness`, and the repair
      available there (adding a continuity hypothesis) is deliberately NOT taken, this repository
      having no continuity witness for a coefficient family. The statement also carries the class
      `UnregClass` (whose own divergence from the source's `U` is recorded on
      `CauchyRepair/UniqClass.lean`), the pair-level analytic licences `UnregDiffLicense`, and the
      `GATE-H1` energy input `henergy` as a hypothesis rather than a theorem -- the latter proved by
      `Limit.sq_sobolevNormQ_hasDerivAt` at the cost of one integrable dominating function.
      ⚠ Its *hypotheses changed materially at P19 Layer B while its statement text did not*: the
      class no longer carries the exponent condition `hside`, which at the superseded data order
      `P_w := q_0` imposed `gamma_W > d/2 + 1` and made this theorem vacuous at the
      three-dimensional Coulomb exponent. It now covers every `gamma_W >= 1` in every dimension, with
      the instantiation certificate `Limit.unreg_uniqueness_coulomb`. A reader diffing statements
      would see nothing here, which is why it is written out (register entry
      `MATH-P15a-uniqueness-coulomb`)."
  - label: eq:P15-cauchy-concl
    declaration: unreg_cauchy_stability
    status: partial
    source: p15-epsilon-limit-scattering
    divergence: "The conclusion is `eq:P15-cauchy-concl` with the remainder `Rem` identically zero
      (the `eps = eps'` instance), and the constant carries the two conversions the blueprint prices:
      item 38's `xlowNorm` sum-of-norms convention (the factor `sqrt(#{alpha : |alpha| <= floor m})`)
      and item 39's Groenwall run on the square (the rate `2#{alpha}C + 1`); the source's `C_T` is
      not claimed. The energy identity is a hypothesis here rather than a theorem. As with
      `unreg_uniqueness`, the statement text is unchanged by P19 Layer B and the hypothesis set is
      not -- `uniqConst_nonneg` now takes `hN` in place of `hside`, and the class's exponent
      condition `hside` is gone (register entry `MATH-P15a-uniqueness-coulomb`)."
tags:
  - landau-damping
  - p15a
  - uniqueness
  - gronwall
  - pairing
---

# `LandauDamping/Limit/CauchyRepair/Uniqueness.lean`

`thm:P15a-uniqueness`. Blueprint items 43-45 of the re-planned Layer H, under `GATE-H3(A)` (the
unregularized half only) and `GATE-H4(beta)` (the class carried as a structure).

## Main definitions

*(none — this file declares only theorems)*

## Main theorems

- `unreg_lin_pairing_le` — **blueprint item 43**, `prop:P15a-cauchy-repaired`'s `Lin` bound at the
  unregularized equation:
  `sum_alpha 2 Re<<W^{q_0}h_alpha, W^{q_0}F_alpha>> <= 2||h||_{X_low}(C_uniq(1+t)^{q_0+2}||h||_{X_low})`,
  quadratic in `||h||_{X_low}`, which is what the Groenwall consumes. The four groups are: `(i)` the
  `grad_v f0` term (field factor `O(||h||)`, data factor `O(M)`), `(ii)` the `D_t`-of-background term
  (same field factor, data factor `O((1+t)M)`), `(iii)` the top-order transport term, whose pairing
  `eq:P15a-exact-cancel` replaces **exactly** by the commutator pairing before any estimate is made,
  and `(iv)` the lower-moment remainder the moment split produces.
- `unreg_cauchy_stability` — **blueprint item 44**, the Groenwall closure:
  `||a-hat(t) - a-hat'(t)||_{X_low} <= sqrt(#{alpha}) sqrt(gronwallBound (sqXlow at 0) (2#{alpha}C+1) 0 t)`
  on `[0, T]` with `C = C_uniq(1+T)^{q_0+2}`. Item 43 discharges the engine's `hbd` at `R = 0`, the
  energy input supplies its `hderiv` through `sq_xlowNorm_hasDerivAt`, and
  `xlowNorm_le_card_mul_sqXlow` descends from the squared class — the **one** place
  `Limit/Classes.lean`'s sum-of-norms convention is traded against a root-sum-of-squares.
- `ae_eq_zero_of_weightedCoeffSq_eq_zero` — a coefficient field with vanishing weighted square is
  a.e. zero: the Sobolev weight is strictly positive at every frequency, so
  `int (weight.||a||)^2 d(coeffMeasure) = 0` forces `a = 0` a.e., by one application of
  `lintegral_eq_zero_iff'` on the *product* measure (which
  `CylinderFourier.weightedCoeffSq_eq_lintegral` makes available). **This is the step that makes the
  conclusion a.e. rather than pointwise**: an `L^2`-based norm sees nothing finer.
- `unreg_uniqueness` — **blueprint item 45, `thm:P15a-uniqueness`**: two solutions of
  `eq:unreg-profile` in the class `U` sharing the same equilibrium and the same datum at `t = 0`
  agree, `coeffMeasure d d`-a.e., at every multi-index and every time of the horizon. `h0` makes the
  initial squared class vanish, `gronwallBound 0 K 0 t = 0`, so item 44 gives `||h(t)||_{X_low} = 0`;
  each summand of that sum of nonnegatives vanishes, hence each `weightedCoeffSq` does.

## Mathematical role

**The equation is not a hypothesis anywhere in this file.** `U` and `U'` are
`Limit.UnregProfileSolution` terms, so `eq:unreg-profile` comes from their `heqn` field through
`Limit.unreg_diff_hasDerivAt`; that is what the superseded `CauchyDifferenceData` bundle could not
say, and it is what makes `thm:P15a-uniqueness` unconditional in the equation.

What *is* carried, and disclosed on each statement:

- `Limit.UnregClass` — the source's class `U`, as size, regularity and symmetry (no equation);
- `Limit.UnregDiffLicense` — the pair-level analytic licences (pointwise lattice summability and the
  eight slots of `eq:P15a-exact-cancel`), which cannot be fields of a single-solution class because
  each mixes one solution's field with the other's data;
- on items 44-45, the **energy input** of `GATE-H1`: the identification of
  `d/ds ||h_alpha(s)||^2_{H^{q_0}}` with twice the real pairing at each multi-index.
  `Limit.sq_sobolevNormQ_hasDerivAt` proves it under one integrable dominating function, and the
  blueprint's item 44 leaves that slot open by design; it is discharged at the stationary family in
  `CauchyRepair/UniqWitness.lean`.

## Downstream users

`CauchyRepair/UniqWitness.lean` (item 46, which applies `unreg_uniqueness` at the stationary
homogeneous family and thereby witnesses that every hypothesis above is simultaneously satisfiable).
Nothing else yet: the regularized half `prop:P15a-cauchy-repaired` (blueprint items 47-52) is
deferred by `GATE-H3(A)`.

## Compatibility notes

- **`hf0 : U.f0 = U'.f0` is not a hypothesis of item 43.** The blueprint displays it; the landed
  statement's right-hand side names `U.f0` on both sides already, so no matching hypothesis is
  needed and carrying it would be a strictly weaker theorem. Items 44-45 do not need it either, for
  the same reason: they consume item 43 and `unregDiffRhs`, not `unreg_diff_hasDerivAt` directly.
  The equation itself reaches the statement only through the energy input.
- **`hT0 : 0 <= T` is an explicit hypothesis of items 44-45.** It is what makes `M >= 0` derivable
  from the class (`UnregClass.M_nonneg`), which every domination step needs.
- **`set_option maxHeartbeats 1000000` on item 43**, with the reason in a comment: it is the widest
  signature in the packet — four shear terms, each with its own measurability, finiteness and
  summability data, elaborated in one block. Nothing here is slow to *check* once elaborated.
- The `alignment:` row for `eq:P15-cauchy-concl` carries a per-row `source:` override, that label
  living in `p15-epsilon-limit-scattering` rather than in this packet's tex.

## Deferred tasks

- `MATH-P15a-uniqueness-assembly` is **narrowed, not closed**. Its two named blockers are cleared
  (the four estimates' `!= top` clauses in `CauchyRepair/Finiteness.lean`; the fibrewise-to-product
  measurability bridge in `AnalysisBase`), and items 41 and 43-46 are landed. **Since 2026-09-06
  the ten fibrewise summabilities are no longer hypotheses**: `Limit.unregDiffLicense_of_class`
  (`Limit/EpsilonLimit/HkmClass/PairLicense.lean`) derives all ten `ShearSummable` fields of
  `UnregDiffLicense` from two `UnregClass` memberships, together with two of `CancelLicense`'s
  nine slots (`h1`, `h2`), at the cost of a shortened moment range (the Sobolev sup trace spends
  `q > d/2` velocity moments, so the licences are stated at the reduced bundle
  `Limit.momentOrderParameters P n hn`). What remains is that `CancelLicense`'s other seven slots
  — `hmeas`, `hint`, `habs`, `hIA`, `hIC`, `hSC`, `hcommmeas`, all measure-theoretic rather than
  summability-theoretic — are still **hypotheses**, and that the `GATE-H1` energy input is a
  hypothesis of items 44-45 rather than an application of `sq_sobolevNormQ_hasDerivAt` (whose
  dominating function the assembly does not construct; the register entry now measures that
  shortfall at exactly `d` orders of two-sided pointwise decay).
- `MATH-P15-cauchy-derivloss` is narrowed to the **regularized** assembly only: blueprint items
  47-52, of which item 50 is the only genuinely new inequality, and which re-open P10's `GATE-F` as
  `GATE-F-bis`. The unregularized assembly is here.
- `MATH-P10a-uniqueness-ae` gains its second instance: the a.e. conclusion, with the continuity
  repair refused for the same reason.
