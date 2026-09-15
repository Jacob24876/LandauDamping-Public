---
module_path: LandauDamping/Limit/ClosureTable.lean
import_path: LandauDamping.Limit.ClosureTable
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p18
  - closure-table
  - reg-profile
  - existence-theory
---

# `LandauDamping/Limit/ClosureTable.lean`

P18 Layer D, part 2: the **closure table** for the vector field of `eq:reg-profile`, written as Lean
rather than as prose.

`run_acceleration.md` section 1.1 is explicit: *"What class of data is closed under every operation
the packet applies? Write the closure table operation-by-operation before planning the estimates."*
P08 paid for skipping that 44 times over. Nothing here is a new estimate; every factor is landed,
and the content is the composition, the constants
(`Limit/ClosureTable/FieldFactor.lean`), and **which order each factor consumes**. No declaration
carries a source label of its own.

## The two facts that decide P20's design

`xlowNorm_regProfileRhs_le` exhibits them, and they are the reason the item is worth stating rather
than leaving implicit:

1. **The field is quadratic in `||b||_{X_low(q)}`** — the shear's field factor and its datum factor
   are both `b`. So a contraction argument needs a ball, not a global Lipschitz bound.
2. **The order-pair coupling `q+1 -> q` touches only `f^0`, which is fixed data.** The `b` side is
   measured at order `q` *everywhere* — in the field factor, in the quadratic term's datum, and in
   the streaming bracket — because `Limit.sobolevNormQ_sepsMoment_le_gain_one` buys back the order
   `Limit.sobolevNormQ_dtMoment_le` spends. The only `q+1` left is `xlowNorm P (q+1) f^0`, the
   equilibrium, which never iterates. **This is the favourable resolution of the blueprint's risk
   P18-R2**, and it is what the `N = 1` Gaussian gain of Layer A purchased.

## Main theorems

- `xlowNorm_regBg_le` — the background term is closed on `X_low(q) x X_low(q+1)`:
  `||F_eps[b_0] . grad_v f^0||_{X_low(q)} <= C_bg (1+t)^q ||b||_{X_low(q)} ||f^0||_{X_low(q+1)}`.
  Assembled from `Limit.sobolevNormQ_shearDot_vector_le_of_field_bounds` at
  `Limit.regField_modeSums_le`'s two bounds, then
  `Limit.sum_sobolevNormQ_gradVCoeff_le` for the data factor. **The constant is `eps`-free**, and
  the `q+1` sits on `f^0` alone.
- `xlowNorm_regQuadMoment_le` — the quadratic term is closed on `X_low(q)`, quadratically:
  `||S_eps(F_eps[b_0] . D_t S_eps b)||_{X_low(q)} <= C_quad(eps) (1+t)^{q+1} ||b||_{X_low(q)}^2`.
  Read `Limit.regQuadMoment` outside in and apply, in order,
  `Limit.xlowNorm_sepsMoment_le` (outer `S_eps`, `eps`-free), the shear at the field bounds, and
  `Limit.xlowNorm_dtMoment_sepsMoment_le` (inner `D_t S_eps`, the `O(1/eps)` factor). The inner
  bracket would consume `q+1`; the `N = 1` Gaussian gain returns it.
- `xlowNorm_regProfileRhs_le` — **the closure statement P20 needs.** The whole right-hand side of
  `Limit.RegProfileSolution.heqn`, `-regBg - regQuadMoment`, bounded by
  `C_rhs(eps) (1+t)^{q+1} (||b||_{X_low(q)} ||f^0||_{X_low(q+1)} + ||b||_{X_low(q)}^2)`.

## Mathematical role

The machine-checked input to P20's planning pass. Under `DEC-GA-carrier` (closed by this packet) the
endgame's existence theory runs on this carrier, and `DEC-GB-xlow-space` is the remaining gate: this
module says what the vector field satisfies, not that a Picard iteration converges.

## Downstream users

None yet, by design. P20.

## Compatibility notes

- **`Limit.ShearSummable` is an input, not a conclusion.** It is what makes `Limit.shearDot`'s
  `tsum` the intended object rather than Mathlib's junk value `0`, it is carried explicitly at both
  sheared families, and the only landed discharge anywhere is at the zero field
  (`Limit/CauchyRepair/UniqWitness.lean`). Registered as `MATH-P18-shearsummable-reg` precisely so
  that it cannot quietly be absorbed into "class hypotheses".
- **The hypothesis bundles are long and deliberately unbundled.** The blueprint elides them as
  "the class hypotheses". They are written out rather than packaged into a new `structure`, so that
  P20 can see exactly which facts about `b`, `f^0` and `W` each factor consumes before deciding what
  its iterate class should carry. That is a divergence in *form* from the blueprint's display, not
  in content.
- Every constant here inherits the multi-index count `N_m` of `Limit.xlowNorm_sepsMoment_le`
  (`MATH-P18-xlow-cardinality`).
- `eps <= 1` is needed here and not in Layers A-C; it comes from `Limit.xlowNorm_Jeps_le`, i.e. from
  the regularizer, not from the smoothing bound.

## Deferred tasks

`MATH-P18-shearsummable-reg` (the summability obligation P20's iterates must re-establish at every
step), `MATH-P18-xlow-cardinality` (the inherited cardinality factor), `DEC-GB-xlow-space` (how this
carrier gets a complete space, which is P20's first decision).
