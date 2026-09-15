---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/ClassOrder.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOrder
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - hypothesis-class
  - epsilon-limit
  - uniqueness
  - velocity-moments
  - parameters
---

# The uniqueness class's moment order is `LDParameters.m`, and it is freely lowerable

## Main definitions

- `momentOrderParameters` — `P` with its velocity-moment order replaced by `n`, legal
  whenever `d/2 < n` because `LDParameters.hm` is that field's only side condition.
- `limitClassOrder` — legacy conservative choice `mm - (⌊d/2⌋ + 4)`, retained for compatibility.

## Main theorems

- `momentOrderParameters_m`, `floor_momentOrderParameters_m`, `momentOrderParameters_s`, `momentOrderParameters_sigma`, `lam_momentOrderParameters`, `q0Admissible_momentOrderParameters` — the reduced bundle changes
  the retained moment range and *nothing else* the uniqueness machine reads.
- `xlowNorm_momentOrderParameters`, `xmidNorm_momentOrderParameters`, `xlowNorm_momentOrderParameters_le`, `xmidNorm_momentOrderParameters_le` — `X_low`/`X_mid` at the
  reduced bundle are literally the truncated moment sums; truncation only
  decreases them, so every `⌊P.m⌋`-range size datum restricts for free.
- `limitClassOrder_budget`, `lt_two_mul_limitClassOrder`, `not_lt_two_mul_limitClassOrder` —
  arithmetic for the legacy conservative order, including its admissibility threshold.
- `EpsilonLimitSetup.unregClass_solution_data` — `Limit.UnregClass`'s seven **solution-side**
  fields at the `ε`-limit family, at the reduced bundle, in the class's own vocabulary,
  unconditionally.

## Mathematical role

`MATH-R9-limit-class-membership` item (b) reads *"re-parametrize `UnregClass`/`HkmSolution` by
their own moment order instead of `⌊P.m⌋`"*, and prices it as a repository-wide change. This
module measures that instruction and finds the class half of it **already satisfied**.
`Limit.xlowNorm` and `Limit.xmidNorm` — hence every `multiIndexLeDeg d ⌊P.m⌋` in `UnregClass` —
read the retained range off `LDParameters.m` and off nothing else; `LDParameters.hm : d/2 < m` is
that field's only side condition; and `P.s`, `P.sigma`, `Limit.lam`, `Limit.gevreySupOrder` and
`Limit.q0Admissible` are all independent of it. So a second bundle with a smaller `m` is a legal
`LDParameters` that lowers exactly the moment range, and no new binder has to be threaded through
`UnregClass`, `UnregDiffLicense`, the norms, or the eight `CauchyRepair` estimate files.

**The sharp order, computed rather than guessed.** Four landed families of hypothesis constrain
the order `n` at which the `ε` limit supplies a class field, and they are *not* equally tight:

| field | landed source | budget |
|---|---|---|
| `hL2`, `hfin`, `hbound` | `HkmClass/MomentL2.lean` | `n + q ≤ ⌊P.m⌋` |
| `hvel` (naming identity) | `HkmClass/Naming.lean` | `n + 1 + q ≤ ⌊P.m⌋` |
| `heqn` (truncated) | `HkmClass/MomentEquation.lean` | `n + 1 + q ≤ ⌊P.m⌋` |
| `hS3`, `hS3mid` | `HkmClass/S3Limit.lean` | `n + 2 + q ≤ ⌊P.m⌋` |

The `S3` bundle currently binds at `n+2+q`. The continuity-base repair removed one unnecessary
moment from its former `n+3+q` interface. `limitClassOrder` preserves the earlier smaller choice
for compatibility; its converse theorem concerns that particular choice, not a necessary
uniqueness threshold. Callers can use the stronger class-data signature directly.

## Interval and regime

One horizon time `t ∈ [0,T]`, every lattice mode, every velocity frequency, every Sobolev weight
order `ρ ≥ 0`; moment range `|β| ≤ n` with `n + 2 + q ≤ ⌊P.m⌋` and `d < 2q`.

## Downstream users

None yet. This is a handoff object for the packet that closes `MATH-R9-limit-class-membership`
item (b): `Limit.momentOrderParameters` is the parameter bundle that packet should instantiate the
uniqueness machine at, and `unregClass_solution_data` is the list of fields it may assume.

## Compatibility notes

- `momentOrderParameters` is `{ P with m := (n : ℝ), hm := hn }`, so every projection except `m`
  is `rfl`-equal to `P`'s; `lam_momentOrderParameters` and `q0Admissible_momentOrderParameters` are
  `rfl` and `Iff.rfl` respectively, and `gevreyMomentSupConst`/`gevreySupOrder` transport the same
  way should a consumer need them.
- The size conjunct is stated as `xlowNorm P' rho`, not `xmidNorm P' q0`, because the landed
  `EpsilonLimitSetup.sum_sobolevNormQ_limitMomentRep_le` holds at *every* `ρ ≥ 0`;
  `UnregClass.hbound`'s own shape is the case `ρ = pmidOf q0 d`, by `xmidNorm_def`.

## Deferred tasks

- `MATH-R9-limit-class-membership` — item (b) is **not** closed by this module. Both obstructions
  it named were closed the same day, elsewhere, and are recorded here so the sequence is legible:
  1. `Limit.UnregClass.hareg` was still `ContDiff ℝ ∞` of the zeroth fibre — a *separate* field of
     the class, not routed through `FieldTrace.S3RegX` and so untouched by item (a). **Closed
     2026-09-06** (item (b1)): it now reads `ContDiff ℝ (⌊P.m⌋ + 2)`, and
     `Limit.EpsilonLimitSetup.contDiff_limitCoeffRep` (`HkmClass/SolutionOnLimit.lean`) supplies it
     at the limit unconditionally.
  2. `Limit.UnregProfileSolution.hvel` and `heqn` quantified over **all** multi-indices, and `hvel`
     over all times, while the `ε` limit has the naming identity only on `multiIndexLeDeg d n` and
     on `[0,T]` and the equation only on that range and on the **open** `(0,T)`
     (`MATH-P15E-pointwise-equation-endpoints`). **Closed 2026-09-06** (item (b2)) by the
     horizon-indexed sibling `Limit.UnregProfileSolutionOn` (`Limit/Profile/UnregOn.lean`), on the
     model of `Limit.RegProfileSolutionOn`, which
     `Limit.EpsilonLimitEquationSetup.unregProfileSolutionOn_limit` inhabits at the limit.
  What remains is **not** a re-parametrization: the class still asserts `hbconj`/`hareg`/`hS3`/
  `hS3mid`/`hL2`/`hfin` at every real `t` where the limit has them on `[0,T]`, so an `UnregClassOn`
  indexed by `UnregProfileSolutionOn` is still owed; it is a pure re-index, and item (b3) blocks
  its consumer regardless.
- `MATH-P15a-uniqueness-assembly` — even with (b) closed, `Limit.hkm_uniqueness_pointwise` carries
  `Limit.UnregDiffLicense` and the `GATE-H1` energy identity `henergy` as hypotheses, whose only
  landed inhabitant is `Limit.unregDiffLicense_of_homogeneous`, at a family whose bare field
  vanishes identically. Class membership alone therefore does **not** make uniqueness at the `ε`
  limit unconditional.
- `MATH-R9-equilibrium-higher-moments` — the truncated `heqn` row of the table above carries
  `hf0bd`/`hf0line` on the equilibrium's higher velocity moments.
