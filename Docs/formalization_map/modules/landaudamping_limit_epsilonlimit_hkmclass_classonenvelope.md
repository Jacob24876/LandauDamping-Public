---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/ClassOnEnvelope.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOnEnvelope
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - hypothesis-class
  - epsilon-limit
  - uniqueness
  - velocity-moments
  - sobolev-trace
---

# The pointwise envelopes of the horizon-indexed uniqueness class

## Main theorems

- `UnregClassOn.envBound_moment` — the `(k,η)`-uniform pointwise envelope
  `⟨k,η⟩^{σ_𝒰}·‖â_β(t,k,η)‖ ≤ C_sup(d,q,0,0,σ_𝒰)·M` of a horizon-class member's retained
  moments, on `t ∈ [0,T]`, at `|β| + q ≤ ⌊P.m⌋` with `d < 2q`.
- `UnregClassOn.envBound_f0_moment` — its equilibrium twin at order `q₀ + 1`, with no time binder
  because the equilibrium is a datum rather than a limit.
- `UnregClassOn.hasPolynomialEnvelopeOn` — the same solution-side envelope packaged as
  `Limit.HasPolynomialEnvelopeOn U.a T σ_𝒰 (C_sup·M) n` on any reduced range `n + q ≤ ⌊P.m⌋`.

## Mathematical role

`Limit.UnregClass` already carries all three facts (`Limit.UnregClassAtOrder.envBound_moment` at
`Limit.UnregClass.atOrder_uniqSigma`, `Limit.UnregClass.envBound_f0_moment`,
`Limit.UnregClass.hasPolynomialEnvelopeOn`), but only for an **untruncated**
`Limit.UnregProfileSolution` asserted at every real time. The `ε` limit and the R10 physical
competitor are both produced as `Limit.UnregProfileSolutionOn`/`Limit.UnregClassOn` on a closed
horizon, so the uniqueness bridge needs the envelopes read off *that* data. This module supplies
them, and it is transcription rather than new mathematics: every hypothesis slot of
`Limit.sobolevWeight_mul_norm_moment_le_xlowNorm_of_le` is a horizon field evaluated at
`ht : t ∈ Set.Icc 0 T`, and the untruncated proofs go through with that one extra argument.

Two small simplifications relative to the templates are worth recording:

- the naming identity needs **no** `Limit.isVelocityMomentFamilyOn_of_full` wrapper, because
  `Limit.UnregProfileSolutionOn.hvel` is already truncated to the retained range;
- no `0 ≤ T` hypothesis is carried anywhere — on an empty horizon every statement here is
  vacuous, so the blueprint's `hT : 0 ≤ T` would have been a dead binder.

## Interval and regime

`t ∈ Set.Icc 0 T` wherever a time appears; every retained multi-index with `|β| + q ≤ ⌊P.m⌋` and
`d < 2q`; every lattice mode `k` and velocity frequency `η`. The envelope constants
`C_sup(d,q,0,0,σ_𝒰)·M` and `C_sup(d,q,0,0,q₀+1)·M` are bound outside every quantifier over `t`,
`β`, `k`, `η` — they depend on `d`, `q`, the class order and the class size, and on nothing
solution-specific.

## Downstream users

`LandauDamping/Book/PublicAssembly/UniquenessOn.lean` —
`Limit.EpsilonLimitEquationSetup.unique_against_unregClassOn` reads the competitor's solution-side
envelope from `hasPolynomialEnvelopeOn` and its equilibrium envelope from `envBound_f0_moment`,
which is the whole reason this module exists.

## Compatibility notes

- The three theorems are helpers with **no source label**: they are the landed `UnregClass`
  statements re-read at `UnregClassOn`, and the labels those statements cite (`lem:P11-sup`)
  already sit on the untruncated originals. Hence no `alignment:` rows here.
- Feeding a horizon solution into the Sobolev sup trace required one **hypothesis weakening** in
  `LandauDamping/Limit/EpsilonLimit/HkmClass/MomentSupFinite.lean`: `s3RegX_moment_of_le`,
  `sobolevWeight_mul_norm_moment_le_xlowNorm_of_le` and `norm_moment_le_xlowNorm_of_le` used to
  demand fibre measurability at **every** multi-index, while their proofs read it only on the
  retained range (the shift chain stays inside it, by `Limit.add_mem_multiIndexLeDeg`). The three
  now ask for `∀ α ∈ multiIndexLeDeg d ⌊P.m⌋, ∀ k, AEStronglyMeasurable (H α k) volume`. This is a
  strict generalization — no conclusion moved — and it is what lets
  `Limit.UnregProfileSolutionOn.measFibre`, truncated in `α` because off the retained range the
  `ε`-limit family is a junk filter limit, feed the trace at all. The five call sites in
  `PairLicense.lean`, `PairCancel.lean`, `FlatEnvelope.lean` and `ClassSymmetricS3.lean` (twice)
  absorb it as a `fun α _ => …`.

## Deferred tasks

- `MATH-R10-physical-class-order` — the order at which these envelopes are read is `σ_𝒰`, the
  strengthened class order this packet's `GATE U1` fixed; the envelopes say nothing about whether
  the source's displayed order would suffice.
- `MATH-P15a-uniqueness-assembly` — these are single-solution *size* data only. They license the
  comparison estimates; they do not by themselves make uniqueness at the `ε` limit unconditional.
