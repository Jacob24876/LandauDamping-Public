---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/Plancherel.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.Plancherel
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
alignment:
  - label: eq:P00A-mixed-plancherel
    declaration: parseval_mixed
    status: proved
    divergence: the Plancherel constant is 1, not the (2π)^(d-n) the packet's remark
      attributes to "the existing framework". P00A defines c_d to be whatever the
      pinned framework's constant is and says so explicitly ("this packet leaves it
      as a named positive constant c_d so that P00 does not depend on normalization
      arithmetic"), and in AnalysisBase that constant is 1 — weightedCoeffSq carries
      no (2π)^d by design. So this is a transcription of the packet's own
      framework-relative definition, not a change of statement. Two consequences.
      Base/FieldTrace/Defs.lean's cd is now known to hold the OLD framework's
      balanced value and is vestigial, read by nothing but its own cd_pos. And this
      Lean statement is strictly STRONGER than the source's adapter, which carried
      six side conditions (section, pullback, Schwartz, two AEMeasurable) plus n ≤ d;
      here there are none.
tags:
  - field-trace
  - plancherel
  - mixed-fourier
  - fiber-bound
  - l2
  - vlasov-poisson
  - d1-quarantine
  - landau-damping
---

# The mixed Plancherel adapter and the per-fibre `L²` bound

P00A's `L1`, milestone `M006` — the entry point of the whole `FieldTrace` estimate chain.
Twenty declarations, arriving with Phase 4 Stage 5 slice 2.

Two things are produced: the packet's physical norm `‖h‖_{L²_{z,v}}` **represented on the
abstract coefficient field**, with a Plancherel certificate that the representation is the
genuine cylinder `L²` norm; and `fiber_L2_le`, the single fact the downstream chain consumes.

## Main definitions

- `mixedCoeffUncurry` — the bridge from the packet's curried `MixedCoeffField d n` to the
  base's uncurried `CoeffIndex d n → ℂ`. Applied at exactly one place, so the seam does not
  propagate.
- `mixedCoeffSquareIntegrand` — the pointwise `‖ĥ_k(η)‖²`, in `ℝ≥0∞`.
- `mixedCoeffSquare` — the total `∑ₖ ∫ ‖ĥ_k‖²`, **defined as the base's `weightedCoeffSq` at
  weight `1`** rather than re-declared. Total: no summability, measurability or `L²`
  hypothesis, inherited from the base functional.
- `MixedCoeffL2` — `L²`-membership of the data, as finiteness of `mixedCoeffSquare`.
- `mixedL2NormSq`, `mixedL2Norm` — the packet's `‖h‖²_{L²_{z,v}}` and `‖h‖_{L²_{z,v}}`.
  **Constant-free**; see the divergence row.
- `coeffFieldOf` — the coefficient field `ĥ = Fcyl h` of a genuine cylinder `L²` element,
  curried. The direction that produces admissible data for the chain.

## Main theorems

- `mixedCoeffUncurry_apply`, `mixedCoeffUncurry_coeffFieldOf` — the two `rfl` bridges,
  both `@[simp]`.
- `mixedCoeffSquare_eq_tsum_lintegral` — the packet's series form. This is the base's
  `weightedCoeffSq_one`, its "normalization anchor", read through the currying bridge.
- `mixedCoeffFiberSquare_le` — **the unconditional fibre bound**: the `k`-fibre square is `≤`
  the total, a single nonnegative summand against an `ℝ≥0∞` `tsum`. No hypothesis at all; this
  is `ENNReal.le_tsum`, and it is what makes `fiber_L2_le` unconditional.
- `mixedL2NormSq_def`, `mixedL2NormSq_nonneg`, `mixedL2Norm_def`, `mixedL2Norm_nonneg` —
  displays and nonnegativity. Nonnegativity holds for the junk value too (`toReal ⊤ = 0`).
- `parseval_mixed` — **`eq:P00A-mixed-plancherel`, and hypothesis-free.** The packet's mixed
  Plancherel identity, `CylinderFourier.weightedFourierSq_one` read through the bridge.
- `mixedCoeffL2_coeffFieldOf` — the coefficient field of an `L²` element is `L²`.
- `mixedL2Norm_coeffFieldOf` — **`mixedL2Norm (ĥ) = ‖h‖` on the nose, with no constant.** The
  statement that licenses reading `mixedL2Norm` as the packet's `‖h‖_{L²_{z,v}}` throughout the
  chain, and the reason the constant-free choice is the faithful one.
- `mixedCoeffSquare_congr_ae`, `mixedL2Norm_congr_ae` — both functionals see only the
  `coeffMeasure`-a.e. class of their argument. `weightedCoeffSq_congr_ae` read through the
  currying bridge. **Added by `P16a`**, because the difference bound below is not a corollary of
  pointwise linearity.
- `mixedCoeffUncurry_coeffFieldOf_sub_ae` — the pointwise difference of two coefficient fields
  agrees a.e. with the coefficient field of the difference. `Fcyl` is linear and the `Lp`
  coercion is additive **only a.e.**, which is exactly why the next item is stated on the norms.
- `mixedL2Norm_coeffFieldOf_sub` — **the difference form of the Plancherel certificate**,
  `mixedL2Norm (ĥ₁ − ĥ₂) = ‖h₁ − h₂‖_{L²}`, with no constant. This is the shape
  `pullbackField_lipschitz_diff` consumes, its right-hand side being `mixedL2Norm (a₁ − a₂)` for
  two *independently chosen* `Lp` representatives. **Added by `P16a`**: the blueprint's item 8
  asked for the pointwise identity `coeffFieldOf (F − G) = coeffFieldOf F − coeffFieldOf G`,
  which is **false** — an `Lp` coercion is additive only a.e.
- `fiber_L2_le` — **the consumed deliverable**: `‖ĥ_k‖_{L²_η} ≤ ‖h‖_{L²_{z,v}}` for every
  `h ∈ L²` and every mode `k`. **No Schwartz or regularity hypothesis** — only `L²`-membership,
  which is what makes the entire `M008` chain unconditional in the data's regularity.

## Mathematical role

`fiber_L2_le` is the only export the rest of the block uses, and it is deliberately weak: a
single per-mode bound with no regularity content. Everything quantitative downstream — the
`W^{q,2}` fibre bound, the sup-embedding, the field bounds — is built on top of it by adding
regularity to the *fibre*, never by strengthening this.

## What the base already had, and a blueprint correction

**`eq:P00A-mixed-plancherel` is base-covered, hypothesis-free, with constant `1`.**
`CylinderFourier.weightedFourierSq_one` reads `weightedFourierSq 1 f = ‖f‖ₑ²`, which unfolds
to exactly the packet's display. Plancherel is not re-derived here, and neither is the source's
adapter re-ported: `parseval_mixed` restates the base theorem in the packet's vocabulary.

**The Stage-5 blueprint's finding (d) — "nothing in this block is base-covered" — was wrong in
this direction.** It was checked against the five names in the *deliverable* list
(`inverseFourierSeries`, `iteratedCoordDerivX`, `iteratedPhaseDeriv`, `mixedL2Norm`,
`supSobolevNorm`), all five of which are genuinely absent. It did not check the **ingredients**,
and two of those are covered: `mixedCoeffSquare` is `weightedCoeffSq 1` across the currying
seam, and `parseval_mixed` is `weightedFourierSq_one`.

This is the **mirror image of the Stage-4 `etaFreqSq` error** — there a coverage claim was too
strong, here too weak — and the same discipline fixes both: resolve coverage against a `def`,
and apply the check to the ingredients rather than to the interface. Recorded in the staging
plan's standing notes, because the interface-level check is what the blueprint's own §7 risk
prescribes and it is not sufficient.

**The dividend is real but bounded.** It removes the source's entire six-hypothesis contract
and the `mixed_plancherel_balanced` machinery behind it. It does not shrink `M007`/`M008`.

## The Plancherel constant is `1`, and why that is faithful

P00A writes `‖h‖² = c_d ∑ₖ ∫|ĥ_k|²` and its own remark says the packet "leaves it as a named
positive constant `c_d` so that P00 does not depend on normalization arithmetic", attributing
the figure `(2π)^{d-n}` to "**the existing framework**". So `c_d` is *defined* to be the pinned
framework's Plancherel constant — and in `AnalysisBase` that is `1`.

Hence `mixedL2NormSq` carries no constant factor, `mixedL2Norm` is the genuine `L²` norm
(`mixedL2Norm_coeffFieldOf`), and `fiber_L2_le` loses the packet's `c_d^{-1/2}` prefactor
because that prefactor is `1`.

**`Defs.cd` is therefore vestigial, and its value is now known to be wrong for this
framework.** `cd d n = (2π)^{d-n}` transcribes the old repository's *balanced* normalization.
It is read by nothing but its own `cd_pos`, exactly as the Stage-4 page predicted ("no consumer
reads its value"), so nothing is broken — but it must not be reintroduced into a norm. It is
left in place rather than edited: changing a shipped module's definition mid-slice would be a
larger change than the situation warrants, and the `Q-LA-1` sign-off that kept `c_d` abstract
is still the right call.

## The currying seam, third appearance

The base's functional takes uncurried `CoeffIndex d n → ℂ`; every P00A object is a function of
the curried `MixedCoeffField d n` that Stage 4 committed to. `mixedCoeffUncurry` is the bridge.
This is the third appearance of this seam (Stage 3's `weightedCoeffSq`, Stage 4's uncurried
bootstrap coefficient fields), and it is a consequence of the base's `D2-a` currying gate, not
a recurring accident.

## Why the norm sits on the coefficient field, not on a physical `f`

Following the source and for its stated reason: every other P00A object (`Seps`, `Jeps`,
`densityTrace`, `field`) is a function of the abstract coefficient field. Re-expressing the
chain on `CylinderL2 d n` would be the larger change and would fight the block's design.
`parseval_mixed` is the certificate that the representation coincides with the genuine
cylinder `L²` square.

## The source's `OQ-1` is now moot rather than resolved

The source flagged `OQ-1`: the risk that its Plancherel adapter's Schwartz/measurability
hypotheses would leak into the consumed fact. They do not — `fiber_L2_le` is
`√(fibre) ≤ √(total)` and carries only `MixedCoeffL2`. But under the base's Plancherel those
hypotheses have vanished from `parseval_mixed` as well, so **there is no conditional adapter
left to be conditional about.** Recorded because the source spends a docstring section on the
resolution path, and a reader comparing the two files will find it absent here.

## Downstream users

None yet. `fiber_L2_le` and `mixedL2Norm` are consumed from slice 4 onward (`M008`'s fibre
bounds), and `mixedL2Norm` is one of the 19 external deliverables — Stage 6's
`RegularizedNonlinearFourier` and Stage 7 read it.

## Compatibility notes

- Imports `Mathlib`, `AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.CoeffSq` and
  `LandauDamping.Base.FieldTrace.Defs`.
- **`eq:P00A-mixed-plancherel`'s row moved here** from the `Base/FieldTrace/Defs` page, where it
  stood `not-formalized` with the note that only `c_d` and its positivity were formalized. One
  label, one declaration, one page — the same treatment `eq:main-density` got when
  `Volterra/Uniqueness` closed it.
- **`mixedCoeffSquareIntegrand` is written with `‖·‖ₑ ^ 2`**, not the source's
  `ENNReal.ofReal (‖·‖ ^ 2)`. The same value; the base-native spelling is what makes
  `mixedCoeffSquare_eq_tsum_lintegral` a direct citation of `weightedCoeffSq_one` rather than a
  conversion.
- **The source's local `MeasureSpace UnitAddCircle` instance override is not needed.** It
  existed to reconcile `mixed_plancherel_balanced`'s baked-in Haar measure against Mathlib's
  default `AddCircle.measureSpace 1`; the base's `torusMeasure` settles that upstream.
- **`mixedFourierCoeffs`, `MixedSectionCoeff`, `MixedSectionPullback`,
  `MixedSectionEuclideanSchwartz`, `mixedCylinderL2SquareCurried` and
  `mixedCylinderUncurry` are all absent** — they were the source adapter's hypothesis
  vocabulary, and the base's hypothesis-free Plancherel makes every one of them unnecessary.
  `coeffFieldOf` replaces `mixedFourierCoeffs`.
- **Migrated** from `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 1–207, with
  `mixedCoeffSquareIntegrand` / `mixedCoeffSquare` / `MixedCoeffL2` from
  `PDE/HarmonicAnalysis/MixedCylinderFourier.lean` lines 120–133, at TestProject tag
  `phase4-reference` (`d806e17`).

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`Defs.cd` should be retired or re-valued** at the Stage-5 close, once it is certain no
  consumer wants it. It currently holds the old framework's constant; leaving a wrong-valued
  named constant in a shipped module is a trap even when nothing reads it.
- **Not a promotion candidate** — everything here is stated on `MixedCoeffField`, the
  Vlasov–Poisson-specific coefficient surface of `Base/FieldTrace/Defs.lean`.
