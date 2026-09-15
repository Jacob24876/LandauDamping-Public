---
module_path: LandauDamping/Limit/Existence/Gevrey/Gain.lean
import_path: LandauDamping.Limit.Existence.Gevrey.Gain
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - gevrey
  - analysis-atoms
---

# `LandauDamping/Limit/Existence/Gevrey/Gain.lean`

P20b **Layer G1** — the three scalar/measure-theoretic analytic atoms Part B's Gevrey envelope
calculus spends, and nothing else. Blueprint items 39–41. No Landau-damping object of the existence
construction appears in this file — its declarations mention only `Real.exp`, `Real.rpow`,
`CylinderFourier.latticeNorm`, `jbr` and `CylinderFourier.mixedBracket`. Downstream consumer:
`Gevrey/Envelope.lean` (item 42 and later), which builds the `GevBound` predicate this file's atoms
are eventually spent on.

**Note on names below:** every declaration in this file sits inside a `namespace` block
(`GevreyScalarInequalities` for item 39, `LandauDamping.Limit` for items 40–41), so the source
spells each one bare — the bullets below use the bare source spelling, and the qualified form is
given in prose. (An earlier draft of this page used the qualified form as the bullet's leading
identifier and failed `formalization_index.py coverage`, since the parser reads the literal source
line and does not track namespace nesting — the same hazard `AGENTS.md`'s known-issues list records
for `HiContract.lean`/`HiParam.lean`.)

## Main definitions

- `gevGaussSup` (`GevreyScalarInequalities.gevGaussSup`) — **item 39's constant**
  `Γ(λ,s,μ) = Λ(λ, μ/2, s/2)`, where `Λ` is the landed sharp supremum
  `GevreyScalarInequalities.supGevrey`: by `isGreatest_supGevrey` this is exactly
  `sup_{u≥0}(λu^s − (μ/2)u²)`, attained at the blueprint's own maximizer `u_* = (λs/μ)^{1/(2−s)}`,
  but at the **halved** Gaussian coefficient — see Compatibility notes.
- `gevGaussSup_def` — the definitional unfolding (`rfl`).

## Main theorems

- `gevGaussSup_nonneg` — `0 ≤ Γ(λ,s,μ)` for `0 ≤ lam`, `0 ≤ mu`, `0 ≤ s ≤ 2`, from
  `supGevrey_nonneg` at the halved arguments.
- `exp_gevrey_mul_exp_neg_mul_sq_le` — **item 39.**
  `e^{λu^s}·e^{−μu²} ≤ e^{Γ(λ,s,μ)}·e^{−(μ/2)u²}` for `0 ≤ λ`, `0 < s < 2`, `0 < μ`, `0 ≤ u`: half
  the Gaussian pays for the Gevrey gain, half survives. A short adapter over the landed
  `GevreyScalarInequalities.exp_gevrey_mul_exp_neg_le` at `x := u²`, `s := s/2`, `mu := μ/2`. The
  retained half-Gaussian is what closes risk R-B1 at item 49 rather than merely mitigating it.
- `exp_gevrey_mul_exp_neg_mul_sq_le_const` — item 39 with the surviving half-Gaussian discarded
  (`e^{−(μ/2)u²} ≤ 1`): the bare-constant form the blueprint item itself states. Used where the
  remaining decay is not needed.
- `summable_exp_neg_latticeNorm_rpow` (`Limit.summable_exp_neg_latticeNorm_rpow`) — **item 40**,
  the stretched-exponential lattice sum `∑_{k∈ℤ^d} e^{−δ|k|^s} < ∞` for every `δ, s > 0`. Adapter
  over the landed `Echo.summable_exp_neg_latMag_rpow` (gated at `s ≤ 1`) via comparison at
  `s' := min s 1`, legitimate because `latticeNorm k` is either `0` or `≥ 1`, never strictly between.
- `continuous_jbr_fibre`, `continuous_rpow_mul_exp_neg_jbr_rpow` — continuity helpers for item 41's
  domination and measurability.
- `integrable_rpow_mul_exp_neg_jbr_rpow` — **item 41, the polynomially weighted form.**
  `∫⟨η⟩^σ·e^{−δ⟨η⟩^s}dη < ∞` for `0 < δ`, `0 < s`, `0 ≤ σ`. Domination by `C⟨η⟩^{−(d+1)}` via the
  landed `Analysis.rpow_mul_exp_neg_rpow_le` at `p = σ+d+1`, finished by Mathlib's
  `integrable_rpow_neg_one_add_norm_sq`. Deliberately **not** the blueprint's
  `Integrable.fintype_prod` route (used elsewhere in this repo only on the literal `Pi` type `X d`,
  never on `EuclideanSpace ℝ (Fin d)`).
- `integrable_exp_neg_jbr_rpow` — item 41's unweighted form, at `σ = 0`.
- `integrable_exp_neg_mixedBracket_rpow` — **the mixed-bracket form of item 41**, which is what
  `GlobalData13`'s `hL2` and `hfinA` actually read: the mode `k` fixed, integral over the velocity
  fibre, via `⟨η⟩ ≤ ⟨k,η⟩` (`Limit.jbr_le_mixedBracket`).
- `half_add_le_mixedBracket_rpow` — `⟨k,η⟩^s ≥ ½(|k|^s + ⟨η⟩^s)` for `0 ≤ s`, from
  `|k| ≤ ⟨k,η⟩` and `⟨η⟩ ≤ ⟨k,η⟩`. What turns item 55's single Gevrey decay into the *product* of
  the lattice sum (item 40) and the fibre integral (item 41).

## Mathematical role

These are the only three facts Part B's Gevrey machinery needs that are pure scalar/measure-theoretic
analysis, with no Landau-damping content. Item 39 is the mechanism that makes item 48
(`gevBound_regQuad`, `Gevrey/Terms.lean`) cheap: the Gaussian regularizer beats the Gevrey weight
with room to spare. Items 40 and 41, split by `half_add_le_mixedBracket_rpow`, are what item 55
(`Gevrey/Fields.lean`) spends to prove `GlobalData13.hfinA`'s finiteness — item 40 is, per the
blueprint's own note, "the one genuinely absent lemma of Layer G4" before this file supplied it.

## Interval and regime

Item 39: every `0 ≤ lam`, `0 < s < 2`, `0 < mu`, `0 ≤ u`. Item 40: every `d`, `0 < delta`, `0 < s`.
Item 41: every `d`, `0 < delta`, `0 < s`, `0 ≤ sigma`. No time appears anywhere in this file.

## Compatibility notes

- **`gevGaussSup`'s constant is not the blueprint's, and the difference is not "exact."**
  `Γ(λ,s,μ) = sup(λu^s − (μ/2)u²)` — the sup at the **halved** penalty `μ/2` — is strictly *larger*
  (weaker, as a bound) than the blueprint item 39's own `sup(λu^s − μu²)` at the full penalty `μ`,
  because a smaller quadratic penalty always admits a larger supremum. `Gain.lean`'s docstring for
  `exp_gevrey_mul_exp_neg_mul_sq_le` used to read "Faithfulness: exact — stronger than the blueprint
  item"; that conflated two different axes (the retained-decay *shape* is indeed stronger; the
  *constant* is not) and has been corrected in the docstring itself. No downstream item cites the
  blueprint's literal constant value, so this is immaterial to anything landed, but it is not
  "exact" either.
- **No `alignment:` rows are owed.** Every item in this file (39, 40, 41) carries `label: —` in the
  blueprint — these are analysis facts, not statements the source tex makes. `formalization_index.py
  check` does not expect rows here.
- **This module previously had no page at all**, the only `.lean` file under `Limit/Existence/`
  in that state (audit finding B1, P20b Part B audit). Neither `formalization_index.py check` nor
  `coverage` catches this class of gap — both walk pages → sources, never sources → pages — so it
  sat unflagged from the Layer G1 landing until the Part B audit found it by exhaustive grep. This
  page closes that gap.
- **Promotion candidates.** `GevreyScalarInequalities.gevGaussSup*` and
  `exp_gevrey_mul_exp_neg_mul_sq_le*` carry no Landau-damping content and are earmarked for
  `PROM-P20-gaussian-gevrey` item (1) (`AnalysisBase/Analysis/PolyExpSharp.lean`, beside the landed
  `Analysis.rpow_mul_exp_neg_le`); `Limit.summable_exp_neg_latticeNorm_rpow` and the two
  `integrable_*_jbr_rpow` lemmas are candidates for `PROM-P10-scalars`. Neither promotion has run.

## Downstream users

`Gevrey/Envelope.lean` (item 42's `GevBound` predicate and later), `Gevrey/Terms.lean` (item 48
consumes item 39 directly), `Gevrey/Fields.lean` (item 55 consumes items 40 and 41 via
`half_add_le_mixedBracket_rpow`).

## Deferred tasks

None of its own. `PROM-P20-gaussian-gevrey` and `PROM-P10-scalars` (promotion candidates, not
formalization debt) are tracked in `_formalization/deferrals.yaml`.
