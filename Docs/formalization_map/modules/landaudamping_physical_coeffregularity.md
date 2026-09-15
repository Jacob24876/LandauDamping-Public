---
module_path: LandauDamping/Physical/CoeffRegularity.lean
import_path: LandauDamping.Physical.CoeffRegularity
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - harmonic-analysis
  - fourier
  - regularity
  - measurability
  - velocity-moments
  - physical-side
  - uniqueness
---

# Regularity of the mixed coefficient field of a physical competitor

## Main theorems

- `physCoeff_eq_velocityAnalysis_boxCoeff` — **the Fubini swap the whole module is read off**:
  `physCoeff u k η = velocityAnalysis (v ↦ boxCoeff (x ↦ u x v) k) η`. `Limit.physCoeff` is defined
  with the `x`-integral outside, which hides the `η`-dependence under an `x`-integral; this is the
  same number with the `v`-integral outside, after which the entire `η`-dependence is a single
  velocity transform of one fixed function. The two constant factors of `Limit.boxCoeff` pull
  through both integrals and the interchange is `MeasureTheory.integral_integral_swap` on the
  integrand `(x, v) ↦ u x v · e^{-i⟪η,v⟫} · e^{-i⟪k,x⟫}`, whose modulus is `‖u x v‖` because both
  characters are unimodular (`Limit.norm_exp_neg_I_mul_ofReal`, `Limit.norm_boxChar`).
- `integrable_velocityBracket_pow_mul_of_memPhysHkEll` — **the dominating family**:
  `⟨v⟩^{n}‖u‖ ∈ L¹(Q_d × ℝ^d)` for a member of `H^K_L`, whenever `n ≤ L` leaves the slack
  `d < 2(L − n)`. This is `Limit.integrable_physMoment_of_memPhysHkEll`'s Cauchy–Schwarz with the
  velocity monomial replaced by the bracket itself: `⟨v⟩^{n}‖u‖ = ⟨v⟩^{−(L−n)} · (⟨v⟩^{L}‖u‖)`,
  the first factor `L²` by `Limit.memLp_velocityBracket_neg_pow` under the slack, the second by
  `Limit.memLp_velocityBracket_pow_mul_of_mem`. The split is an **identity**, not an estimate.
- `integrable_boxCoeff_fibre` — the velocity fibre `v ↦ boxCoeff (x ↦ u x v) k` of a jointly
  integrable `u` is itself integrable. The position character is unimodular, so this is
  `MeasureTheory.Integrable.integral_prod_right` on the box leg followed by
  `MeasureTheory.Integrable.const_mul` for `Limit.boxCoeff`'s constant.
- `integrable_pow_mul_norm_boxCoeff_fibre` — **`Real.contDiff_fourier`'s hypothesis, discharged at
  one order `n`**: `‖v‖^{n}‖boxCoeff (x ↦ u x v) k‖ ∈ L¹(ℝ^d)`. The velocity norm is dominated by
  the bracket (`‖v‖ ≤ ⟨v⟩`, from `CylinderFourier.velocityBracket_sq`), `Limit.norm_boxCoeff_le`
  moves the remaining factor inside the box integral, and the result is the `v`-marginal of the
  product-measure integrability the previous item supplies.
- `contDiff_physCoeff_of_integrable` — **the core smoothness statement**, stated against the
  integrability it actually uses rather than against a regularity class: `η ↦ physCoeff u k η` is
  `C^N` whenever `u` is integrable on `Q_d × ℝ^d` and `⟨v⟩^{n}‖u‖` is integrable for every
  `n ≤ N`. After the swap and the dilation bridge `Limit.velocityAnalysis_eq_fourier` the map is
  `𝓕 g ∘ ((2π)⁻¹ • ·)` for the single fixed `g v = boxCoeff (x ↦ u x v) k`, so Mathlib's
  `Real.contDiff_fourier` applies and the outer map is `contDiff_const_smul`.
- `contDiff_physCoeff_velocityFreq` — **blueprint item 19.19 on the velocity frequency**: the
  analysis map of a member of `H^K_L` is `C^N` in `η`, at every lattice frequency, whenever
  `N ≤ L` and `d < 2(L − N)`. The previous item at the two integrability inputs the class supplies.
- `contDiff_physMomentCoeff_fibre` — **blueprint item 19.19, the `hareg` field verbatim**:
  `ContDiff ℝ N (fun z : X d => physMomentCoeff u 0 k (xToEuclidean z))` under the same two side
  conditions. `Limit.physMomentCoeff u 0 = Limit.physCoeff u` (`physMomentCoeff_zero`), and
  `FieldTrace.xToEuclidean` is the coercion of `FieldTrace.piLpCLE d`'s inverse, a continuous
  linear equivalence of the shared vector space `Fin d → ℝ`, so composing with it costs nothing.
- `continuous_physMomentCoeff_fibre` — **continuity of the `α`-th moment's coefficient fibre**, the
  `N = 0` case of the core at the moment-shifted integrand `v^α u`. `Limit.physMomentCoeff u α` is
  `Limit.physCoeff (v^α u)` by definition and `Limit.integrable_physMoment_of_memPhysHkEll` is
  exactly its integrability, so no new class membership for `v^α u` is derived.
- `aestronglyMeasurable_physMomentCoeff_fibre` — the fibrewise form of the `hmeas` field: each
  velocity fibre is a.e.-strongly measurable, being continuous.
- `aestronglyMeasurable_physMomentCoeff` — **blueprint item 19.17, the `hmeas` field**: the
  uncurried coefficient field `mixedCoeffUncurry (physMomentCoeff u α)` is a.e.-strongly measurable
  for `coeffMeasure d d = count ⊗ volume`. The lattice leg is countable with measurable singletons,
  so fibrewise measurability suffices: this is `AnalysisBase`'s
  `CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice`, not a second gluing argument.

## Mathematical role

The physical uniqueness argument presents a competitor `u ∈ H^K_L` to the ε-limit layer as a
coefficient field, and `Limit.UnregClassOn` asks two regularity questions about that field which
`Limit.physCoeff`'s own definition cannot answer: is it measurable against `coeffMeasure` (`hmeas`,
item 19.17), and is its zeroth-moment fibre `C^N` in the velocity frequency (`hareg`, item 19.19)?
Both are invisible in the defining spelling, where the `η`-dependence sits under an `x`-integral.

`physCoeff_eq_velocityAnalysis_boxCoeff` is the one substantive step of the module and it makes
both questions trivial at once: turned inside out, the coefficient field is a **single Fourier
transform of one fixed function of `v`**, and every regularity statement about it is Mathlib's
`Real.contDiff_fourier` at that function plus the dilation bridge. Everything after the swap is a
corollary — the `hmeas` field is the `N = 0` case glued over the countable lattice, the `hareg`
field is the general case composed with a re-norming.

**What forces the `L` floor.** `contDiff_physMomentCoeff_fibre` is the field with the tightest
velocity-moment budget in the whole R10 packet. `Real.contDiff_fourier` at order `N` asks for
`‖v‖^n‖g v‖ ∈ L¹` for every `n ≤ N`, which on the physical side is the bracket-weighted
integrability `⟨v⟩^{N}‖u‖ ∈ L¹(Q_d × ℝ^d)`; that is `Physical/MomentIntegrability.lean`'s
Cauchy–Schwarz with the moment budget spent twice over, hence the pair

    N ≤ L      and      d < 2 (L − N)

carried, verbatim and unweakened, by every declaration of this module. At the `hareg` order
`N = ⌊P.m⌋ + 2` these read `⌊P.m⌋ + 2 ≤ L` and `d < 2(L − ⌊P.m⌋ − 2)`; that pair, and nothing else,
is what `Limit.physClassFloorL` must clear.

## Interval and regime

Every dimension `d`, every pair of orders `K, L : ℕ`, every smoothness order `N : ℕ`, every
multi-index `α` and every lattice frequency `k`; on the box `Q_d = (0, 2π]^d` times the full
velocity space `ℝ^d`, with joint reference measure `Limit.physProdMeasure d`. The two arithmetic
side conditions are the only constraints, and they are stated as inequalities on the free binders
rather than at a numeral. Nothing in the module mentions the Vlasov equation, a field, a plasma or
a time variable.

The first four theorems are stated against **integrability hypotheses**, not against the class:
`physCoeff_eq_velocityAnalysis_boxCoeff`, `integrable_boxCoeff_fibre`,
`integrable_pow_mul_norm_boxCoeff_fibre` and `contDiff_physCoeff_of_integrable` ask only for what
they spend. That is deliberate — it is what lets `continuous_physMomentCoeff_fibre` apply the core
at the shifted integrand `v^α u` without re-deriving `MemPhysHkEll` for it.

## Downstream users

None inside this file's own layer yet. This is the regularity half of Layer C of
`_formalization/r10_physical_uniqueness.blueprint.md`: `contDiff_physMomentCoeff_fibre` is the
`hareg` field and `aestronglyMeasurable_physMomentCoeff` the `hmeas` field of the physical
competitor's `Limit.UnregClassOn` data
(`LandauDamping/Limit/EpsilonLimit/HkmClass/ClassOn.lean`), and the two side conditions they carry
are the inequalities the packet's `L`-floor is computed from.

## Compatibility notes

- **No statement changed while the proofs were filled.** The ten scaffolded signatures stand
  exactly as approved, side conditions included; in particular `hN : N ≤ L` and
  `hslack : d < 2 * (L - N)` (truncated ℕ subtraction, discharged by `omega` at each use) are
  unweakened, so the `L`-floor arithmetic downstream is unaffected.
- **The module imports `LandauDamping/Physical/VelocityIntegral.lean`** for `Limit.boxChar`,
  `Limit.norm_boxChar`, `Limit.continuous_boxChar` and `Limit.boxCoeff_eq_boxMeasure_integral`.
  The last of these is the `∂(boxMeasure d)` spelling of `Limit.boxCoeff`, which is what makes the
  Fubini swap a rewrite rather than a measure-theoretic argument: `Limit.physProdMeasure d` is
  `(boxMeasure d).prod volume` by `rfl`. The character is **not** re-declared here, for the reason
  that file's own docstring records.
- **`Limit.norm_boxCoeff_le` is stated as a set integral over
  `CylinderFourier.Internal.TorusBox.sourceBox d`, while `Integrable.integral_prod_right` produces
  a `∂(boxMeasure d)` integral.** The two agree by `rfl` (`boxMeasure d` *is*
  `volume.restrict (sourceBox d)`), so `integrable_pow_mul_norm_boxCoeff_fibre` bridges them with a
  single `rfl`-backed `have` and no measure-theoretic lemma.
- **`ContDiff` at a natural order is spelled `ContDiff ℝ ((N : ℕ) : WithTop ℕ∞)`**, matching
  `Limit/EpsilonLimit/HkmClass/ClassOn.lean`'s `hareg` and `Physical/MomentSobolev.lean`.
  Mathlib's `Real.contDiff_fourier` binds its order at `ℕ∞`, so the core carries one `norm_cast`
  step between `((N : ℕ∞) : WithTop ℕ∞)` and `((N : ℕ) : WithTop ℕ∞)`; it is the only cast in the
  module.
- **`‖v‖ ≤ ⟨v⟩` is derived from `CylinderFourier.velocityBracket_sq` inside
  `integrable_pow_mul_norm_boxCoeff_fibre`, not declared.** `AnalysisBase` exports the
  *coordinatewise* `abs_apply_le_velocityBracket` and the *upper* bound
  `velocityBracket_le_one_add_norm`, but no norm-to-bracket lemma under that name; the two-line
  `Real.sqrt_sq` derivation is written locally rather than adding an eleventh public declaration
  for it.
- **The module carries `attribute [local instance 101] secondCountableTopologyEither_of_left`**,
  the same priority bump `Physical/EquilibriumClass.lean` carries and for the same measured reason:
  without it the `SecondCountableTopologyEither` side condition on product-measure
  `AEStronglyMeasurable` goals over `X d × ℝ^d` reports a *deterministic typeclass timeout* that
  looks like a real elaboration failure and is not one.
- No source `label:` applies to any declaration here, hence **no `alignment:` row**: these are the
  helper fields of blueprint items 19.17 and 19.19, and the fidelity of the class they serve is
  recorded on `landaudamping_physical_momentsobolev.md`.

## Deferred tasks

- **Promotion candidate to `AnalysisBase`, not promoted in this packet.** Nothing in this file
  mentions Vlasov, a plasma, a field or Landau damping: it is a Fubini interchange between a
  periodic-box Fourier coefficient and a Euclidean velocity transform, plus `Real.contDiff_fourier`
  read through a dilation. It travels with the batch already registered as `PROM-R10-phys-hkell`
  (and alongside `Physical/Analysis.lean`, `Physical/Multiplier.lean`,
  `Physical/CoeffMultiplier.lean`, which record the same candidacy for the same reason): the
  promoted interface should be the one Layers C–E actually spend, which is not yet settled. No new
  register entry is filed — this module postpones nothing that entry does not already cover.
