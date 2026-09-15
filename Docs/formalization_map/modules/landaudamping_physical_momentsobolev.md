---
module_path: LandauDamping/Physical/MomentSobolev.lean
import_path: LandauDamping.Physical.MomentSobolev
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
alignment:
  - label: thm:MV
    declaration: MemPhysHkEll
    status: partial
    divergence: the class additionally requires `K` continuous derivatives of the joint function, where `cleanLD.tex`'s `H^k_ell` asks only for `K` weak ones, and the admissibility of `K`, `L` is asserted at the strengthened floors `physClassFloorK`/`physClassFloorL` rather than at the source's displayed `k > d/2+1`, `ell > d/2` (register entry MATH-R10-physical-class-order).
tags:
  - hypothesis-class
  - function-spaces
  - velocity-moments
  - uniqueness
  - physical-side
---

# The physical moment-Sobolev class `H^k_ℓ(𝕋^d × ℝ^d)`

## Main definitions

- `physProdMeasure` — the source's `L²_{x,v}(Q_d × ℝ^d)` reference measure: the box measure of
  `Q_d = (0, 2π]^d` (total mass `(2π)^d`) tensored with velocity Lebesgue measure. Defined as
  `AnalysisBase`'s `CylinderFourier.Internal.TorusBox.boxCylinderMeasure d d`, i.e. reuse, not a
  second encoding.
- `physMoment` — `v^α u` as a function on the product `Q_d × ℝ^d`, built on `AnalysisBase`'s
  `CylinderFourier.velMonomial`.
- `MemPhysHkEll` — the class itself, at **free** integer orders `K, L` (GATE U1-c): the joint
  function is `C^K`, and every moment `v^α u` with `|α| ≤ L` has all derivatives of order `≤ K`
  in `L²(physProdMeasure d)`.
- `physHkEllNorm` — the source's displayed finite quantity, as a single real number.
- `physClassFloorK`, `physClassFloorL` — the named order floors `5d+6` and `2d+4`. Downstream
  hypotheses read `physClassFloorK d ≤ K`, never `K = 5*d+6`.

## Main theorems

- `physProdMeasure_def`, `physProdMeasure_eq_boxCylinderMeasure`, `instSigmaFinitePhysProdMeasure` — the
  reference measure unfolds to the product, is literally `AnalysisBase`'s source-coordinate
  cylinder measure at `n = d`, and is σ-finite (the position leg is finite, the velocity leg
  Lebesgue).
- `exists_norm_bound_of_continuous_periodic` — a continuous `PeriodicBox.PeriodicX2pi` function on
  the cover `X d` is bounded, with the constant bound **before** the point. Periodicity moves every
  point into the compact cube `[0, 2π]^d` (via `Int.fract` of `x i / (2π)`), where continuity gives
  the bound.
- `physMoment_apply`, `physMoment_zero` — the defining identity, and `v^0 = 1`.
- `MemPhysHkEll.contDiff`, `MemPhysHkEll.memLp` — the two projections of the class.
- `physHkEllNorm_nonneg` — the displayed quantity is nonnegative.
- `eLpNorm_ne_top_of_memPhysHkEll` — each summand of `physHkEllNorm` is finite **for a member of
  the class**; this is the statement that makes the `ENNReal.toReal` in `physHkEllNorm` junk-free,
  stated beside the definition rather than relied on silently.
- `eLpNorm_le_physHkEllNorm` — a single moment/derivative `L²` norm is at most the whole `H^K_L`
  norm. This is the form every later layer spends, and the reason `physHkEllNorm` exists.
- `memPhysHkEll_mono` — monotonicity in both orders. **This is what makes GATE U1-c's free binders
  `K, L` usable**: a downstream class field is proved once at the floors and transported up to the
  caller's orders through it.
- `physClassFloorK_eq_pmid` — the `K`-floor is exactly `pmidOf (uniqSigma ((d:ℝ)+1) d) d`, tying
  the named constant to the ε-limit layer's order bookkeeping rather than to a numeral.
- `physClassFloorK_pos`, `physClassFloorL_pos`, `lt_physClassFloorK`, `lt_physClassFloorL` — the
  floors are positive and exceed `d`; the latter two are what the analysis and competitor-class
  layers consume.

## Mathematical role

`cleanLD.tex`'s uniqueness statement is posed on the **physical** side: a `2π`-periodic-in-`x`
competitor `u : 𝕋^d × ℝ^d → ℂ` in `H^k_ℓ`, where `H^k_ℓ` asks that each velocity moment `v^α u`
with `|α| ≤ ℓ` have `k` derivatives in `L²_{x,v}`. Everything this repository has proved about
uniqueness lives on the **coefficient** side (the ε-limit's `UnregClass`/`UnregProfileSolutionOn`
vocabulary), so the physical statement needs its own class object before any bridge can be built.
This module is that object, and nothing more: it fixes the reference measure, the moment, the class
and its norm, and proves the four structural facts (boundedness of a continuous periodic function,
finiteness of each summand, the single-summand bound, monotonicity in the orders) that the analysis
map, the competitor class and the competitor's equation consume.

**Why the orders are free binders.** GATE U1-c chose `K, L : ℕ` as free binders constrained only by
`physClassFloorK d ≤ K`, `physClassFloorL d ≤ L`, rather than fixed numerals. That is only workable
because `memPhysHkEll_mono` exists: a class field proved once at the floor transports to any larger
pair, so no layer has to re-derive an estimate at the caller's orders.

**Why the floors are named.** `AGENTS.md` requires every constant to be a named `def`, and
`physClassFloorK_eq_pmid` is what keeps `5d+6` from being a magic number: it is `p_mid` at the
uniqueness threshold `σ_𝒰 = uniqSigma ((d:ℝ)+1) d`, i.e. the same order the ε-limit layer's own
class data is stated at.

## Interval and regime

Every dimension `d` (the statements elaborate and hold at `d = 0` and `d = 1`; blueprint risk R6 was
probed before any proof was written) and every pair of orders `K, L : ℕ` — **no** admissibility
floor is imposed at this layer, the floors are only *named* here. The domain is the box
`Q_d = (0, 2π]^d` times the full velocity space `ℝ^d`, with reference measure `physProdMeasure d`
of total mass `(2π)^d · ∞`. `exists_norm_bound_of_continuous_periodic` is stated for an arbitrary
normed target `F`, over the whole cover `X d`.

## Downstream users

None yet inside this file's own layer. This is Layer A of
`_formalization/r10_physical_uniqueness.blueprint.md`; Layers B–E
(`Physical/Analysis.lean`, `Physical/Field.lean`, `Physical/CompetitorClass.lean`,
`Physical/CompetitorEquation.lean`, `Physical/Competitor.lean`) are stated against
`MemPhysHkEll`, `physHkEllNorm` and the floors, and `eLpNorm_le_physHkEllNorm` plus
`memPhysHkEll_mono` are the two lemmas they spend.

## Compatibility notes

- The periodicity notion is `PeriodicBox.PeriodicX2pi`, the repo's **standing** one — the one that
  factors through `CylinderFourier.Internal.TorusBox.boxToTorus`. Blueprint item 19.1 offered a new
  `Periodic2Pi'`; it was **not** declared, because a second periodicity notion is exactly the
  hygiene failure `_formalization/run_acceleration.md` §1.3 records. What landed instead is the
  compatibility lemma the later layers actually need,
  `exists_norm_bound_of_continuous_periodic`.
- `physProdMeasure` is *definitionally* `CylinderFourier.Internal.TorusBox.boxCylinderMeasure d d`
  (`physProdMeasure_eq_boxCylinderMeasure` is `rfl`), so every landed `AnalysisBase` fact about the
  source-coordinate cylinder measure — `map_boxToCylinder`, `lintegral_boxCylinder` — applies
  verbatim after that rewrite.
- `eLpNorm_le_physHkEllNorm` carries the class membership as a hypothesis it does not use in the
  proof: the inequality between `ENNReal.toReal`s is true without it, but without
  `MemPhysHkEll` the left-hand side may be the junk value `(⊤ : ℝ≥0∞).toReal = 0` and the bound
  would be vacuous rather than informative. The hypothesis binder is written `_h` so the unused-
  variable linter stays quiet; call sites are unaffected.
- `ContDiff` at a natural order is spelled `ContDiff ℝ ((K : ℕ) : WithTop ℕ∞)`, matching
  `LandauDamping/Limit/EpsilonLimit/HkmClass/ClassOn.lean`'s `hareg`.

## Deferred tasks

- `PROM-R10-phys-hkell` — **this whole module is a promotion candidate to `AnalysisBase`.** Nothing
  in it mentions Vlasov, a field, a plasma or Landau damping: it is a moment-weighted Sobolev class
  on a periodic box times a Euclidean velocity space, its norm, and the four structural facts about
  them. It is deliberately **not** promoted in this packet — the promotion is a separate commit once
  Layers B–E have shown which of these statements the physical side actually settles on, so that the
  promoted interface is the used one rather than the guessed one.
- `MATH-R10-physical-class-order` — `MemPhysHkEll`'s admissibility is asserted at the strengthened
  floors `physClassFloorK`/`physClassFloorL` rather than at `cleanLD.tex`'s displayed
  `k > d/2 + 1`, `ell > d/2`, and the class carries a continuity conjunct the source's `H^k_ℓ` does
  not. Both are recorded in the `alignment:` row above; closing the entry means either deriving the
  continuity from the weak-derivative class (a product-domain Sobolev embedding this repository does
  not have — GATE U4-a declined to add one) or lowering the floors to the source's.
