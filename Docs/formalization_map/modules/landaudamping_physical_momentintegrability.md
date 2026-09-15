---
module_path: LandauDamping/Physical/MomentIntegrability.lean
import_path: LandauDamping.Physical.MomentIntegrability
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - function-spaces
  - velocity-moments
  - integrability
  - uniqueness
  - physical-side
---

# Joint integrability of the velocity moments of a physical `H^K_L` function

## Main definitions

- `physMomentDomConst` — the constant `√((1+d)^L)` of the pointwise moment domination. It depends
  on `d` and `L` only, and is a named `def` with its own positivity lemma (`AGENTS.md`).

## Main theorems

- `continuous_velMonomial`, `norm_velMonomial_le_velocityBracket_pow` — `v ↦ v^β` is continuous, and
  `‖v^β‖ = ∏_j |v_j|^{β_j} ≤ ⟨v⟩^{|β|}`, against `AnalysisBase`'s
  `CylinderFourier.velocityBracket`.
- `one_add_sum_pow_le_one_add_sum_pow` — the crude power-mean step
  `(1 + ∑_j c_j)^L ≤ (1+d)^L (1 + ∑_j c_j^L)` for
  nonnegative `c`.
- `velocityBracket_pow_two_mul_le` — **the domination that avoids a multinomial expansion**:
  `⟨v⟩^{2L} ≤ (1+d)^L (1 + ∑_j v_j^{2L})`, i.e. `⟨v⟩^{2L}` is controlled by the squared norms of
  the `d + 1` monomials `v^0` and `v_j^L`, every one of which is a moment of order `≤ L`.
- `physMomentDomConst_pos`, `physMomentDomConst_nonneg`, `physMomentDomConst_sq` — the constant's
  positivity and its defining square.
- `sum_pi_single_nat_eq`, `velMonomial_pi_single` — the pure coordinate moment `L·e_j` has total degree
  `L`, and `v^{L e_j} = v_j^L`.
- `velocityBracket_pow_mul_norm_le` — the pointwise domination `⟨v⟩^L‖u‖ ≤ C (‖v^0 u‖ + ∑_j ‖v_j^L u‖)`,
  unconditional (no class membership is used).
- `memLp_physMoment` — every moment of order `≤ L` of a class member is in `L²`; the `j = 0` case of
  `MemPhysHkEll.memLp` with `iteratedFDeriv ℝ 0` peeled off.
- `memLp_velocityBracket_pow_mul_of_mem` — `⟨v⟩^L‖u‖ ∈ L²(Q_d × ℝ^d)` for `u ∈ H^K_L`.
- `memLp_velocityBracket_neg_pow` — `⟨v⟩^{−s} ∈ L²(Q_d × ℝ^d)` exactly under `d < 2s`; the position
  leg contributes nothing because the box measure is finite, so the content is Mathlib's
  `integrable_one_add_norm` at the exponent `2s > d = dim ℝ^d`.
- `integrable_physMoment_of_memPhysHkEll` — **blueprint item 19.12, the joint integrability**: for
  `u ∈ H^K_L` and `|β| ≤ L` with `d < 2(L − |β|)`, the moment `v^β u` is integrable on `Q_d × ℝ^d`.
- `ae_integrable_velMonomial_mul_of_memPhysHkEll` — its fibrewise form: for a.e. position `x` in the
  box, `v ↦ v^β u(x,v)` is Lebesgue integrable, so `Limit.velocityAnalysis` at that `x` is not the
  junk value.
- `toReal_eLpNorm_velocityBracket_pow_mul_le` — `‖⟨v⟩^L u‖_{L²} ≤ physMomentDomConst d L · (d+1) ·
  physHkEllNorm K L u`.
- `exists_bound_integral_physMoment` — the `L¹` bound, with the constant bound **before** the
  function (`AGENTS.md`: constants uniform-by-type).

## Mathematical role

`LandauDamping/Physical/Analysis.lean` defines the analysis map `physCoeff` as nested Bochner
integrals, so every statement there holds at the junk value `0` and asserts nothing about
convergence. This module supplies the convergence, once, in the two forms the rest of the R10
packet spends: joint `L¹` integrability of `v^β u` on `Q_d × ℝ^d`, and the fibrewise statement that
the inner velocity integral of `physCoeff` is a genuine integral for a.e. position.

The whole content is a single Cauchy–Schwarz,

    ∫ ‖v^β u‖ = ∫ ⟨v⟩^{−s} · (⟨v⟩^{L}‖u‖)  ≤  ‖⟨v⟩^{−s}‖_{L²} · ‖⟨v⟩^{L} u‖_{L²} ,  s := L − |β| ,

whose two factors are `memLp_velocityBracket_neg_pow` and `memLp_velocityBracket_pow_mul_of_mem`.
The hypothesis `d < 2(L − |β|)` is exactly the finiteness of the left factor, i.e. `2s > d`.

**Why no multinomial expansion.** The obvious route to `⟨v⟩^{2L} = (1 + ‖v‖²)^L` is the multinomial
theorem, which produces a moment for every multi-index of degree `≤ L`. `velocityBracket_pow_two_mul_le`
instead dominates `⟨v⟩^{2L}` by a **fixed multiple of `d + 1` terms** (`v^0` and the `d` pure
coordinate moments `v_j^L`), which is all the class has to supply, and is what keeps the constant
bookkeeping of `exists_bound_integral_physMoment` finite and explicit.

## Interval and regime

Every dimension `d`, every pair of orders `K, L : ℕ`, every multi-index `β` with `|β| ≤ L` and
`d < 2(L − |β|)`; on the box `Q_d = (0, 2π]^d` times the full velocity space `ℝ^d`, with reference
measure `physProdMeasure d`. Nothing in this module mentions the Vlasov equation, a field, a time
variable or Landau damping. The three pointwise lemmas
(`norm_velMonomial_le_velocityBracket_pow`, `velocityBracket_pow_two_mul_le`,
`velocityBracket_pow_mul_norm_le`) are unconditional in `d`, `L`, `u` and `v`.

## Downstream users

`LandauDamping/Physical/VelocityIntegral.lean` (blueprint item 19.15) is the first consumer: both of
its Fubini steps rest on `integrable_physMoment_of_memPhysHkEll` at `β = 0`. The blueprint spends the
same statement again at items 19.17, 19.19, 19.22, 19.24 and 19.26.

## Compatibility notes

- **The velocity bracket is reused, not re-declared.** `AnalysisBase` already carries
  `CylinderFourier.velocityBracket` (`SourceNormalized/Words.lean`) with `velocityBracket_eq_sqrt`,
  `velocityBracket_pos`, `velocityBracket_sq`, `one_le_velocityBracket`,
  `continuous_velocityBracket` and `abs_apply_le_velocityBracket`. The blueprint's own working name
  for this object was `physVelBracket`; declaring it would have been a second encoding of
  `√(1 + ‖v‖²)`, so the statements here are spelled over `velocityBracket` instead and the
  `physVelBracket_*` helpers are not declared.
- Hölder at the conjugate pair `(2,2) → 1` goes through Mathlib's `MeasureTheory.MemLp.mul'` with
  the existing instance `ENNReal.HolderConjugate.instTwoTwo`; no local `HolderTriple` instance is
  declared.
- `memLp_physMoment` peels `iteratedFDeriv ℝ 0` off `MemPhysHkEll.memLp` through
  `norm_iteratedFDeriv_zero`, which is a norm *equality*, so nothing is lost; the same rewrite
  appears inside `toReal_eLpNorm_velocityBracket_pow_mul_le` as `eLpNorm_congr_norm_ae`.

## Deferred tasks

- The blueprint's item 19.12 also sketched an **`x`-uniform sup bound**
  `‖∫ v, v^β u(x,v)‖ ≤ C_β · physHkEllNorm K L u` **for every** `x`, resting on the joint
  `W^{K,2} ↪ C⁰_b` embedding at `K > d`. What landed here is the `L¹`/a.e. pair
  (`exists_bound_integral_physMoment`, `ae_integrable_velMonomial_mul_of_memPhysHkEll`) instead,
  which needs no sup embedding and is what the analysis map consumes. If a later item genuinely
  needs the everywhere-in-`x` form, it is a separate statement resting on the `2d`-dimensional sup
  trace, not a strengthening of anything here. These are helpers with no source `label:`, so no
  `alignment:` row is affected.
- `PROM-R10-phys-hkell` covers this module too: like `MomentSobolev.lean`, nothing here is
  Landau-damping-specific, and it travels with that promotion rather than being promoted
  separately.
