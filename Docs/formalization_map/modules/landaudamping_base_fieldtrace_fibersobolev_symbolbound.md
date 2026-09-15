---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/SymbolBound.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.SymbolBound
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
tags:
  - field-trace
  - epsilon-regularizer
  - gaussian-multiplier
  - fiber-bound
  - lattice-norm
  - d1-quarantine
  - landau-damping
---

# The `S1` symbol bound and `Seps a k` in `L¹ ∩ L²`

P00A's `M008.a`. Twelve declarations, arriving with Phase 4 Stage 5 slice 4.

The regularized fibre `S_ε a k` is `L¹ ∩ L²`, with

    ‖S_ε a k‖_{L²}  ≤  e^{-ε²(1+|k|²)} · ‖a k‖_{L²}.

**That Gaussian lattice factor is the point of the milestone**: it is what will eventually beat
the polynomial growth of the field's `-i k` prefactor and make the field series summable.

## Main definitions

None. This module is all estimates; the objects come from `Base/FieldTrace/Defs.lean`.

## Main theorems

- `normSq_eq_sum` — the re-typing helper `‖η‖² = ∑ᵢ ηᵢ²` on `EuclideanSpace`.
- `sepsSymbol_factor` — **the `D3` factorization, and the mechanism of the whole milestone**:
  `ŝ_ε(k,η) = e^{-ε²(1+|k|²)}·e^{-ε²‖η‖²}`. The first factor is constant in `η` and becomes the
  `S1` bound; the second is a genuine Gaussian and is what upgrades `L²` to `L¹`.
- `norm_Seps_le` — the pointwise `S1` bound, dropping the `η`-Gaussian.
- `eLpNorm_fiber_eq` — **the join between `M006` and `M008`**: `M006` works in `ℝ≥0∞`
  lintegrals, `M008` in `eLpNorm`, and this is the only place the two spellings meet.
- `memLp_fiber` — the fibre is `L²`. **Where the `hmeas` half of the data bundle is spent.**
- `integrable_gaussian_normSq` — the multivariate Gaussian is integrable on `EuclideanSpace`.
- `memLp_gaussianC` — its `ℂ`-lift is `L²`.
- `aestronglyMeasurable_Seps` — fibre measurability, using the base's `continuous_mixedBracket`.
- `Seps_memLp` — **`M008.a` (ii)**.
- `Seps_integrable` — **`M008.a` (iii)**, Gaussian × `L²` ⊆ `L¹`. **`0 < ε` is needed here and
  nowhere else in the milestone**: at `ε = 0` the fibre is `a k`, which is `L²` but need not be
  `L¹`.
- `Seps_eLpNorm_le` — **`M008.a` (iv)**, and **unconditional**: no `ε`-sign, no measurability, no
  `L²`-membership, because it is the pointwise bound integrated and `eLpNorm` is total.
- `Seps_eLpNorm_toReal_le` — the real form the lattice summation consumes; needs the bundle,
  since `toReal` is only monotone below `⊤`.

## The velocity-frequency re-typing

The source states `M008` on the sup-normed `PDEGeometry.X n` with `etaFreqSq`/`latticeFreqSq`.
Stage 4 committed this repo to `EuclideanSpace` for the velocity frequency, so `etaFreqSq η`
becomes `‖η‖²` and **`latticeFreqSq k` becomes `latticeNorm k ^ 2`, not `‖k‖ ^ 2`** — the
staging plan's standing norm trap, since a bare `‖k‖` on `Fin d → ℤ` is Mathlib's `Pi` sup norm.
`mixedBracket_sq` is a **base citation**, not a port.

## A design finding: the `M007.g` bridge is load-bearing after all

It is tempting to conclude that because the fibre is on `E` here where the source has it on
`X n`, the chain can use `S3RegE` plus `norm_le_CqCore_sobolev` directly and leave `M007.g` off
the critical path. **That is wrong, and this module's docstring records why.** `M008.b`'s
coordinate-product factorization of the Gaussian kernel rests on `volume_pi` and
`Integrable.fintype_prod`, which need the *literal* `Pi` structure of `X d = Fin d → ℝ`;
`EuclideanSpace`'s volume is defined *through* the re-norming. So the adopted route is the
reverse: do the derivative work on `X d` and transfer with `M007.g`, whose `S3RegE_of_S3RegX` at
`g := fibre ∘ xToEuclidean` yields exactly `S3RegE q fibre`.

An earlier draft of this docstring asserted the opposite. It was corrected before commit, on
reading `M008.b` — recorded because a wrong structural prediction in a shipped module is worse
than none.

`integrable_gaussian_normSq` is the one place this module pays the `E`-side price, and it pays it
by transferring *to* `Fin n → ℝ`: the same move, in the same direction.

## The data-hypothesis bundle (source `OQ-M008-1`), carried forward verbatim

`MixedCoeffL2 a` carries **no measurability** — it is finiteness of a functional that is total by
design. The convolution and integrability work needs the fibre to be a genuine `L²` *function*,
so every `M008` theorem touching one fibre takes `hmeas` then `ha`, in that order. This is a
**recorded regularity hypothesis, not a weakening**: the coefficient field downstream actually
supplies is `coeffFieldOf F`, an `Lp` representative, which is measurable outright. Downstream
nodes must reuse this exact spelling.

## Downstream users

`GaussianKernelBounds` and `YoungConvolution` (slice 4); the fibre bounds of slices 5–6 consume
all four deliverables.

## Compatibility notes

- Imports `Mathlib` and the slice-2 `Plancherel` module.
- **`mixedBracket_sq` is dropped in favour of `CylinderFourier.mixedBracket_sq`.** The source
  proves it from `mixedFreqSq`; the base states it directly.
- **`eLpNorm_fiber_eq`'s proof is one step shorter than the source's**, because
  `mixedCoeffSquareIntegrand` is spelled with `‖·‖ₑ ^ 2` here (slice 2's choice) rather than
  `ENNReal.ofReal (‖·‖ ^ 2)`, so no conversion is needed.
- **`integrable_gaussian_normSq` needed a `MeasurableEmbedding` obtained as
  `(MeasurableEquiv.toLp 2 _).symm.measurableEmbedding`** — there is no `MeasurableEquiv.ofLp`.
- **No `alignment:` rows.** `M008.a` is a milestone step; the P00A labels it serves are
  `eq:P00A-fiber-Wq2` and `cor:P00A-density-trace-bound`, both slice 6.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 1364–1561 at
  TestProject tag `phase4-reference` (`d806e17`), modulo the re-typing.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Not a promotion candidate**: every statement mentions `Seps`, hence the VP-specific
  regularizer.
