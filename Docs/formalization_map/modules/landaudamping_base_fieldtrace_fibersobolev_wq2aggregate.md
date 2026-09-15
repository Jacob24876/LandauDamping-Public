---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/Wq2Aggregate.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.Wq2Aggregate
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
tags:
  - field-trace
  - sobolev
  - gaussian-decay
  - linearity
  - minkowski
  - epsilon-regularizer
  - d1-quarantine
  - landau-damping
---

# The `W^{q,2}` aggregate bound and the regularizer's linearity

P00A's `M008.g` and `M013`. Eight declarations, arriving with Phase 4 Stage 5 slice 6b.

Two independent consequences of `M008.e`:

    ‖J_ε a k‖_{W^{q,2}}  ≤  C_{ε,q} · e^{-ε²|k|²} · ‖h‖_{L²}          (`M008.g`)

with `C_{ε,q}` **uniform in `k`**, and the data-side linearity facts the Lipschitz estimates of
`L9` run on (`M013`).

## Main definitions

- `CepsHonest` — the aggregate constant. Uniform in `k`, and it **blows up as `ε ↓ 0`**.

## Main theorems

- `integral_norm_sq_eq_eLpNorm_toReal_sq` — the `MemLp`-to-Bochner bridge `∫‖f‖² = (‖f‖_{L²})²`,
  through the `L²` inner product. The join between the `eLpNorm` world of `M008.e` and the Bochner
  world of `etaSobolevNormSq`.
- `CepsHonest_pos` — positivity, from `youngConst_pos`. **Unused by any live chain** since the
  P11 slice-3 repair.

(`eLpNorm_iteratedCoordDerivX_JepsX_toReal_le` and `etaSobolevNorm_Jeps_le` — the real form of the
`S2` bound and the `M008.g` deliverable — were **retired by the P11 slice-3 repair**. Both consumed
`FiberBounds.eLpNorm_iteratedCoordDerivX_JepsX_le`, whose derivative-on-kernel identity needs
`Integrable (a k)`; the repaired fibre has only `a k ∈ L²`. Neither is false; both are unreachable
without a Gaussian-domination convolution calculus and both are consumerless, their only downstream
node `regularized_fiber_Wq2_bound` being retired with them.)
- `Seps_sub` — the Gaussian symbol is subtractive in the data. Pure algebra, no hypotheses.
- `Jeps_sub` — **`M013`.** The composite regularizer is subtractive. See below: the integral split
  is the whole content. **Re-proved in P11 slice 3, statement unchanged** — the integrability it
  needs now comes from `HeatConv.integrable_thetaepsHeat_mul_fiber` (`L²·L² ⊆ L¹`) rather than
  from `M008.d`'s `integrable_smul_kernel`, which needed the retired `L¹` inner factor.
- `MixedCoeffL2_sub` — the `L²` class is closed under differences, by the countable-sum Minkowski
  bound `‖a₁−a₂‖² ≤ 2‖a₁‖² + 2‖a₂‖²` applied fibrewise and summed in `ℝ≥0∞`.

## What "honest" means, and why the weaker-looking form is the right one

The packet displays the **two-factor** bound `(1+|k|)^{-q} e^{-cε²|k|²}`. `M008.g` proves the
**single-Gaussian** form instead, and that is deliberate rather than a shortfall: a single Gaussian
in `k` already dominates every polynomial, so for summability the `(1+|k|)^{-q}` factor is
decorative. Deriving it is the `M008.h` corollary.

What the honest form buys is that the constant is **explicitly uniform in `k`**, which is exactly
what the lattice sum of `M010` needs — a `k`-dependent constant would have to be re-examined at
the summation step.

The trade is visible in `CepsHonest`: uniform in `k` but divergent as `ε ↓ 0`. That is intrinsic
(the kernel's derivatives grow as the regularization is removed) and is why the whole `FieldTrace`
layer is stated at fixed `ε`.

## Two places the constant-free Plancherel shows through

The source's `M008.g` carries a factor `(√c_d)⁻¹`, inherited from its `fiber_L2_le`'s `c_d^{-1/2}`.
**Here that factor is `1`**, because slice 2 established that the framework's Plancherel constant
is `1` and defined `mixedL2Norm` accordingly:

- `CepsHonest _d n ε q` is just `youngConst ε q`. The first parameter is **retained but unused**,
  so the downstream signature `CepsHonest d n ε q` stays stable; it is named `_d`.
- the fibre bound reads `‖a k‖_{L²} ≤ ‖h‖_{L²}` with no prefactor.

Third place the constant-free choice pays off, after `mixedL2Norm_coeffFieldOf` and `fiber_L2_le`.
Recorded because a reader comparing against the source will find a factor missing and should know
it is `1` rather than dropped.

## `M013`'s integral split is not free, and this is the second time

`Jeps_sub` needs `∫(f − g) = ∫f − ∫g`, which requires **both** integrands integrable: a Bochner
integral of a non-integrable function is `0` by convention, so without integrability the two sides
genuinely differ. `integrable_smul_kernel` (`M008.d`) supplies it, and that is why the lemma
carries the full data bundle for *both* arguments rather than being pure algebra like `Seps_sub`.

**This is the second time in Phase 4 that a linearity lemma turned on exactly this point.** The
first was `Volterra/Uniqueness.lean`'s `volterraOp_sub`, where it was the *only* non-free
ingredient of debt `D-1`. Worth stating as a pattern: for a junk-valued integral, linearity is an
analytic fact, not a formal one.

## Downstream users

`M008.h` (the two-factor corollary and `eq:P00A-fiber-Wq2`) and `M009` (`densityTrace_bound`), both
remaining. `M013` feeds `L9`'s Lipschitz-in-data estimates in `PullbackField`.

## Compatibility notes

- Imports `Mathlib` and the slice-6a `FiberBounds` module.
- **Uses the `JepsX`/`SepsX` pullback vocabulary** from slice 6a throughout.
- **`latticeFreqSq k` becomes `latticeNorm k ^ 2`**, per the standing norm trap.
- **`Jeps_sub` is stated on `EuclideanSpace`**, where `Jeps` lives, and routed through the
  slice-5 pullback identity at `euclideanToX η`. The source could state it directly because its
  `Jeps` and `convKernel` share a space.
- **`hm₂` is unused in `MixedCoeffL2_sub`** and is named `_hm₂` accordingly — only `a₁`'s
  measurability is needed, for the `lintegral_add_left'` split. **The sixth unused source
  hypothesis in Phase 4**; retained verbatim because it documents the symmetric regime the
  consumers work in.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 2864–3011 and
  3257–3330 at TestProject tag `phase4-reference` (`d806e17`), modulo the above.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`M008.h` and `M009` remain**, and with them the two labelled deliverables
  `eq:P00A-fiber-Wq2` (the two-factor corollary, the quantitative clause of
  `lem:P00A-continuous-fibers`) and `cor:P00A-density-trace-bound` /
  `eq:P00A-density-trace-bound` (`densityTrace_bound`). Roughly 340 source lines, scoped as
  slice 6c.
- **Not a promotion candidate**: every statement mentions `Jeps` or `Seps`.
