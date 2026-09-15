---
module_path: LandauDamping/Limit/EpsilonLimit/UniquenessDirect.lean
import_path: LandauDamping.Limit.EpsilonLimit.UniquenessDirect
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - uniqueness
  - epsilon-limit
  - gevrey
  - shear
  - difference-estimate
---

# The `α = 0` difference right-hand side, bounded linearly in the difference's own Gevrey size

## Main theorems

- `quadPairGevreyConst`, `quadPairGevreyConst_nonneg` — the amplitude of the **bilinear** quadratic shear bound and its positivity. `Ca` is the field slot's Gevrey constant, `Cb` the streamed slot's; the diagonal `quadGevreyConst` is the case `Cb = Ca`.
- `norm_shearTerm_dtMul_pair_gevrey_le` — the bilinear quadratic term, termwise: each summand splits into a `(k,η)`-factor decaying at rate `λ/4` and an `ℓ`-factor which is the summand of `shearGevreyMass`. Field slot bounded by `norm_bareFieldCoeff_le_of_gevrey`, streaming symbol by `norm_dtSymbol_le_shift` through `Nonlinear.dtSymbol_shift`, streamed slot by its own Gevrey bound at the shifted point.
- `norm_shearDot_dtMul_pair_gevrey_le` — **`‖(𝓕[b]·𝒟ₜc)(k,η)‖ ≤ quadPairGevreyConst·e^{−(λ/4)⟨k,η⟩^s}` on `t ∈ [0,T]`**, with the two slots carrying *different* data. Linear in each of the two constants separately — the property the difference estimate consumes twice.
- `unregDiffRhs_zero_eq` — `Limit.unregDiffRhs`'s three terms at `α = 0`, with both streaming brackets collapsed by `dtMoment_zero`. No hypothesis: both sides are the same `tsum`s.
- `unregDiffZeroGevreyConst`, `unregDiffZeroGevreyConst_nonneg` — the amplitude of the difference bound and its positivity. Every summand is **linear in `N`**, the Gevrey size of the difference.
- `norm_unregDiffRhs_zero_gevrey_le` — **the packet's deliverable**: `‖unregDiffRhs W t b b' f⁰ 0 (k,η)‖ ≤ C(N)·e^{−(min(λ,λ₀)/4)⟨k,η⟩^s}` with `C(N)` linear in `N`, for every `t ∈ [0,T]`, every lattice mode and every velocity frequency. Its only analytic inputs are three *pointwise* Gevrey bounds — on `b₀`, on `b'₀`, and on `b₀ − b'₀`.
- `limitDiffRhsConst` — the amplitude of the `ε`-limit instance.
- `EpsilonLimitEquationSetup.norm_unregDiffRhs_zero_limit_le` — the same bound at the landed `ε`-limit, with the setup's own side discharged from `EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon`; the only hypotheses are a Gevrey envelope for the competing representative `c` and the difference size `N`.

## Mathematical role

`_formalization/r9_direct_field_bound.blueprint.md` rests on one correct observation, verified here
and confirmed to hold: `Limit.bareTrace b t k = b k (t·k)` is a **pointwise evaluation**, not an
integral and not a moment sum. So the field coefficient `𝓕[b](t,ℓ)_j = −i ℓ_j Ŵ(ℓ)·b(ℓ, t·ℓ)` is
controlled by whatever pointwise bound `b` satisfies at the single characteristic point `(ℓ, t·ℓ)`
— with **no** `IsVelocityMomentFamily`, **no** velocity-frequency Sobolev embedding and **no**
moment hierarchy.

That is what makes the estimate here differ in kind from every prior bound on the same expression.
`_formalization/r9_order0_uniqueness.blueprint.md`'s outcome records that all of them route through
`xlowNorm` of the *whole* retained moment family (`bareField_modeSums` →
`bareFieldCoeff_l1_le_xlowNorm` → `bracket_rpow_mul_norm_bareTrace_le` → `fiber_sup_le_moment_sum`,
which spends `IsVelocityMomentFamily`), so the `α = 0` differential inequality they produce is not
closed in the order-0 norm. The bound proved here **is** closed in the difference's own norm: it is
linear in `N` and mentions no other moment. The four facts that outcome section lists as
unavailable at the `ε`-limit — `IsVelocityMomentFamily`, `S3RegX`, an `xlowNorm`/`xmidNorm` size
bound, and conjugate symmetry of the limiting zeroth moment — appear nowhere in this module.

## Downstream users

None yet. The intended consumer is a coefficient-level uniqueness theorem for the `ε`-limit, which
would compose this estimate with `EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep` and
`EpsilonLimit/UniquenessTransfer.lean`. That consumer does not exist and cannot be built from this
estimate alone — see below.

## Compatibility notes

- The rate of the conclusion is `rhsGevreyRate λ λ₀ = min(λ,λ₀)/4`, reusing the rate `RhsClass.lean`
  already defines for the single-solution right-hand side, so the two bounds compose without a
  further relaxation step.
- The kernel hypothesis is the tree's standard one, `‖Ŵ(m)‖ ≤ C_W·|m|^{−(1+γ)}` off the origin with
  `γ ≥ 1`; at the `ε`-limit it is read off `RegClass` at the scale `ε = 1`, where it is
  scale-independent licence data.
- The interval is the **closed** horizon `[0,T]`. The limiting *equation* holds only on the open
  `(0,T)`; this module states an estimate, not the equation, so it does not inherit that
  restriction.

## Deferred tasks

- **The Grönwall still does not close, and this module makes the reason sharp.** The conclusion's
  rate is strictly below the rate at which its input `N` is measured. The loss is forced by the
  third term `𝓕[b'₀]·𝒟ₜ(b₀−b'₀)`, in which the streaming symbol `i(η − t·k)` — one velocity
  derivative — falls on the *difference*: at the shifted point that symbol has size
  `⟨k−ℓ, η−t·ℓ⟩`, and the only thing left to absorb a first power of that bracket is a slice of the
  difference's own Gevrey exponent, the rest of which has already been spent matching the outer
  weight. **At equal rates the estimate is false**, not merely unproved: keeping one summand at a
  fixed `ℓ₀ ≠ 0` and travelling along `η = 0`, `|k| → ∞`, the two brackets `⟨k,0⟩` and
  `⟨k−ℓ₀, −t·ℓ₀⟩` differ by `O(1)`, so for `s < 1` their `s`-th powers differ by `o(1)` and the
  weight ratio tends to `1`, while the streaming factor `‖η − t·k‖ = t|k|` diverges. Absorbing `x`
  against `e^{−δx^s}` costs `δ^{−1/s}`, so an `n`-step Grönwall with the loss
  split evenly carries `M·(2n/λ)^{n/s}·(Ct)^n/n! ≍ M·[C′·t·n^{1/s−1}]^n`, which diverges for every
  `t > 0` once `s < 1` and converges exactly at `s = 1`. `LDParameters.hs`/`hsstar` force
  `P.s < 1` strictly. Recorded as `MATH-R9-gevrey-transport-loss`.
- **`norm_shearDot_dtMul_gevrey_le` is not re-pointed as the diagonal instance of the pair form**,
  so two proofs of one estimate now coexist in the tree. Recorded as `DEBT-R9-quad-pair-twin`.
