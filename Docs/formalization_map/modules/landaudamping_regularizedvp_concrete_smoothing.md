---
module_path: LandauDamping/RegularizedVP/Concrete/Smoothing.lean
import_path: LandauDamping.RegularizedVP.Concrete.Smoothing
namespace: RegularizedVP
dependency_layer: HarmonicAnalysis
status: partial
source: p00-reg-vp-gwp
alignment:
  - label: eq:P00-regularizers
    declaration: SepsXast
    status: partial
    divergence: >
      The operator is built only at budget `M = 0`, where the carrier's polynomial velocity
      weight `P_M ≡ 1` and `X_*` is the unweighted `L²(𝕋^d × ℝ^d)`; the source's
      `def:P00-Xast` takes `M ≫ d`. The symbol itself is exact — `srcRealizes_SepsXast`
      certifies that the operator's source-normalized mixed coefficients are
      `σ_ε(k, η) = e^{-ε²⟨k,η⟩²}` times those of its argument, in the source's own frequency
      variable.
  - label: lem:P00-Smap
    declaration: norm_DtSepsXast_le
    status: partial
    divergence: >
      Budget `M = 0` as in the row above; and the source states two separate bounds at budget
      `X_*` while the Lean states their sum at `X_*^{+m}` with `m = 0`, equivalent up to a
      factor 2 (the divergence the `aux1_smoothing_bound` page already records). The constant
      is `smoothingConst d ε T = 1 + (1+T)·κ₀μ₁/ε`, which is explicitly not uniform in `ε`,
      matching `rem:P08-eps-dep`.
  - label: lem:P00-Smap
    declaration: norm_SepsXast_le_const
    status: partial
    divergence: >
      The first half of the lemma only (the `S_ε` bound, without the `𝒟ₜ S_ε` half), at
      budget `M = 0`. Sharper than the source in the constant: the witness is `C = 1`, since
      `σ_ε ≤ 1` pointwise, where the source carries an unspecified `C`.
tags:
  - regularized-vp
  - smoothing-operator
  - fourier-multiplier
  - shifted-gradient
  - a3
  - p16b
  - landau-damping
---

# `A3` — the regularizer `S_ε` and its shifted gradient on the carrier, at budget `M = 0`

Layer G of `P16b` (blueprint items 28–30). `S_ε` of `eq:P00-regularizers` as a genuine
`ContinuousLinearMap` on the carrier `X_*`, its contraction bound, and the joint bound of
`lem:P00-Smap`,

```
‖S_ε h‖_{X_*} + ‖𝒟ₜ S_ε h‖_{X_*}  ≤  C_S ‖h‖_{X_*}   for t ∈ [0,T],
```

with `𝒟ₜ = ∇_v − t∇_z` the free-transport shifted gradient.

## Main definitions

- `xastZeroFwd`, `xastZeroBwd` — the two directions of the `M = 0` carrier transport,
  built from `MemLp.toLp` of the argument's own representative across `muXast_zero`.
- `xastZeroIso` — the transport bundled as `Xast d 0 ≃ₗᵢ[ℂ] CylinderL2 d d`.
- `multXast` — a uniformly bounded mixed Fourier multiplier as an operator
  `Xast d 0 →L[ℂ] Xast d (0 + 0)`, i.e. `CylinderFourier.multiplierCLM` conjugated by
  `xastZeroIso`. Used four times below and factored out for that reason.
- `sepsDilSymbol` — the **dilated** regularizer symbol `p ↦ σ_ε(k, 2π η)`, which is what
  `multiplierCLM` must be fed so that the resulting operator realizes `σ_ε` in the source's
  frequency variable.
- `SepsPhysCLM` — `S_ε` on the coefficient side, as a contraction of
  `CylinderL2 d d = H_phys d`.
- `SepsXast` — **item 28**, `S_ε` on the carrier at budget `M = 0`.
- `gradSepsConst` — the gradient-half constant `H1Const ε 0 = κ₀ μ₁ / ε`.
- `smoothingConst` — the joint constant `1 + (1 + T)·gradSepsConst d ε`.
- `gradVSrcSymbol`, `gradZSrcSymbol` — the source-normalized gradient symbols
  `i η_j σ_ε(k,η)` and `i k_j σ_ε(k,η)`.
- `gradVDilSymbol`, `gradZDilSymbol` — their dilated forms.
- `gradVSepsXast`, `gradZSepsXast` — `∇_v S_ε` and `∇_z S_ε` on the carrier, as
  `Xast d 0 →L[ℂ] (Fin d → Xast d (0 + 0))`.
- `DtSepsXast` — the shifted gradient `∇_v S_ε − t ∇_z S_ε`.

## Main theorems

- `ae_muXast_zero_iff`, `memLp_muXast_zero_iff` — the `M = 0` measure collapse, in the two
  forms the transport consumes.
- `memLp_coeFn_xast_zero`, `memLp_coeFn_cylinder_muXast_zero` — the two `MemLp` transports.
- `coeFn_xastZeroFwd`, `coeFn_xastZeroBwd` — **the transport does not move the a.e.-class.**
- `norm_xastZeroFwd` — it is an isometry; the measure is moved by `congrArg`, since
  `rw [muXast_zero]` is not motive-correct when the element's own type mentions the measure.
- `xastZeroFwd_add`, `xastZeroFwd_smul` — linearity, pointwise.
- `xastZeroBwd_xastZeroFwd`, `xastZeroFwd_xastZeroBwd` — the two inverse laws.
- `xastZeroIso_apply`, `xastZeroIso_symm_apply` — the bundled map is the unbundled one
  (`simp`).
- `coeFn_xastZeroIso`, `coeFn_xastZeroIso_symm` — the transport's `coeFn` characterization,
  the interface every downstream proof uses instead of unfolding it.
- `multXast_apply`, `xastZeroIso_multXast` — the conjugated multiplier, in both directions.
- `norm_multXast_le` — the operator bound survives the transport unchanged.
- `srcRealizes_multXast` — **the transported multiplier realizes the *source's* symbol**,
  stated at the undilated symbol via `srcRealizes_iff_realizes_dilate`.
- `norm_sepsDilSymbol_le_one`, `aestronglyMeasurable_sepsDilSymbol` — the two hypotheses
  `multiplierCLM` needs for `σ_ε`, forwarded from `Gevrey/Nonlinear/SepsWitness.lean`.
- `xastZeroIso_SepsXast` — `S_ε` read on the coefficient side is `SepsPhysCLM`.
- `srcRealizes_SepsXast` — **`SepsXast` really is `eq:P00-regularizers`' `S_ε`.**
- `norm_SepsXast_le` — **item 29**, `‖S_ε h‖ ≤ ‖h‖`, constant `1`.
- `norm_SepsXast_le_const` — the same in the existential shape the bundle field consumes.
- `abs_mixedBracket_mul_sepsSymbol_le` — `|⟨k,η⟩ σ_ε(k,η)| ≤ κ₀ μ₁ / ε`, i.e. `lem:P08-H1`
  at `β = 0`.
- `gradSepsConst_nonneg`, `smoothingConst_nonneg` — the two positivity lemmas.
- `norm_I_mul_ofReal_mul_seps_le` — the scalar bound behind **both** gradient symbols: a
  symbol `i·c·σ_ε(k,η)` with `|c| ≤ ⟨k,η⟩` has modulus at most `κ₀ μ₁ / ε`.
- `norm_gradVDilSymbol_le`, `norm_gradZDilSymbol_le` — its two instances, at `c = η_j`
  (`|η_j| ≤ ‖η‖ ≤ ⟨k,η⟩`) and at `c = k_j` (`|k_j| ≤ |k| ≤ ⟨k,η⟩`).
- `continuous_gradVDilSymbol_slice`, `continuous_gradZDilSymbol_slice` — each
  velocity-frequency slice of the two gradient symbols is continuous.
- `aestronglyMeasurable_gradVDilSymbol`, `aestronglyMeasurable_gradZDilSymbol` — their
  `coeffMeasure`-measurability, assembled fibrewise from the slices.
- `gradVSepsXast_apply`, `gradZSepsXast_apply`, `DtSepsXast_apply` — the componentwise
  unfoldings.
- `srcRealizes_gradVSepsXast`, `srcRealizes_gradZSepsXast` — **the two gradient operators
  really are `∇_v S_ε` and `∇_z S_ε`**, i.e. the multipliers at `i η_j σ_ε` and `i k_j σ_ε`.
- `norm_gradVSepsXast_apply_le`, `norm_gradZSepsXast_apply_le` — the per-component bounds.
- `norm_DtSepsXast_le` — **A3, item 30**, the joint bound with the constant bound outside
  `h` and `t`.
- `sepsPhys_selfAdjoint` — `S_ε` is self-adjoint on `H_phys d`, because `σ_ε` is real.

## Mathematical role

`A3` is `P16b`'s one genuinely open estimate: `FieldTrace.norm_Seps_le` is a *pointwise scalar*
bound on the coefficient family and `Seps_eLpNorm_le` its per-mode fibre version, so nothing
landed before this module states `A3`'s shape on any carrier, and the `𝒟ₜ` half existed nowhere
as a norm bound at all. The content here is the bounded-multiplier route: `σ_ε` and both of
`i η_j σ_ε`, `i k_j σ_ε` are bounded symbols, so `CylinderFourier.multiplierCLM` produces total
operators, and the joint bound is the triangle inequality plus `|t| ≤ T`.

`sepsPhys_selfAdjoint` is included because the bundle needs it and it is a property of this
operator: `Fcyl` preserves the inner product, `realizes_multiplierCLM` turns the operator into
pointwise multiplication by `σ_ε` on the coefficient side, and `σ_ε` is real. `Fcyl` is never
unfolded, as its own module docstring requires.

## The regime: why the statement is at `M = 0`

`Xast d M = Lp ℂ 2 (muXast d M)` with `muXast d M = (muPhys d).withDensity (weightPMmix d M)`
and `weightPM d M v = ∑_{|α| ≤ M} (v^α)²` a **velocity-polynomial** weight, so bounding
`‖S_ε x‖_{X_* d M}` needs `‖v^α S_ε x‖ ≲ ∑_{β ≤ α} ‖v^β x‖`. The two routes to that are both
blocked in this packet — see **Deferred tasks**. At `M = 0` the weight is the constant `1`
(`Aindex_zero`, `weightPM_zero`) and `muXast d 0 = muPhys d` (`muXast_zero`), so the carrier
**is** the unweighted `CylinderFourier.CylinderL2 d d` and `S_ε` is a bounded Fourier
multiplier on it unconditionally. `M = 0` is this packet's established witness regime, the same
one `Concrete/SingleMode.lean` and `Concrete/Assemble.lean` use for non-degeneracy.

## The normalization: source-normalized symbols, dilated frequency

`eq:P00-regularizers`'s frequency variable is the source's, whose velocity transform is
`e^{-i v·η}`, while `AnalysisBase`'s `velocityFtₗᵢ` is Mathlib's `e^{-2πi⟪v,η⟫}`; the two differ
by the dilation `η ↦ η/(2π)` (audit finding A1). So the symbol handed to `multiplierCLM` is
always the **dilated** one, `p ↦ A (p.1, (2π) • p.2)`, while the statement that pins the
operator to the source — `srcRealizes_SepsXast`, `srcRealizes_gradVSepsXast`,
`srcRealizes_gradZSepsXast` — is at the **undilated** `A`, obtained through
`CylinderFourier.srcRealizes_iff_realizes_dilate`. Concretely the three undilated symbols are
`σ_ε(k,η)`, `i η_j σ_ε(k,η)` and `i k_j σ_ε(k,η)`.

## The constants

- `S_ε` is a contraction: constant `1`, from `FieldTrace.sepsSymbol_le_one`. This is **sharper
  than the blueprint's opaque `C`**.
- Each gradient symbol is bounded by `gradSepsConst d ε = H1Const ε 0 = κ₀ · μ₁ / ε`, the
  `β = 0` case of `Nonlinear.abs_mixedBracket_mul_euclidCoordDerivFamily_sepsSymbol_le`.
- The joint constant is `smoothingConst d ε T = 1 + (1 + T) · gradSepsConst d ε`.

`gradSepsConst` blows up as `ε ↓ 0` and **that is correct**: at fixed `ε` the symbol
`⟨k,η⟩σ_ε(k,η)` is bounded only because of the Gaussian, and the rescaling `u = ε⟨k,η⟩` costs
exactly one `ε^{-1}`. This is `rem:P08-eps-dep`, and the bundle's `CS` is explicitly not
uniform in `ε`. No `ε`-uniform bound of this shape exists.

## Degenerate dimensions

Checked by instantiating every headline statement at both values.

- `d = 0`: the cylinder is a one-point torus times a one-point Euclidean space, `Fin 0 → ℤ` is a
  singleton and every `η` is `0`, so `sepsDilSymbol 0 ε p = e^{-ε²}` and `SepsXast 0 ε` is
  multiplication by that scalar on a one-dimensional carrier — `norm_SepsXast_le` reads
  `e^{-ε²}|z| ≤ |z|`, true and not vacuous. The gradient targets `Fin 0 → Xast 0 0` are the
  trivial group, so `‖DtSepsXast 0 ε hε t h‖ = 0` and the joint bound reduces to the `S_ε` half;
  `pi_norm_le_iff_of_nonneg` covers the empty index because the bound is supplied nonnegative.
- `d = 1`: nothing degenerates. The lattice is `ℤ`, `η` ranges over `ℝ`,
  `⟨k,η⟩ = √(1 + k² + η²)`, and each gradient is the single multiplier at `i η σ_ε`
  resp. `i k σ_ε`.

## Downstream users

None yet. `SepsXast`, `DtSepsXast` and `norm_DtSepsXast_le` are the inputs the quadratic term's
`A3` field takes (`RegularizedVP/Field.lean`'s `smoothing_bound`, whose `Fin d`-indexed target
carries the `Pi` sup norm after `P16a` G2); `sepsPhys_selfAdjoint` is the input the energy
identity takes.

## Compatibility notes

- **Signature deviation from the blueprint.** Items 28–30 are written at general `M`, with
  target `Xast d M →L[ℂ] Xast d (M + 0)`; what is landed is the `M = 0` instance, with target
  `Xast d 0 →L[ℂ] Xast d (0 + 0)`. This is the narrowing recorded in the `alignment:` rows and
  in register entry `MATH-P16-smoothing-xast`.
- **`hε : 0 < ε` is an argument of the gradient operators' *definitions*.** The blueprint writes
  `gradVSepsXast (d : ℕ) (ε : ℝ)`; the landed signature is `gradVSepsXast (d : ℕ) (ε : ℝ)
  (hε : 0 < ε)`, and likewise for `gradZSepsXast` and `DtSepsXast`. The symbol `i η_j σ_ε` is
  unbounded at `ε = 0`, so `multiplierCLM`'s uniform bound is unavailable there and the
  operator does not exist as a bounded map, so `hε` has to be available where the operator is
  formed. `SepsXast` carries no such hypothesis, its bound being unconditional.
- **The blueprint's sub-item `sepsSymbol_factor` is not used.** The `z`/`v` split of the symbol
  is what route (G-ii) needs; the bounded-multiplier route taken here needs only the pointwise
  bound on the whole symbol, so the split is not invoked.
- **A file-local `attribute [-instance] SetLike.GradeZero.inst*` block.** At literal budget
  `M = 0` the carrier type is syntactically `↥(Xast d 0)`, which those instances match, and
  every `SMul ℂ` / `Module ℂ` / `Norm` synthesis on it then opens the ~100-candidate
  `SetLike ?σ (ZV d →ₘ[μ] ℂ)` search and blows the default `synthInstance.maxHeartbeats` — on
  *every* declaration in the file. Mathlib itself marks these instances "expensive to unify".
  The erasure is local to this file (verified by re-running the failing synthesis in an
  importing file, where it still times out), and no statement here involves a graded algebra.
- `abs_apply_le_norm` (`AnalysisBase`'s coordinate-versus-norm bound on a `EuclideanSpace`) is
  reached transitively through `LandauDamping.Gevrey.Nonlinear.VelocityNorm`; it is not
  redeclared here.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **The general-`M` smoothing bound is deferred**, as register entry
  `MATH-P16-smoothing-xast`. Its obstruction is two absent bridges, both re-verified during
  this slice:
  - the **coefficient-side** route needs `Fcyl (v_j x) = i ∂_{η_j}(Fcyl x)` at the `Lp` level.
    That is what `MATH-P15-Jeps-error-velocity` records as absent and whose kernel route that
    entry says was *refuted*; the closest landed statement, `AnalysisBase`'s
    `noCommutatorBridge` in `HarmonicAnalysis/Cylinder/SourceNormalized/EtaDeriv.lean`, is
    gated on a `SchwartzPositionCoeff` hypothesis a general carrier element does not have;
  - the **physical-side** route needs the identification of the multiplier's velocity leg with
    a Gaussian convolution, i.e. a convolution theorem for `Fcyl`'s velocity leg at the `Lp`
    level. Absent from both repositories and from Mathlib, which has
    `fourier_mul_convolution_eq` only for `L¹ ∩ C⁰` raw functions and for `SchwartzMap`s,
    never for `Lp` classes.
- `norm_I_mul_ofReal_mul_seps_le` is stated for a bare real coefficient `c` rather than for the
  two coordinate functions, so it will serve any further gradient-shaped symbol without
  change; it is deliberately *not* promoted to `AnalysisBase`, since `sepsSymbol` is
  Landau-damping-specific.
