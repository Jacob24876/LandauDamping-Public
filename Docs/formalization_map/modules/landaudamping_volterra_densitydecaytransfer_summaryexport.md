---
module_path: LandauDamping/Volterra/DensityDecayTransfer/SummaryExport.lean
import_path: LandauDamping.Volterra.DensityDecayTransfer.SummaryExport
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: volterra-density-decay-a
alignment:
  - label: lem:L2-to-L1
    declaration: exp_mul_volterraSolution_setIntegral_le
    status: partial
    divergence: only the α = 0 case is formalized; the paper's general α with
      σ+α > 1/2 and its modal factor ⟨k⟩^{1/2−(σ+α)} have no Lean counterpart, and
      the α = 0 specialization is what fixes the requirement σ > 1/2.
  - label: eq:L2-L1-mode-alpha0
    declaration: exp_mul_volterraSolution_setIntegral_le
    status: proved
    divergence: the paper's implicit finiteness of the right-hand side is made an
      explicit MemLp hypothesis on the weighted profile; the inequality, the c_σ
      constant and the |k|^{-1/2} modal gain are verbatim.
  - label: eq:L2-L1-mode
    status: not-formalized
    divergence: the general-α form of lem:L2-to-L1; only α = 0 is proved, since that
      is the case the density application uses.
  - label: thm:summary
    declaration: Xnorm_volterraSolution_le
    status: partial
    divergence: >
      Paper A's summary theorem, added at Stage 8 slice 2 by the enclosing-label
      test. Three of its displays (`eq:summary-L2`, `eq:summary-L1-pointwise`,
      `eq:summary-L1-fromL2`) already had rows while the theorem stating them had
      none. Claimed on the `L²` clause, which is the one this module exports; the
      `L¹` clauses are carried by their own display rows here and on
      `DecayTransfer`. `partial` for the same reasons those rows are: the added
      a-priori hypotheses `hρ`/`hR`, and the fixed exponent `p = 2`.
  - label: eq:summary-L2
    declaration: sqrt_integral_sq_volterraSolution_le
    status: partial
    divergence: the per-mode display, proved with the a-priori profile finiteness of
      ρ as an added hypothesis; the paper derives that finiteness from the Neumann
      iteration of cor:picard instead of assuming it.
  - label: eq:summary-L2
    declaration: Xnorm_volterraSolution_le
    status: partial
    divergence: the paper's "and hence in the mixed norm ‖ρ‖_X ≤ (1−ε₀)⁻¹‖H‖_X"
      clause, proved with the added a-priori profile finiteness now assumed at every
      nonzero mode.
  - label: eq:summary-L1-fromL2
    declaration: exp_mul_volterraSolution_source_setIntegral_le
    status: partial
    divergence: same added a-priori profile finiteness on ρ as the L² transfer it
      chains with; the constant c_σ/(1−ε₀) and the |k|^{-1/2} gain are verbatim.
  - label: def:XnormSq-shadow
    source: volterra-b123-infra
    declaration: XnormSq
    status: proved
    divergence: B123 states this definition as the real-valued shadow of the Lean
      object rather than the reverse; the Lean uses eLpNorm and an ENNReal tsum, so
      no summability hypothesis is needed and the value is total.
  - label: lem:density-conversion-63
    declaration: exp_mul_volterraSolution_source_setIntegral_le
    status: partial
    divergence: deliberately not formalized as a single packaged theorem — it is a
      restatement of parts already proved, so it is recorded against its route-(b)
      component and as this module's documentation block; its ℓ²_k-of-L¹_t
      aggregation with general mode weights has no Lean counterpart.
  - label: eq:lemma63-l2k-L1t
    status: not-formalized
    divergence: the ℓ²_k aggregation of per-mode L¹_t norms against general
      nonnegative mode weights m(k), M(k) with m(k)|k|⁻¹ ≤ M(k); nothing in the Lean
      quantifies over such weight pairs.
tags:
  - volterra
  - density-decay
  - summary-export
  - cauchy-schwarz
  - weighted-l2
  - l1-conversion
  - x-norm
  - mixed-norm
  - eLpNorm
  - landau-damping
---

# Density-decay transfer — the `L² ⇒ L¹` conversion and the `X`-norm export

The export node, and the last module of the chain. Two jobs: the per-mode weighted
`L² ⇒ L¹` conversion, and the `ℓ²_k` mixed norm `‖·‖_X` in which the transfer is finally
stated. Together with `DecayTransfer` this completes all four parts of `thm:summary`.

The conversion's whole subtlety is a **false comparison that must not be used**. The
reverse bracket comparison `⟨k,kt⟩ ≳ ⟨k⟩·⟨kt⟩` fails for large `|k|` (`rmk:comparison`:
fix `t > 0` and let `|k| → ∞`; the ratio tends to `0`). The proof therefore evaluates
`∫_{t>0} ⟨k,kt⟩^{-2σ} dt` *exactly* — via the adapter
`OneDimIntegralEstimates.integral_mixedBracket_onLine_rpow_eq` — and reads off the honest
modal gain `|k|^{-1/2}`, rather than routing through any reverse comparison.

## Main definitions

- `cSigma` — the **mode-free `L²`→`L¹` Cauchy–Schwarz constant**
  `c_σ := (∫_{Ioi 0} (1+w²)^{-σ} dw)^{1/2}`, finite and positive exactly for `σ > 1/2`.
  Being `k`-free is what leaves `|k|^{-1/2}` as the only modal dependence.
- `XnormSq` — the **squared mixed `ℓ²_k` `X`-norm**
  `‖f‖_X² = ∑_{k≠0} |k|·‖A(·,k)·|f̂(·,k)|‖_{L²(0,∞)}²`, over the **nonzero** modes only
  (the zero mode is excluded throughout Part A). Valued in `ℝ≥0∞`, so no summability
  hypothesis is needed anywhere.
- `Xnorm` — `‖f‖_X = (‖f‖_X²)^{1/2}`, the `ℝ≥0∞` `rpow` at `1/2`, again total.

## Main theorems

- `cSigma_def` / `cSigma_pos` — the `rfl` display lemma and positivity for `σ > 1/2`,
  which is exactly the `2σ > 1` convergence threshold of the defining integral.
- `memLp_mixedBracket_neg_rpow` — **the bracket profile is in `L²`**: for `σ > 1/2` and
  `k ≠ 0`, `t ↦ ⟨k,kt⟩^{-σ} ∈ L²(Ioi 0)`. The square is dominated by
  `(|k|²)^{-σ}·(1+t²)^{-σ}` using `⟨k,kt⟩² = 1+(1+t²)|k|² ≥ |k|²(1+t²)`; `k ≠ 0` is what
  makes the dominating constant finite. This is the second Cauchy–Schwarz factor.
- `exp_mul_volterraSolution_setIntegral_le` — **`eq:L2-L1-mode-alpha0`**:
  `∫_{Ioi 0} exp(λ⟨k,kt⟩^s)·‖ρ‖ ≤ c_σ·|k|^{-1/2}·(∫_{Ioi 0} A²‖ρ‖²)^{1/2}`. Factor the
  integrand as `(A·‖ρ‖)·⟨k,kt⟩^{-σ}`, apply Cauchy–Schwarz at `p = q = 2`, evaluate the
  second factor exactly, and bound `⟨k⟩^{1-2σ} ≤ 1`. `σ > 1/2` is used **twice** — once
  for `c_σ`'s finiteness, once for that last bound. **No Volterra equation, no kernel
  bound and no smallness enter**: this is a pure weighted-norm conversion.
- `eLpNorm_two_toReal_eq_sqrt_integral_sq` — the **`eLpNorm` ↔ `√∫·²` bridge** for a
  nonnegative real `L²` profile. Any measure, no weight, nothing domain-specific; it is
  what lets the `eLpNorm`-form milestones chain with the real integrals of the `L¹`
  conversions.
- `sqrt_integral_sq_volterraSolution_le` — **`eq:summary-L2` per mode, in the paper's real
  form** `(∫A²|ρ̂|²)^{1/2} ≤ (1−ε₀)⁻¹·(∫A²|H|²)^{1/2}`, from `DecayTransfer`'s
  `eLpNorm_A_volterraSolution_le` through the bridge.
- `XnormSq_def` / `Xnorm_def` — the `rfl` display lemmas.
- `XnormSq_volterraSolution_le` — the **thin `ℓ²_k` summation, squared**:
  `‖ρ‖_X² ≤ (1−ε₀)⁻²·‖H‖_X²`. "Thin" is the point — the transfer constant is `k`-free and
  `H`-free, so it pulls straight out of the `tsum` and the summation adds no analysis
  (`ENNReal.tsum_le_tsum` termwise, then `gcongr`).
- `Xnorm_volterraSolution_le` — **`eq:summary-L2`'s mixed-norm clause**
  `‖ρ‖_X ≤ (1−ε₀)⁻¹·‖H‖_X`, by taking `ℝ≥0∞` square roots.
- `exp_mul_volterraSolution_source_setIntegral_le` — **`eq:summary-L1-fromL2`**, the
  principal export: the `L¹_t` bound with the *source* on the right,
  `∫₀^∞ exp(λ⟨k,kt⟩^s)·|ρ̂| ≤ (c_σ/(1−ε₀))·|k|^{-1/2}·(∫A²|H|²)^{1/2}`. Chains the
  conversion with the `L²` transfer. Note `σ > 1/2` here is strictly stronger than the
  `0 ≤ σ` the `L²` transfer alone needs — the conversion is what forces it.

## Mathematical role

This is the module downstream consumers actually import. Part A's development ends at a
statement of the form "a finite weighted `L²` source gives a summable, `L¹`-in-time
density with an explicit `k`-free constant and an honest `|k|^{-1/2}` modal gain", and
that is `exp_mul_volterraSolution_source_setIntegral_le` together with
`Xnorm_volterraSolution_le`. The `X`-norm defined here is also the norm in which Part B's
capstone is stated, so `XnormSq` is the interface object between the two parts.

## Downstream users

Slice 4's Gaussian-kernel modules (`GaussianKernel`, `GaussianMain`,
`GaussianSummation`) instantiate the whole chain at the concrete Vlasov–Poisson kernel;
the capstone `K_VP_rhoNeumann_Xnorm_bound` is stated in this module's `Xnorm` and applies
`Xnorm_volterraSolution_le` with `ρ = rhoNeumann`. `l1_summation_K_VP` is the `ℓ²_k`
weighted sum of the per-mode `L¹_t` norms exported here.

## Compatibility notes

- Imports `LandauDamping.Volterra.DensityDecayTransfer.DecayTransfer` (hence transitively
  `Mathlib`, `AnalysisBase`'s `PeriodicBox` / `ConvolutionLp` / `FrequencyLine` /
  `VelocityMoments`, and `LandauDamping.Base.{OneDimBracketIntegral, CountableMinkowskiL2}`).
- **Velocity-frequency re-typing**, as in the five modules before it: `latticeVecToX k` is
  `CylinderFourier.latticeToEuclidean k`, `sgWeight_def` is `sobolevGevreyWeight_apply`,
  `latticeFreqSq k` is `CylinderFourier.latticeNorm k ^ 2` (`latticeNorm_sq`) — so the
  source's `Real.sqrt (latticeFreqSq k)`, the modal magnitude `|k|` carrying both the
  `X`-norm weight and the `|k|^{-1/2}` gain, is spelled `latticeNorm k` — and
  `WeightedFourierSpaces.japaneseBracket k` is `CylinderFourier.latticeBracket k`, with
  `one_le_japaneseBracket k` replaced by `one_le_mixedBracket k 0` (`latticeBracket` *is*
  `mixedBracket` at velocity dimension `0`). Same real numbers throughout.
- **Two proof-body differences, neither touching a statement.**
  `memLp_mixedBracket_neg_rpow`'s continuity step is
  `CylinderFourier.continuous_mixedBracket` composed with `t ↦ t • latticeToEuclidean k`,
  replacing the source's rewrite to `Real.sqrt (1 + (1+t²)·latticeFreqSq k)` plus
  `Real.continuous_sqrt` — that rewrite existed only to expose a `√` the base already
  supplies (the same substitution `VolterraOperator`'s `continuous_A` made). And
  `exp_mul_volterraSolution_setIntegral_le`'s `1 ≤ ⟨k⟩` step is `one_le_mixedBracket k 0`
  rather than a `japaneseBracket`-specific lemma.
- **The exact bracket-integral adapter lives under `Base/`.**
  `OneDimIntegralEstimates.integral_mixedBracket_onLine_rpow_eq` — the exact evaluation of
  `∫_{t>0} ⟨k,kt⟩^{-2p} dt` this module's Cauchy–Schwarz step spends — is in
  [`LandauDamping/Base/OneDimBracketIntegral.lean`](landaudamping_base_onedimbracketintegral.md)
  as a D1 promotion candidate for `AnalysisBase.FunctionSpaces.OneDimIntegralEstimates`,
  under that base module's own namespace, so the call site reads exactly as in the source.
- **`def:XnormSq-shadow` cites B123, not Paper A**, hence the per-row `source:` override.
  Resolved against `Volterra_B123_All_Infrastructure.pedantic.tex` (the version of record
  per `sources.txt`) at TestProject tag `phase4-tex-sources` (`07684c7`), definition at
  line 381. Note the direction of that definition: B123 introduces it as "the real-valued
  shadow of Part A's `Volterra.XnormSq`", i.e. the tex documents the Lean rather than the
  other way round, and says so explicitly.
- **The added a-priori profile finiteness is a *sanctioned* scope choice, not an
  oversight.** Every `partial` row here (and the matching ones on the `DecayTransfer`
  page) narrows the paper by assuming `A·‖ρ‖ ∈ L²` rather than deriving it. Paper A
  derives it — `lem:general-transfer`'s proof carries the parenthetical "the norm
  `‖Aρ̂‖_{L^p_t}` is finite for `p<∞` once `‖AH‖_{L^p_t}<∞`, by the Neumann iteration of
  Corollary~\ref{cor:picard}" — so against Paper A the rows are `partial`. But B123's §B2
  "Scope choice" explicitly offers exactly this: "If the later target theorem is stated
  for an arbitrary solution, add either the a-priori per-mode `MemLp` hypothesis on `ρ`
  or a separate uniqueness theorem identifying `ρ` with `ρ_Neu` almost everywhere."
  The Lean took the first branch. The divergence is therefore a recorded representation
  choice with a documented closing route, not a gap in the mathematics.
- **`eq:lemma63-L1-from-X-mode` carries no row of its own.** It is
  `eq:L2-L1-mode-alpha0` rewritten in terms of `X_k` (`eq:Xk`): since
  `X_k = (|k|∫A²|ρ̂|²)^{1/2}`, the paper's `c_σ|k|⁻¹X_k` and the Lean's
  `c_σ·√(|k|⁻¹)·√(∫(A‖ρ‖)²)` are the same real number. Recording the restatement
  separately would inflate the correspondence table without adding fidelity information.
- **No rows for `cSigma`, `cSigma_def`, `cSigma_pos`, `memLp_mixedBracket_neg_rpow`,
  `eLpNorm_two_toReal_eq_sqrt_integral_sq`, `XnormSq_def`, `Xnorm_def`, `Xnorm` or
  `XnormSq_volterraSolution_le`.** The first three are this repo's required
  constant-plus-positivity idiom for the paper's `c_σ`; the next two are unlabelled inline
  steps (the Cauchy–Schwarz second factor, and a domain-free `L²` identification); the
  display lemmas are `rfl`; `Xnorm` is definitionally the square root of `XnormSq`; and
  `XnormSq_volterraSolution_le` is `Xnorm_volterraSolution_le` squared, the same paper
  clause counted once.
- **Verbatim port** of
  `PDE/HarmonicAnalysis/Volterra/DensityDecayTransfer/SummaryExport.lean` at TestProject
  tag `phase4-volterra-split` (`adf5841`) — the byte-exact sixth slice of the 2,269-line
  `DensityDecayTransfer.lean`. All 14 source declarations carried over under their own
  names; nothing restated, reordered or reproved.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Discharge the a-priori profile finiteness for the constructed solution.**
  `NeumannSeries`' `memLp_A_rhoNeumann` *is* the hypothesis at `ρ = rhoNeumann`, so every
  `partial` row here becomes `proved` for the Neumann solution as soon as the chain is
  instantiated — which is what slice 4 does. The arbitrary-solution case needs the
  uniqueness theorem B123's §B2 names as the alternative branch.
- **`lem:L2-to-L1` at general `α`** is unformalized (`eq:L2-L1-mode`), as is
  `lem:density-conversion-63`'s `ℓ²_k`-of-`L¹_t` aggregation over general mode weights
  (`eq:lemma63-l2k-L1t`). Neither is used downstream; the `α = 0`, `m(k) = |k|^a` instances
  the development needs are proved.
