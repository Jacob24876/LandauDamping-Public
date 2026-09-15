---
module_path: LandauDamping/Base/FieldTrace/Defs.lean
import_path: LandauDamping.Base.FieldTrace.Defs
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
status: production
source: p00a-field-trace-infra
alignment:
  - label: eq:P00A-Seps
    declaration: Seps
    status: proved
    divergence: defined as the pointwise product of the Gaussian symbol with the
      coefficient field rather than through a multiplier combinator (Stage-4
      decision Q1); the displayed formula is identical and Seps_apply is still rfl.
      SCOPE NOTE, P11 slice 3 - Seps survives verbatim and its whole SymbolBound API
      stays live, but it no longer feeds Jeps, whose body was replaced by the flat
      regularizer. So this row now records a definition that the density-trace chain
      does not consume; a later packet is expected to.
  - label: eq:P00A-density-trace
    declaration: densityTrace
    status: proved
    divergence: the displayed identity is exact, and since the P11 slice-3 repair the
      Lean's Jeps agrees with it, provably. History, kept because the page published the
      opposite twice. Until 2026-08-14 the Lean's Jeps convolved against thetaepsFourier,
      the UNNORMALIZED transform with integral (2 pi)^n, whereas the packet writes
      J_eps h = theta_eps S_eps h in velocity space; the two differed by exactly (2 pi)^n,
      and this page's original text ("they agree by the convolution theorem") was wrong.
      That was found 2026-08-11 in the P10 intake, the first consumer to need the identity
      rather than a bound, and filed as MATH-P10-Jeps-2pi. The P11 repair takes that entry's
      branch (a) - normalize - so Jeps is now written against the unit-mass thetaepsHeat
      with integral 1, and the discrepancy is gone rather than deferred. The arithmetic is
      thetaepsHeat_eq_bare_transform_smul on the HeatKernel page. Note the repair also
      changed WHICH object Jeps is - the flat regularizer, cutoff times heat smearing,
      rather than the composite with S_eps - which is the separate row below.
  - label: lem:P11-Jflat
    source: p11-density-source-easy-terms
    declaration: Jeps
    status: proved
    divergence: the body is the displayed flat regularizer on the nose, cutoff times
      convolution against the unit-mass kernel, with no (2 pi)^{-d} anywhere. Recorded as a
      divergence only because this REPLACED a landed definition rather than adding one -
      see the retirement notes on the FiberBounds, Wq2Aggregate, DensityTraceBound and
      ConvSmoothness pages for the seven declarations that went with it.
  - label: def:P11-Pi
    source: p11-density-source-easy-terms
    declaration: Pieps
    status: proved
  - label: def:P11-Pi
    source: p11-density-source-easy-terms
    declaration: finite_support_Pieps
    status: proved
  - label: eq:P00A-field-fourier
    declaration: fieldCoeff
    status: proved
    divergence: the packet defines the coefficient for k ≠ 0 and separately
      stipulates Ê(t,0) = 0; the Lean defines it by one formula at every k and
      derives the zero-mode vanishing as fieldCoeff_zero, so the stipulation
      becomes a theorem rather than a convention.
tags:
  - field-trace
  - epsilon-regularizer
  - gaussian-multiplier
  - density-trace
  - vlasov-poisson
  - mixed-coefficient-field
  - d1-quarantine
  - landau-damping
---

# Field trace — the ε-regularizer definition chain (D2/D4/D5/D6/D8)

The quarantined chain Stage 4's Gevrey commutator bridge needs:

    cd · sepsSymbol → Seps · thetaeps → thetaepsFourier → Jeps → densityTrace → fieldCoeff

Definitions plus their cheap structural facts — positivity, boundedness by `1`, `rfl` display
lemmas, and the zero-mode vanishing. **No estimates and no approximation theory.**

## Main definitions

- `MixedCoeffField` — `LatticeVec d → EuclideanSpace ℝ (Fin n) → ℂ`. One name for what the
  source spelled twice (see the compatibility notes).
- `cd` — the mixed Plancherel constant `(2π)^(d-n)`, kept named per `Q-LA-1`. Note `d - n` is
  **truncated** natural subtraction, so at `n > d` this is `1` rather than a negative power.
- `sepsSymbol` — the D4 Gaussian multiplier symbol `e^{-ε²⟨k,η⟩²}`, on the base's mixed
  bracket. No sign hypothesis on `ε`, which enters only as `ε²`.
- `Seps` — the D4 multiplier `(Ŝ_ε h)_k(η) = e^{-ε²⟨k,η⟩²} ĥ_k(η)`, defined pointwise.
- `thetaeps` — the D5 velocity Gaussian `e^{-ε²‖v‖²}`.
- `thetaepsFourier` — its `η`-transform `(π/ε²)^{n/2} e^{-‖η‖²/(4ε²)}` under the packet's
  forward convention.
- `Pieps` — the P11 mode cutoff `Π_ε(k) = 1_{|k| ≤ 1/ε}` (`def:P11-Pi`), the only `k`-dependence
  the repaired regularizer carries.
- `Jeps` — since the P11 slice-3 repair, the **flat** regularizer
  `Ĵ^♭_ε h_k(η) = Π_ε(k)·(Θ_ε *_η ĥ_k)(η)`: the cutoff times convolution against the *unit-mass*
  heat kernel `thetaepsHeat`, with the lattice index untouched by the integral. It was
  `ϑ̂_ε *_η (Ŝ_ε h)_k` until 2026-08-14.
- `densityTrace` — the D6 regularized density trace `Ĵ_ε h_k(kt)`. **This is where `n = d` is
  imposed**; everything above is generic in independent `(d, n)`.
- `fieldCoeff` — the D8 field Fourier coefficient `-i k Ŵ(k) ρ̂_ε[h](t,k)`, `ℂ^d`-valued.
  Reality is not asserted (`Q-H-1` default).

## Main theorems

- `cd_def` — the `rfl` display for the Plancherel constant.
- `cd_pos` — `0 < c_d`. The **only** fact any consumer uses about `c_d`.
- `sepsSymbol_def` — the `rfl` display.
- `sepsSymbol_pos` — the Gaussian symbol is positive, from `Real.exp_pos`.
- `sepsSymbol_nonneg` — the same, weakened.
- `sepsSymbol_le_one` — the symbol is `≤ 1`, its exponent `-ε²⟨k,η⟩²` being `≤ 0`.
- `Seps_apply` — `rfl`, and stays `rfl` under the pointwise definition.
- `thetaeps_def` — the `rfl` display for the velocity Gaussian.
- `thetaeps_pos` — positivity.
- `thetaeps_nonneg` — the same, weakened.
- `thetaeps_le_one` — `ϑ_ε(v) ≤ 1`; the step that was `etaFreqSq_nonneg` in the source is now
  `sq_nonneg ‖v‖`.
- `thetaepsFourier_def` — the `rfl` display for the transform.
- `thetaepsFourier_pos` — positivity, and **this one needs `0 < ε`** while the display lemma
  does not: at `ε = 0` the base `π/ε²` is a division by zero and the `rpow` degenerates. The
  asymmetry in the signatures is deliberate.
- `thetaepsFourier_nonneg` — the same, weakened.
- `Pieps_def` — the `rfl` display for the cutoff.
- `Pieps_nonneg`, `Pieps_le_one` — the cutoff is `{0,1}`-valued, hence in `[0,1]`.
- `Pieps_neg` — the cutoff is even in `k`. This is what keeps `conjSymmetric_Jeps` true after the
  repair, together with the evenness of `Θ_ε`.
- `Pieps_mul_self` — idempotence.
- `Pieps_eq_zero_of_lt`, `Pieps_eq_one_of_le` — the two branches, named so no consumer has to
  unfold an `if`.
- `finite_support_Pieps` — **the property the repair buys**: `{k | Π_ε(k) ≠ 0}` is finite, the
  lattice points with `|k| ≤ 1/ε` lying in a cube of side `2/ε`. This does, by finiteness, the job
  the retired Gaussian factor `e^{-ε²(1+|k|²)}` did by decay. Carries `0 < ε` because the
  blueprint's signature does; the proof does not use it (the coordinate bound `|kⱼ| ≤ |k|` is
  unconditional), so the Lean statement is strictly stronger than the one requested.
- `Jeps_apply` — the `rfl` display for the regularizer; still `rfl` after the repair.
- `densityTrace_def` — the `rfl` display for the density trace.
- `fieldCoeff_apply` — the `rfl` display for the field coefficient's components.
- `fieldCoeff_zero` — the field coefficient vanishes at the zero mode, the `-i k` prefactor
  being zero there. Unconditional: no hypothesis on `ε`, `W`, `a` or `t`.

## What this module is *not*

Three scope boundaries, all deliberate:

**Not the ε→0 approximation theory.** `SepsApprox` and `SepsProperties` (968 lines, P04-tagged)
remain dropped, pending the human decision the staging plan §5 reserves on whether the ε→0
regularizer-approximation results are still wanted. Porting these *definitions* neither
reverses nor pre-empts that — nothing here asserts anything about the limit.

**Not the analytic properties of `Jeps`.** The Bochner integral in `Jeps` is junk (zero) where
its integrand is not integrable, and nothing here asserts integrability, or continuity of the
fiber `η ↦ Ĵ_ε h_k(η)`. That continuity is `lem:P00A-continuous-fibers` — the packet's own
first substantive claim, and what makes `densityTrace`'s pointwise evaluation "an honest
pointwise value, not a distributional trace". Stage 4's two consumers touch `Jeps` only
through `densityTrace`'s value and need neither, so neither is migrated. **A later stage that
wants `densityTrace` to mean anything analytically will need `lem:P00A-continuous-fibers`
first.**

**Not the field itself.** `field` / `field_apply` (source lines 246–250), the torus Fourier
series `E_ε[h](t,x) = ∑_k Ê_ε[h](t,k) e^{ik·x}`, are absent. They rest on the source's
`InverseFourierSeries` layer, which the staging plan flags as a reinvented periodic
Fourier-series layer duplicating Mathlib's `AddCircle`/`fourier` and **obsolete by design**.
No Stage-4 consumer references them — every apparent hit was prose in a docstring. A later
stage needing the field should re-express it against the canonical `Cylinder` API, not
reintroduce that layer.

## Why it lives under `Base/`, and why it stays

Decision **D1** routes content bucket C needs but `AnalysisBase` has not rebuilt into
`LandauDamping/Base/**`, rather than blocking on a cross-repository round trip. This is 26 of
`FieldTrace/Defs.lean`'s 55 declarations — the contiguous chain above — sized by used-symbol
surface rather than module line count (staging plan §5).

**Unlike `MultiIndex` or `CountableMinkowskiL2`, this is not a promotion candidate.**
Everything here touches `Seps` / `Jeps` / `densityTrace` / `fieldCoeff`, which §5 records as
*irreducibly Vlasov–Poisson-specific*. It is under `Base/` because it is foundational **for
this repo**, and it should stay.

## Downstream users

`Gevrey/Commutator/FieldBridge.lean` (Stage 4 slice 4) — and only it. Exactly two of
`GevreyCommutator`'s 37 declarations consume this chain, via `densityTrace` and `fieldCoeff`;
the module's own "theorem-drift firewall" keeps the other 35 clear of it.

## Compatibility notes

- Imports `Mathlib`, `AnalysisBase.Geometry.PeriodicBox` and
  `AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket`.
- **Velocity-frequency re-typing**, as throughout Phase 4: the source's sup-normed
  `PDEGeometry.X n` becomes `EuclideanSpace ℝ (Fin n)`, and `mixedBracket` is
  `CylinderFourier.mixedBracket`, already generic in independent `(d, n)` with no `n = d`
  hypothesis — so the genericity of `Seps`/`Jeps` survives and `n = d` is imposed only at
  `densityTrace`/`fieldCoeff`, exactly where the source imposes it.
- **`etaFreqSq` disappears, and the base obsoleted it on purpose.** The source's
  `etaFreqSq η = ∑ i, (η i)^2` is `‖η‖ ^ 2` on `EuclideanSpace` — the same real number. There
  is **no `def etaFreqSq` in `AnalysisBase`**: `Cylinder/Multiplier/Bracket.lean` records that
  the source's three `etaFreqSq_smul_latticeVecToX`-style lemmas *collapse* into `norm_smul`.
  Accordingly `thetaeps_le_one`'s `etaFreqSq_nonneg v` step is `sq_nonneg ‖v‖`. *The Stage-4
  blueprint initially claimed `etaFreqSq` was base-covered; that came from grepping the string,
  which occurs there only in docstrings. Corrected in the blueprint.*
- **One proof-body difference beyond the re-typing.** `densityTrace` evaluates the fiber at
  `t • latticeToEuclidean k` rather than the source's bare lambda `fun i => t * (k i : ℝ)` —
  the same vector, but `EuclideanSpace` is `WithLp 2 (…)`, whose coercion is not automatic, so
  the lambda does not typecheck. This is the Stage-3 idiom (`A`, `Kβmaj` and the rest all
  evaluate at `t • latticeToEuclidean k`).
- **`Seps` is defined pointwise — a recorded representation choice, not transcription.** The
  source has `Seps ε a = mixedFourierMultiplierCoeffs (fun k η => sepsSymbol ε k η) a`, with
  `Seps_apply` proved by `rfl`. `mixedFourierMultiplierCoeffs` is **not** in `AnalysisBase`,
  and carrying it would mean quarantining a second module for a combinator used once. Signed
  off at the Stage-4 gate (Q1): define the pointwise product. `Seps_apply` remains `rfl` and no
  downstream rewrite changes.
- **`MixedCoeffField` is declared here rather than imported.** The source carries
  `MixedCoeffField` (in `MixedCylinderFourier`) *and* a duplicate `MixedCoeff` (in
  `MixedFrequencyWeights`) — two names for `LatticeVec d → X n → ℂ`. One name on the way in,
  per the staging plan's instruction to fix duplicated and paper-internal names during
  migration. Consumers using either source name port to this one.
- **`eq:P00A-bracket` carries no row.** The joint bracket `⟨k,η⟩ = (1+|k|²+|η|²)^{1/2}` is the
  base's `CylinderFourier.mixedBracket`, declared in `AnalysisBase` and so on no module page
  here — the same cross-repository schema limit recorded for `lem:lfsq-basic` on the
  `GaussianKernel` page. Noted in prose rather than as a false `not-formalized` row.
- **No rows for `sepsSymbol`, `thetaeps`, `thetaepsFourier` or `Jeps`.** `sepsSymbol` is the
  symbol factored out of `eq:P00A-Seps`, and the packet displays `ϑ_ε` and `J_ε h = ϑ_ε S_ε h`
  in an **unlabelled** display (P00A lines 60–63), so there is no label to cite. Their content
  is recorded against `eq:P00A-density-trace`'s `divergence:`, which is where the
  velocity-space-versus-Fourier-side question actually bites.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/Defs.lean` lines 101–240 at TestProject
  tag `phase4-volterra-split` (`adf5841`). All 26 declarations carried over under their own
  names, in source order; statements verbatim modulo the re-typing and the `Seps` choice.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`lem:P00A-continuous-fibers` is not formalized**, so `densityTrace`'s pointwise evaluation
  is currently a definition without its justification. Nothing in Stage 4 needs it; anything
  that wants `densityTrace` to carry analytic meaning does.
- ~~**The mixed Plancherel identity `eq:P00A-mixed-plancherel` is not formalized**~~ — **closed in
  Stage 5 slice 2.** Its row moved to the
  `Base/FieldTrace/FiberSobolev/Plancherel` page against `parseval_mixed`, and is `proved`. It
  turned out to be base-covered outright (`CylinderFourier.weightedFourierSq_one`),
  hypothesis-free and with Plancherel constant **`1`**. **Consequence for this module: `cd`'s
  *value* is now known to be wrong for this framework** — `(2π)^{d-n}` is the old repository's
  *balanced* constant, not `AnalysisBase`'s Plancherel constant. Nothing is broken, because as
  this page predicted no consumer reads it, and the downstream norm is built without it. `cd` is
  vestigial; retiring or re-valuing it is a deferred task on the `Plancherel` page.
- ~~**`Jeps`'s two definitions are not equal** — they differ by `(2π)^n`~~ — **closed in the P11
  slice-3 commit, on `MATH-P10-Jeps-2pi`'s branch (a).** `Jeps` is now written against the
  unit-mass `thetaepsHeat` (`∫Θ_ε = 1`), so it *is* the packet's velocity-space object, with no
  `(2π)^{-d}` carried anywhere downstream. `thetaepsFourier` is **kept, untouched**: it is the
  honest unnormalized transform and `GaussianKernelBounds.lean`'s whole derivative/`L¹` API is
  stated at it. `thetaepsFourier`'s formula as the transform of `thetaeps` is still asserted
  rather than derived — that half is unchanged and is not `MATH-P10-Jeps-2pi`.
- **The repair retired seven landed declarations, four of them here-adjacent.** Two were *false*
  for the repaired `Jeps` (`integrable_iteratedCoordDerivX_JepsX`, `regularized_fiber_S3RegX` —
  Tonelli counterexample), five were true-but-unreachable-and-consumerless. The dispositions and
  the counterexample live on the `FiberBounds`, `Wq2Aggregate`, `DensityTraceBound` and
  `ConvSmoothness` pages; the revision of the blueprint's own "delete 2, restate 2" formula is
  recorded in `_formalization/deferrals.yaml` under `HYG-P11-repair-lean`.
- **Not a promotion candidate** — this module is meant to stay under `Base/`.
