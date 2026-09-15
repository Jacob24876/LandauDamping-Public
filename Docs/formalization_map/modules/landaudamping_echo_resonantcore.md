---
module_path: LandauDamping/Echo/ResonantCore.lean
import_path: LandauDamping.Echo.ResonantCore
namespace: LandauDamping.Echo
dependency_layer: HarmonicAnalysis
status: production
source: p06pre-b-echo-resonance-sum
alignment:
  - label: eq:core-reduction
    declaration: echo_core_bound
    status: proved
tags:
  - echo-resonance
  - gevrey
  - lattice-tail
  - landau-damping
---

# Resonant core and the easy regions (M008, M009)

Fourth submodule in the `LandauDamping/Echo/` chain (imports `ScalarEcho`).
Proves the `ℤ^d` factorization and threshold giving `echo_core_bound`
(`lemma_010`, M008), plus the diagonal `D` and off-resonant `O` easy regions
(`lemma_009`, M009).

Split from the former single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean`
(9,020 lines, 261 declarations). **Mechanical move only** — no statement or
proof text was altered. Layering is linear: each submodule imports the
previous one.

## Main definitions

None — every declaration in this module is a theorem; the `ℤ^d`-factorization
and easy-region constants (`C_⋆`, `S1_s`, `C_D`, `C_O`) are all supplied by
`ExponentAlgebra`/`ScalarEcho` and only consumed here.

## Main theorems

- `tsum_latticeVec_prod` — **`ℤ^d = ∏ℤ` factorization (`ℝ≥0∞`).** For a nonnegative `ℝ≥0∞`-valued weight `g : ℤ → ℝ≥0∞`, the lattice sum of the coordinate product factorizes as the `d`-fold power of the 1-D sum; induction on `d` along `Fin.consEquiv`, using unconditional `ENNReal` Tonelli/`tsum_mul` (no summability side condition).
- `echo_core_active_le` — **reduced-core lattice sum at a fixed active coordinate, `≤ (S1_s(c''))^d`.** For a chosen active coordinate `j`, the reduced majorant carries the fast rate `c''` at `j` and the slower rate `c'` at every spectator `i ≠ j`; spectator monotonicity (`c'' ≤ c'`) plus `tsum_latticeVec_prod` gives the `d`-fold power of `echoLatConst1 c'' s`.
- `echo_core_active_bound` — **reduced-core bound at a fixed active coordinate, with the constant and threshold.** Multiplies `echo_core_active_le` by the nonnegative constant `C_⋆ · κ^{(1−s)α−2}`, then discharges the **threshold** `κ^{(1−s)α−2} ≤ 1` (`echo_kappa_rpow_le_one`, M002), leaving `C_⋆ · (S1_s(c''))^d`.
- `echo_core_bound` — **`lemma_010` resonant-core bound (`eq:threshold`).** Summing `echo_core_active_bound` over the `d` possible active coordinates `j_⋆` gives `S_core(t,k) ≤ C_⋆ · d · (S1_s(c''))^d`, the finite (`≲ 1`) constant the row assembly plugs in for the resonant contribution.
- `echo_regionD_reduced_bound` — **Region D reduced-integrand bound** (reflection change of variables): for `β > 0`, `0 < s`, `∫_{[t/2,t]} (t−τ)·e^{−β(t−τ)ˢ} dτ ≤ echoConstD β s`.
- `echo_bound_regionD` — **`lemma_009` Region D bound (diagonal).** For a nonzero mode `k` with `|k| = rmag(kvec k) ≥ 1`, the diagonal drift integral `∫_{[t/2,t]} (t−τ)·e^{−β·⟨0, kt−kτ⟩ˢ} dτ ≤ echoConstD β s`.
- `exists_regionO_sup_bound` — **Region O exp-beats-poly sup constant `C_O` (finiteness).** For `γ > 0`, `0 < s`, the profile `y ↦ y²·e^{−γ(y/100)ˢ}` is bounded on `[1,∞)` by a finite `C ≥ 0`, via the Gevrey self-bound `self_le_const_mul_exp_rpow` at rate `γ'/2` (`γ' = γ·(1/100)ˢ`) squared.
- `echo_bound_regionO_permode` — **`lemma_009` Region O per-mode bound (off-resonant).** For a mode pair `k, ℓ` with `|k|, |ℓ| ≥ 1`, on any measurable window `S ⊆ [t/2,t]` where the off-resonant condition `(1/100)|k|t ≤ |kt − ℓτ|` holds, the per-mode drift integral is `≤ (C/8)·e^{−(β/2)|m|ˢ}` (`m = k − ℓ`), via the subadditivity split, the off-resonant lower bound, `|k|/|ℓ| ≤ |k|`, `∫_S (t−τ) ≤ t²/8`, and the sup bound at `y = |k|t`.
- `echo_regionO_tsum` — **Region O `ℤ^d`-tail assembly (`S_s`).** Summing the per-mode Region-O majorant `A·e^{−(β/2)|m|ˢ}` over the full lattice `m ∈ ℤ^d` gives `A·echoLatConstD (β/2) s`, the finite Euclidean `d`-D Gevrey tail (M004), used to enlarge the off-resonant `ℓ`-sum to all `m ∈ ℤ^d`.

## Mathematical role

Delivers the resonant-core summability that makes the `s > 1/3` threshold
close: after the `ℤ^d` coordinate factorization (`tsum_latticeVec_prod`), the
per-coordinate reduced sum is bounded by `(S1_s(c''))^d`, giving the finite
core bound `echo_core_bound`. The diagonal and off-resonant complements
(`echo_bound_regionD`, `echo_bound_regionO_permode`/`echo_regionO_tsum`) are
the "easy" pieces of the row window split, alongside the resonant core proved
here from `ScalarEcho`'s `scalar_echo_bound`.

## Downstream users

`Row`, `GainDecay`, `WindowIntegral`, and `ColumnWindowSplit` (transposed
core/off-resonant column bounds), and ultimately the row/column deliverables
and the `LandauDamping.Echo` shell.

## Compatibility notes

- Imports `ScalarEcho` (hence transitively `Defs`, `ExponentAlgebra`), plus
  the shared base imports.
- **The velocity-frequency type.** The `ℤ^d`-factorization block (M008) is
  `η`-free. The two easy regions (M009) carry the drift vector
  `W = kt − ℓτ = modeVel t k - modeVel τ ℓ`, which the source typed in the
  **sup**-normed `PDEGeometry.X d = Fin d → ℝ`; here it lives in
  `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)`, where `rmag W = ‖W‖` and
  `CylinderFourier.mixedBracket k W = √(1 + latticeNorm k ^ 2 + ‖W‖ ^ 2)`.
  Statements are verbatim modulo that re-typing; only three proof steps
  differ: `sqrt_etaFreqSq_le_mixedBracket` → `CylinderFourier.norm_le_mixedBracket`;
  the coordinatewise `funext i; simp; ring` for `kt − kτ = (t−τ)•k` becomes
  `module` on `EuclideanSpace`; and the `(… : Fin d → ℝ)` ascriptions on the
  drift vector become `(… : EuclideanSpace ℝ (Fin d))`.
- This is a **verbatim port** of
  `PDE/HarmonicAnalysis/EchoResonanceSum/ResonantCore.lean` at TestProject tag
  `phase4-echo-split` (`fb9f5ff`): statements and proofs verbatim modulo the
  `W` re-typing above.

- **`echo_bound_regionD` and `echo_bound_regionO_permode` carry no `alignment:` row.** They were
  previously tagged `lemma_009 (Region D)` / `lemma_009 (Region O)` — invented work-order labels,
  which the blueprint's own rule forbids. Resolved against
  `P06pre_b_echo_resonance_sum_corrected_detailed.tex` at TestProject tag `phase4-tex-sources`:
  the packet's resonant-core argument has **no region decomposition as a labelled statement** — the
  near/far split is a step inside the proof of `eq:core-reduction`, which `echo_core_bound` already
  carries. Recording these two against that display again would double-count one correspondence.
  The rows are dropped rather than relabelled, since a row needs a real label and none exists.

## Deferred tasks

- None. Mechanical split only — no `sorry`/`admit`/`axiom`, no statement or
  proof text altered from the original monolith.
