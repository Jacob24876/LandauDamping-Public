---
module_path: LandauDamping/Echo/ScalarEcho.lean
import_path: LandauDamping.Echo.ScalarEcho
namespace: LandauDamping.Echo
dependency_layer: HarmonicAnalysis
status: production
source: p06pre-b-echo-resonance-sum
alignment:
  - label: lem:preb-subadd
    declaration: half_add_rpow_le_mixedBracket_rpow
    status: proved
  - label: lem:pre-b-coord-split
    declaration: mixedBracket_rpow_ge_coordBracket_sum
    status: proved
  - label: lem:pre-b-poly-conv
    declaration: rpow_mul_exp_neg_le
    status: proved
  - label: eq:scalar-echo
    declaration: scalar_echo_bound
    status: proved
tags:
  - echo-resonance
  - gevrey
  - rpow
  - landau-damping
---

# Bracket split, poly-conversion, and the scalar echo bound (M006, M007)

Third submodule in the `LandauDamping/Echo/` chain (imports `ExponentAlgebra`).
Proves the coordinate bracket-split / poly-conversion infrastructure (M006)
and the analytic heart of the packet: the per-mode scalar echo bound
`scalar_echo_bound` (`lemma_008`), assembled from the three case bounds E0 /
Region N / Region M (M007.b–e).

Split from the former single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean`
(9,020 lines, 261 declarations). **Mechanical move only** — no statement or
proof text was altered.

Note on a textual near-duplicate: the module's introductory doc comment
(around the M007.a milestone note) previews the planned `scalar_echo_bound`
signature in a fenced code block — this is documentation, not a second
declaration. There is exactly one real `scalar_echo_bound` declaration in this
file, the proved theorem at the end (M007.e).

## Main definitions

- `coordBracket` — the 1-D coordinate bracket `⟨a,b⟩ = √(1 + a² + b²)` (the mixed bracket specialized to a single lattice/velocity coordinate; representation choice R6).
- `echoScalarG` — **the variable-neutral scalar echo integrand** (representation choice R-M007.1): `echoScalarG P s c t ratioAmp kj ℓj A τ` combines the capped amplitude `ratioAmp`, the drift `t − τ`, the coordinate decay `exp(-(c·λ_∞/d)·⟨kj−ℓj, kj t − ℓj τ⟩ˢ)`, and the gain `exp((λ(t) − λ(τ))·Aˢ)`.
- `echoRegionNC1` — the `exp`-beats-poly majorant constant `C₁` (`self_le_const_mul_exp_rpow`) at rate `c·λ_∞/(d·4·2ˢ)`, used by the Region-N poly-conversion; total via a `dite` guard.
- `echoE0Const` — diagonal (`n = 0`) scalar echo constant `C_E0 = (100/99)·(2√d)²·echoConstD(c·λ_∞/d) s`.
- `echoRegionNConst` — Region-N (echo-near) scalar echo constant `C_N = (100/99)·(1/8)·(2√d)²·echoRegionNC1²`.
- `echoRegionMConst` — Region-M (echo-main) scalar echo constant `C_M = (100/99)·Cpoly·c₂^(−α)·echoConstM(c·λ_∞/(2d)) s·(1/2)^(1−α)·(2√d)²`, with `α = echoAlpha s P.a`, `Cpoly = α^α·e^{−α}`, `c₂ = (P.a·P.delta/4)·(100/202)·((√2)^{P.a+1})⁻¹`.
- `echoScalarConst` — the mode-uniform scalar echo constant `C_⋆ = C_E0 + C_N + C_M`.

## Main theorems

- `half_add_rpow_le_add_rpow` — **`lemma_004`** concavity/averaging lower bound: for `0 ≤ s`, `A, B ≥ 0`, `½(Aˢ + Bˢ) ≤ (A + B)ˢ`.
- `half_add_rpow_le_mixedBracket_rpow` — **`lemma_004` bracket split**: the mixed bracket dominates the average of its lattice and drift halves, `½(|m|ˢ + |η|ˢ) ≤ ⟨m,η⟩ˢ`, via the `CylinderFourier` WM1 dominations.
- `coordBracket_nonneg` — `coordBracket` is nonnegative.
- `coordBracket_le_mixedBracket` — **`lemma_005` coordinate domination** (the "shared `+1`" point): every 1-D coordinate bracket is `≤` the full mixed bracket.
- `mixedBracket_rpow_ge_coordBracket_sum` — **`lemma_005` (LOAD-BEARING) coordinate factorization**, arbitrary `d`: `(1/d)·∑ⱼ ⟨mⱼ,ηⱼ⟩ˢ ≤ ⟨m,η⟩ˢ`.
- `exp_neg_mixedBracket_rpow_le_prod` — **`lemma_005` exponential factorization**: `exp(-β⟨m,η⟩ˢ) ≤ ∏ⱼ exp(-(β/d)⟨mⱼ,ηⱼ⟩ˢ)`, the separable product M008 sums over `ℤ^d`.
- `rpow_mul_exp_neg_le` — **`lemma_006` poly conversion (`C₀ = 1`)**: `Xᵅ·exp(-X) ≤ αᵅ·exp(-α)` for `α ≥ 0`, `X > 0`.
- `echo_kappa_neg2_le` — **(P1)** for `κ ≥ 1` the plain `κ^(-2)` is dominated by the threshold power `κ^((1−s)α − 2)`.
- `sigma_inv_sq_le` — **(P2)** `σ^(-2)` is controlled by `κ^(-2)` up to the geometric factor `(2√d)²`, from the coordinate lower bound `σ ≥ κ/(2√d)` (M005).
- `gain_le_one` — **(P3)** the gain `exp((λ(t) − λ(τ))·Aˢ) ≤ 1` on the resonant window `τ ∈ [t/2, t]`.
- `echoScalarG_nonneg` — **(P4)** nonnegativity of `echoScalarG` on the resonant window.
- `continuous_echoScalarG` — **(P4)** continuity of the scalar echo integrand in `τ`.
- `integrableOn_echoScalarG` — **(P4)** integrability of the scalar echo integrand on `[t/2, t]`.
- `echoRegionNC1_spec` — defining property of `echoRegionNC1`: positive, and majorizes `r` by `echoRegionNC1 · exp((c·λ_∞/(d·4·2ˢ))·rˢ)` for `r ≥ 1`.
- `echoE0Const_nonneg` — the diagonal scalar echo constant `C_E0` is nonnegative.
- `echoRegionNConst_nonneg` — the Region-N scalar echo constant `C_N` is nonnegative.
- `echoRegionMConst_nonneg` — the Region-M scalar echo constant `C_M` is nonnegative (given `0 ≤ echoAlpha s P.a`).
- `echoScalarConst_nonneg` — the assembled scalar echo constant `C_⋆` is nonnegative.
- `echo_bound_E0` — **case E0 (`n = 0`, diagonal active coordinate) — M007.b**: the diagonal drift integral is `≤ C_E0 · κ^((1−s)·echoAlpha s a − 2)`.
- `echo_bound_regionN` — **case Region N (`n ≥ 1`, echo-near, gain dropped) — M007.c**: `≤ echoRegionNConst · κ^(-2) · exp(-(c·λ_∞/(4d))·nˢ)` — a bare `κ^(-2)`, no threshold power yet (upgraded in M007.e).
- `jbr_le_sqrt2_mul` — **√2 window bound**: for `1 ≤ t`, `r² ≤ t²`, the Japanese bracket `⟨r⟩ ≤ √2·t`.
- `echo_X_lower_bound` — **X lower bound** (time-gap route, pure real algebra): the gain exponent `X = (λ(τ)−λ(t))·Aˢ` is bounded below by `c₂·(σw)·κ^{s−1}·t^{s−1−a}`, from the time-gap, the two `√2` window bounds, `A ≥ κt`, and `σ ≤ (202/100)κ`.
- `echo_exp_neg_le_poly` — **poly-conversion consequence**: `e^{−X} ≤ (αᵅ·e^{−α})·Xlb^{−α}` from `Xᵅe^{−X} ≤ αᵅe^{−α}` and a positive lower bound `Xlb ≤ X`.
- `echo_rpow_neg_expand` — **`rpow` expansion**: `(c·v·κ^{s−1}·t^{s−1−a})^{−α} = c^{−α}·v^{−α}·κ^{(1−s)α}·t^{(1+a−s)α}`.
- `echo_rpow_half_cancel` — **`rpow` half-cancellation**: `t^{α−1}·(n·t/2)^{1−α} = (1/2)^{1−α}·n^{1−α}`.
- `exp_neg_coordBracket_rpow_le_split` — **coordinate-bracket subadditivity split**: `e^{−β⟨a,b⟩ˢ} ≤ e^{−(β/2)|a|ˢ}·e^{−(β/2)|b|ˢ}`.
- `integral_comp_affine_even` — **affine change of variables on the whole line** for an even integrable profile: `∫ F0(b − ℓτ) dτ = |ℓ|⁻¹ ∫ F0`.
- `echo_bound_regionM` — **case Region M (`n ≥ 1`, echo-main) — M007.d**: the highest-risk case bound (gain carried through the full regularity threshold, not dropped); `≤ echoRegionMConst · κ^((1−s)·echoAlpha s a − 2) · exp(-(c·λ_∞/(4d))·nˢ)`.
- `scalar_echo_bound` — **M007.e (`lemma_008`), the assembled scalar echo bound, the pinned M007 output surface.** Combines `echo_bound_E0` / `echo_bound_regionN` / `echo_bound_regionM` (window split along the exact `RegionN`/`RegionM` boundary, Region-N's bare `κ^(-2)` upgraded via (P1)) into `∫_{[t/2,t]} echoScalarG ≤ echoScalarConst · κ^((1−s)·echoAlpha s a − 2) · exp(-(c·λ_∞/(4d))·nˢ)`. Needs two hypotheses beyond the M007.a pinned prose sketch — `haP : a = P.a` and the mode-difference dichotomy `hndich : n = 0 ∨ 1 ≤ n` — both flagged by the file's own docstring as trivially discharged by the row/column consumers.

## Mathematical role

The analytic heart of the packet: a per-mode, single-active-coordinate
estimate on the resonant window `[t/2,t]`, obtained by splitting the window
along the exact `RegionN`/`RegionM` boundary and combining the diagonal /
near / main case bounds with the explicit constant `C_⋆ = C_E0 + C_N + C_M`.
The `s > 1/3` threshold is carried by the `(1−s)·echoAlpha s a − 2` power of
`κ`; Region N alone only reaches the bare `κ^(-2)`, and M007.e is what
upgrades it via (P1) once the constant sum is assembled.

## Downstream users

`ResonantCore` (the `ℤ^d`-factorization milestone re-derives the mode-uniform
constant `C_⋆` this file exposes), `Row`, `GainDecay`, `WindowIntegral`, and
`ColumnWindowSplit` (transposed reuse of `echoScalarG`/`scalar_echo_bound` for
the column sum, per the variable-neutral representation choice R-M007.1), and
ultimately the row/column deliverables and the `LandauDamping.Echo` shell.

## Compatibility notes

- Imports `Defs`, `ExponentAlgebra`, plus the shared base imports.
- **The velocity-frequency type.** Only the four bracket-split /
  coordinate-factorization lemmas of the M006 block mention the velocity
  frequency `η` at all; everything downstream (from `echoScalarG` on) is
  phrased in the *scalar* coordinate bracket `coordBracket` and is untouched
  by the retyping. The source typed `η : PDEGeometry.X d = Fin d → ℝ` (a
  **sup**-normed space, forcing the coordinate spellings
  `latticeFreqSq`/`etaFreqSq`); here `η : EuclideanSpace ℝ (Fin d) =
  WithLp 2 (Fin d → ℝ)`, where `‖η‖` *is* the source's `|η|` and
  `rmag η = ‖η‖`. The statements are otherwise verbatim. Lemma-name map:
  `MixedFrequencyWeights.mixedBracket` → `CylinderFourier.mixedBracket`;
  `sqrt_latticeFreqSq_le_mixedBracket` → `CylinderFourier.latticeNorm_le_mixedBracket`;
  `sqrt_etaFreqSq_le_mixedBracket` → `CylinderFourier.norm_le_mixedBracket`;
  `mixedBracket`/`mixedFreqSq` unfolding → `CylinderFourier.mixedBracket_eq_sqrt_sum`.
- The integrand `echoScalarG` is variable-neutral in the abstract reals
  `ratioAmp, kj, ℓj, A` (representation choice R-M007.1), letting the column
  chain reuse the crux for the transposed sum without re-proving it, and
  letting `lam P` stay concrete (Region M needs `lam_sub_ge_timegap_quarter`,
  R-M007.2).
- The numeric constants checked against the pinned M007.a prose match exactly
  what is proved: `hs1 : s ≤ 1`, `ha' : a < (3s−1)/2`, `hσ' : σ ≤ (202/100)κ`,
  `hratio : ratioAmp ≤ 100/99` all agree between the prose sketch and
  `scalar_echo_bound`'s actual binder list.
- This is a **verbatim port** of
  `PDE/HarmonicAnalysis/EchoResonanceSum/ScalarEcho.lean` at TestProject tag
  `phase4-echo-split` (`fb9f5ff`): statements and proofs verbatim modulo the
  `η` re-typing above.

## Deferred tasks

- None. Mechanical split only — no `sorry`/`admit`/`axiom`, no statement or
  proof text altered from the original monolith (aside from the `η`
  re-typing noted above, confined to the M006 block).
