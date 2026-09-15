import LandauDamping.Limit.DampingLipschitz

/-!
# `thm:P15-damping`, mode-wise: the Gevrey rate the `⟨t⟩^{-2b/3}` bound is the shadow of

`Limit.damping` states a rate that is **uniform in the mode `k`**, namely `⟨t⟩^{-2b/3}`. That rate
is not what the inputs carry. The quantity the bootstrap actually propagates in time is the
*streaming* density norm

    ‖A(t)ρ̂(t)‖_{ℓ²_k} ,   A(t;k) = ⟨k, tk⟩^σ · e^{λ(t)⟨k, tk⟩^s} ,

whose weight at a fixed nonzero `k` grows like `e^{λ⟨k,tk⟩^s}` — Gevrey-class growth in `t`, since
`⟨k, tk⟩ ≍ t|k|`. `Limit.bareDensityHNorm_le_streamDensityNorm` discards all of it in one step, by
bounding `⟨k⟩^q ≤ A(t;k)`, because a `k`-uniform statement can keep no more. This module keeps it,
at each fixed `k ≠ 0`.

## The statement, and why it is not vacuous

`damping_modewise` says: for `k ≠ 0` and `t ≥ 0`,

    ⟨k⟩^q‖ρ̂(t,k)‖ ≤ C · ε₀ · ⟨t⟩^{-2b/3} · ⟨k,tk⟩^{-2σ/3} · e^{-(2/3)λ_∞⟨k,tk⟩^s} · ⟨k⟩^{2q/3} .

The exponential factor is **genuine decay and not decoration**: `λ_∞` is a positive constant of the
parameter hierarchy (`lamInf_pos`), fixed once and for all, and `⟨k,tk⟩ ≥ 1` with `s > 0`. A reader
who does not know `λ_∞ > 0` cannot tell this statement from a vacuous one, which is why it is said
here. The residual `⟨k⟩^{2q/3}` on the right is `k`-dependent but `t`-independent, and is bounded
by the whole `⟨k,tk⟩^{-2σ/3}` factor for `q` in the admissible range at any fixed `t`; it is the
price of stating the estimate at the `H^q`-weighted mode rather than at the bare one.

`damping_modewise_uniform_le` drops the two Gevrey factors, both of which are `≤ 1`, and exhibits
`⟨t⟩^{-2b/3}` as exactly what is left. It is a **companion** to `damping` and to
`damping_of_scatteringData`,
not a replacement: those bound the *summed* norm `‖ρ(t)‖_{H^q_x}` (plus the field), this bounds
each mode separately, and neither implies the other.

## Why the radius must be frozen at `λ_∞`

The mechanism is `FunctionSpaces.lipschitz_tail_decay_weighted`, and its weight must be
**nondecreasing** in `t`: the argument places a bump of width `∝ h(t)` to the *right* of `t` and
needs the weight there to be at least the weight at `t`. The genuine weight carries `λ(t)`, which
is strictly *decreasing* (`antitone_lam`), so it cannot be used. Freezing at the limiting value
`λ_∞ < λ(t)` (`lamInf_lt_lam`) restores monotonicity and is a real, disclosed loss — but it loses
nothing asymptotically, because `λ(t) → λ_∞` (`tendsto_lam_atTop`). This is the packet's one
substantive divergence and is recorded as such.

## Interval and regime

The forward half-line: every statement about `modeWeight`'s monotonicity is on `Set.Ici 0`, and
the rate is asserted for `t ≥ 0` and `k ≠ 0`. The two pointwise comparisons `streamModeInf_le_…`
and `modeWeight_mul_sq_le` happen to hold at every real time and are stated that way, because
`lamInf_lt_lam` and the bundle's `hstream` are ungated; only monotonicity needs `t ≥ 0`. The
puncture `k ≠ 0` enters in exactly one place — `lipschitz_partialDensityHNorm` is indexed by finite
subsets of the punctured lattice, matching `bareDensityHNorm` — and not through any estimate.

**No overclaim.** Nothing here makes `thm:P15-damping` unconditional. Every statement is for an
arbitrary `ScatteringData` bundle, whose only inhabitant today is `scatteringData_zero`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open PeriodicBox
open scoped ENNReal

variable {d : ℕ} {P : LDParameters d} {W : LatticeVec d → ℂ}
variable {C_W gamma : ℝ} {Nscat mrange qtr : ℕ} {KRho KEner eps0 CDuh : ℝ}

/-! ## The streaming symbol with the Gevrey radius frozen at `λ_∞` -/

/-- **The streaming symbol on the characteristic line, at the limiting Gevrey radius.**

    streamModeInf P k τ = ⟨k, τk⟩^σ · exp (λ_∞ ⟨k, τk⟩^s) .

This is `A(τ;k) = sobolevGevreyWeight P.sigma (lam P τ) P.s k (τ • k)` with `λ(τ)` replaced by its
limit `λ_∞`. The replacement is what makes the symbol *nondecreasing* in `τ ≥ 0`, which the
tail-decay argument requires and which `A` itself does not satisfy (`λ` is antitone). Defined for
every real `τ` and every `k`, including `k = 0` (where it is `exp λ_∞`). -/
noncomputable def streamModeInf (P : LDParameters d) (k : LatticeVec d) (τ : ℝ) : ℝ :=
  mixedBracket k (τ • latticeToEuclidean k) ^ P.sigma
    * Real.exp (P.lamInf * mixedBracket k (τ • latticeToEuclidean k) ^ P.s)

theorem streamModeInf_pos (P : LDParameters d) (k : LatticeVec d) (τ : ℝ) :
    0 < streamModeInf P k τ :=
  mul_pos (mixedBracket_rpow_pos _ _ _) (Real.exp_pos _)

theorem streamModeInf_nonneg (P : LDParameters d) (k : LatticeVec d) (τ : ℝ) :
    0 ≤ streamModeInf P k τ :=
  (streamModeInf_pos P k τ).le

/-- **The frozen symbol is below the genuine one**, at every real time:

    streamModeInf P k τ ≤ A(τ;k) = sobolevGevreyWeight P.sigma (lam P τ) P.s k (τ • k) .

The `⟨k,τk⟩^σ` factors agree and the exponentials compare because `λ_∞ < λ(τ)`
(`lamInf_lt_lam`, ungated in `τ`) and `⟨k,τk⟩^s ≥ 0`. This is the single inequality that lets the
whole mode-wise argument run against the bound the bundle actually carries. -/
theorem streamModeInf_le_sobolevGevreyWeight (P : LDParameters d) (k : LatticeVec d) (τ : ℝ) :
    streamModeInf P k τ
      ≤ sobolevGevreyWeight P.sigma (lam P τ) P.s k (τ • latticeToEuclidean k) := by
  rw [streamModeInf, sobolevGevreyWeight]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (mixedBracket_nonneg _ _) _)
  refine Real.exp_le_exp.mpr ?_
  exact mul_le_mul_of_nonneg_right (lamInf_lt_lam P τ).le
    (Real.rpow_nonneg (mixedBracket_nonneg _ _) _)

/-- **The mixed bracket is nondecreasing along the characteristic line**, on `[0,∞)`.

`⟨k, τk⟩ = √(1 + (1+τ²)|k|²)` by `CylinderFourier.mixedBracket_onLine_sq`, and `τ ↦ τ²` is
monotone on `[0,∞)`. Gated at `τ ≥ 0` and necessarily so: the function is *even* in `τ`, hence
decreasing on `(-∞,0]`. -/
theorem monotoneOn_mixedBracket_onLine (k : LatticeVec d) :
    MonotoneOn (fun τ : ℝ => mixedBracket k (τ • latticeToEuclidean k)) (Set.Ici 0) := by
  intro τ hτ τ' _ hle
  have hτ0 : (0 : ℝ) ≤ τ := hτ
  have h1 : mixedBracket k (τ • latticeToEuclidean k)
      = Real.sqrt (1 + (1 + τ ^ 2) * latticeNorm k ^ 2) := by
    rw [← mixedBracket_onLine_sq, Real.sqrt_sq (mixedBracket_nonneg _ _)]
  have h2 : mixedBracket k (τ' • latticeToEuclidean k)
      = Real.sqrt (1 + (1 + τ' ^ 2) * latticeNorm k ^ 2) := by
    rw [← mixedBracket_onLine_sq, Real.sqrt_sq (mixedBracket_nonneg _ _)]
  simp only [h1, h2]
  refine Real.sqrt_le_sqrt ?_
  have hsq : τ ^ 2 ≤ τ' ^ 2 := by nlinarith
  nlinarith [sq_nonneg (latticeNorm k)]

/-- The frozen symbol inherits the monotonicity of the bracket, on `[0,∞)`: a product of
`⟨k,τk⟩^σ` (monotone, `σ ≥ 0`) and `exp (λ_∞⟨k,τk⟩^s)` (monotone, `λ_∞ > 0` and `s > 0`). -/
theorem monotoneOn_streamModeInf (P : LDParameters d) (k : LatticeVec d) :
    MonotoneOn (streamModeInf P k) (Set.Ici 0) := by
  intro τ hτ τ' hτ' hle
  have hbr : mixedBracket k (τ • latticeToEuclidean k)
      ≤ mixedBracket k (τ' • latticeToEuclidean k) :=
    monotoneOn_mixedBracket_onLine k hτ hτ' hle
  have hsig : mixedBracket k (τ • latticeToEuclidean k) ^ P.sigma
      ≤ mixedBracket k (τ' • latticeToEuclidean k) ^ P.sigma :=
    Real.rpow_le_rpow (mixedBracket_nonneg _ _) hbr (sigma_nonneg P)
  have hs : mixedBracket k (τ • latticeToEuclidean k) ^ P.s
      ≤ mixedBracket k (τ' • latticeToEuclidean k) ^ P.s :=
    Real.rpow_le_rpow (mixedBracket_nonneg _ _) hbr (s_pos P).le
  have hexp : Real.exp (P.lamInf * mixedBracket k (τ • latticeToEuclidean k) ^ P.s)
      ≤ Real.exp (P.lamInf * mixedBracket k (τ' • latticeToEuclidean k) ^ P.s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (lamInf_pos P).le)
  rw [streamModeInf, streamModeInf]
  exact mul_le_mul hsig hexp (Real.exp_pos _).le
    (Real.rpow_nonneg (mixedBracket_nonneg _ _) _)

/-! ## The mode weight -/

/-- **The weight the mode-wise tail-decay argument is run against.**

    modeWeight P q k τ = ⟨τ⟩^{2b} · (streamModeInf P k τ / ⟨k⟩^q)² .

Its three `τ`-dependent factors — `⟨τ⟩^{2b}`, `⟨k,τk⟩^{2σ}`, `exp (2λ_∞⟨k,τk⟩^s)` — are exactly
the ones `rhoTail` propagates, with the Gevrey radius frozen; the `⟨k⟩^{-2q}` factor is
`τ`-independent and is there so that the weight multiplies the *`H^q`-weighted* mode
`⟨k⟩^q‖ρ̂(τ,k)‖` and not the bare one. Positive for every `q`, every `k` (including `k = 0`) and
every real `τ`. -/
noncomputable def modeWeight (P : LDParameters d) (q : ℝ) (k : LatticeVec d) (τ : ℝ) : ℝ :=
  jbr τ ^ (2 * P.b) * (streamModeInf P k τ / latticeBracket k ^ q) ^ 2

theorem latticeBracket_rpow_pos (q : ℝ) (k : LatticeVec d) : 0 < latticeBracket k ^ q :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)) _

theorem modeWeight_pos (P : LDParameters d) (q : ℝ) (k : LatticeVec d) (τ : ℝ) :
    0 < modeWeight P q k τ := by
  have h1 : (0 : ℝ) < jbr τ := jbr_pos τ
  have h2 : (0 : ℝ) < streamModeInf P k τ := streamModeInf_pos P k τ
  have h3 : (0 : ℝ) < latticeBracket k ^ q := latticeBracket_rpow_pos q k
  rw [modeWeight]
  positivity

/-- **The weight is nondecreasing on `[0,∞)`** — the hypothesis
`FunctionSpaces.lipschitz_tail_decay_weighted` cannot do without, and the reason the Gevrey radius
had to be frozen at `λ_∞`. A product of two nonnegative monotone factors: `⟨τ⟩^{2b}` (with
`b > 0`) and `(streamModeInf P k τ / ⟨k⟩^q)²`, whose denominator does not depend on `τ`. -/
theorem monotoneOn_modeWeight (P : LDParameters d) (q : ℝ) (k : LatticeVec d) :
    MonotoneOn (modeWeight P q k) (Set.Ici 0) := by
  intro τ hτ τ' hτ' hle
  have hτ0 : (0 : ℝ) ≤ τ := hτ
  have hb0 : (0 : ℝ) < P.b := by have := P.hb; linarith
  have hLq : (0 : ℝ) < latticeBracket k ^ q := latticeBracket_rpow_pos q k
  have hjbrle : jbr τ ≤ jbr τ' := by
    rw [jbr_real, jbr_real]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hjbr : jbr τ ^ (2 * P.b) ≤ jbr τ' ^ (2 * P.b) :=
    Real.rpow_le_rpow (jbr_pos τ).le hjbrle (by linarith)
  have hsm : streamModeInf P k τ ≤ streamModeInf P k τ' :=
    monotoneOn_streamModeInf P k hτ hτ' hle
  have hdiv : streamModeInf P k τ / latticeBracket k ^ q
      ≤ streamModeInf P k τ' / latticeBracket k ^ q := by gcongr
  have hsq : (streamModeInf P k τ / latticeBracket k ^ q) ^ 2
      ≤ (streamModeInf P k τ' / latticeBracket k ^ q) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (streamModeInf_nonneg P k τ) hLq.le) hdiv 2
  rw [modeWeight, modeWeight]
  exact mul_le_mul hjbr hsq (sq_nonneg _) (Real.rpow_nonneg (jbr_pos τ').le _)

/-- **The factored `-1/3` power of the weight.**

    modeWeight P q k t ^ (-1/3)
      = ⟨t⟩^{-2b/3} · ⟨k,tk⟩^{-2σ/3} · exp (-(2/3)λ_∞⟨k,tk⟩^s) · ⟨k⟩^{2q/3} .

Pure `rpow` algebra on four positive factors (`sympy`-verified residual `0`), done once here so
that `damping_modewise`'s conclusion can be read off. Holds at every real `t`; no monotonicity and
no parameter inequality is used. -/
theorem modeWeight_rpow_neg_third (P : LDParameters d) (q : ℝ) (k : LatticeVec d) (t : ℝ) :
    modeWeight P q k t ^ (-(1 : ℝ) / 3)
      = jbr t ^ (-2 * P.b / 3)
        * mixedBracket k (t • latticeToEuclidean k) ^ (-2 * P.sigma / 3)
        * Real.exp (-(2 / 3) * P.lamInf * mixedBracket k (t • latticeToEuclidean k) ^ P.s)
        * latticeBracket k ^ (2 * q / 3) := by
  have hX : (0 : ℝ) < jbr t := jbr_pos t
  have hB : (0 : ℝ) < mixedBracket k (t • latticeToEuclidean k) := mixedBracket_pos _ _
  have hL : (0 : ℝ) < latticeBracket k :=
    lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)
  have hexprpow : ∀ y z : ℝ, Real.exp y ^ z = Real.exp (y * z) := by
    intro y z
    rw [Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp]
  -- the weight, with every factor an `rpow` of a positive base
  have hfac : modeWeight P q k t
      = jbr t ^ (2 * P.b)
        * mixedBracket k (t • latticeToEuclidean k) ^ (2 * P.sigma)
        * Real.exp (2 * P.lamInf * mixedBracket k (t • latticeToEuclidean k) ^ P.s)
        * latticeBracket k ^ (-(2 * q)) := by
    have hBsq : (mixedBracket k (t • latticeToEuclidean k) ^ P.sigma) ^ 2
        = mixedBracket k (t • latticeToEuclidean k) ^ (2 * P.sigma) := by
      rw [← Real.rpow_natCast (mixedBracket k (t • latticeToEuclidean k) ^ P.sigma) 2,
        ← Real.rpow_mul hB.le]
      congr 1
      push_cast
      ring
    have hEsq : Real.exp (P.lamInf * mixedBracket k (t • latticeToEuclidean k) ^ P.s) ^ 2
        = Real.exp (2 * P.lamInf * mixedBracket k (t • latticeToEuclidean k) ^ P.s) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hLsq : (latticeBracket k ^ q) ^ 2 = latticeBracket k ^ (2 * q) := by
      rw [← Real.rpow_natCast (latticeBracket k ^ q) 2, ← Real.rpow_mul hL.le]
      congr 1
      push_cast
      ring
    have hLinv : latticeBracket k ^ (-(2 * q)) = (latticeBracket k ^ (2 * q))⁻¹ :=
      Real.rpow_neg hL.le _
    rw [modeWeight, streamModeInf, div_pow, mul_pow, hBsq, hEsq, hLsq, hLinv]
    ring
  have hXb : (0 : ℝ) < jbr t ^ (2 * P.b) := Real.rpow_pos_of_pos hX _
  have hBs : (0 : ℝ) < mixedBracket k (t • latticeToEuclidean k) ^ (2 * P.sigma) :=
    Real.rpow_pos_of_pos hB _
  have hLn : (0 : ℝ) < latticeBracket k ^ (-(2 * q)) := Real.rpow_pos_of_pos hL _
  rw [hfac, Real.mul_rpow (by positivity) hLn.le, Real.mul_rpow (by positivity)
    (Real.exp_pos _).le, Real.mul_rpow hXb.le hBs.le,
    ← Real.rpow_mul hX.le, ← Real.rpow_mul hB.le, ← Real.rpow_mul hL.le, hexprpow]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        ring
      · congr 1
        ring
    · congr 1
      ring
  · congr 1
    ring

/-! ## The weighted tail bound at a single mode -/

/-- **One term of a convergent nonnegative sum is below the sum** — the whole mathematical content
of the mode-wise refinement.

    modeWeight P q k τ · (⟨k⟩^q‖ρ̂(τ,k)‖)² ≤ ⟨τ⟩^{2b}·‖A(τ)ρ̂(τ)‖²_{ℓ²_k} .

The `⟨k⟩^{±q}` factors cancel, leaving `(streamModeInf P k τ·‖ρ̂(τ,k)‖)² ≤ (A(τ;k)·‖ρ̂(τ,k)‖)²` by
`streamModeInf_le_sobolevGevreyWeight`, and that single term is below the `tsum` that
`streamDensityNorm`'s radicand is, by the bundle's `hstream`. Holds at **every real `τ`**: neither
`lamInf_lt_lam` nor `hstream` is gated, and `k = 0` is allowed (the `tsum` runs over the full
lattice). -/
theorem modeWeight_mul_sq_le
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh) (q : ℝ)
    (k : LatticeVec d) (τ : ℝ) :
    modeWeight P q k τ * (latticeBracket k ^ q * ‖bareTrace (SD.f τ 0) τ k‖) ^ 2
      ≤ jbr τ ^ (2 * P.b) * streamDensityNorm P (SD.f τ 0) τ ^ 2 := by
  have hLq : (0 : ℝ) < latticeBracket k ^ q := latticeBracket_rpow_pos q k
  have hsm : (0 : ℝ) ≤ streamModeInf P k τ := streamModeInf_nonneg P k τ
  have hkey : modeWeight P q k τ * (latticeBracket k ^ q * ‖bareTrace (SD.f τ 0) τ k‖) ^ 2
      = jbr τ ^ (2 * P.b) * (streamModeInf P k τ * ‖bareTrace (SD.f τ 0) τ k‖) ^ 2 := by
    rw [modeWeight, div_pow, mul_pow, mul_pow]
    field_simp
  rw [hkey]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (jbr_pos τ).le _)
  have hstep : (streamModeInf P k τ * ‖bareTrace (SD.f τ 0) τ k‖) ^ 2
      ≤ (sobolevGevreyWeight P.sigma (lam P τ) P.s k (τ • latticeToEuclidean k)
          * ‖bareTrace (SD.f τ 0) τ k‖) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hsm (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (streamModeInf_le_sobolevGevreyWeight P k τ)
        (norm_nonneg _)) 2
  have hsq : streamDensityNorm P (SD.f τ 0) τ ^ 2
      = ∑' k' : LatticeVec d,
          (sobolevGevreyWeight P.sigma (lam P τ) P.s k' (τ • latticeToEuclidean k')
            * ‖bareTrace (SD.f τ 0) τ k'‖) ^ 2 := by
    rw [streamDensityNorm, Background.streamNormA,
      Real.sq_sqrt (tsum_nonneg fun k' => sq_nonneg _)]
  rw [hsq]
  exact le_trans hstep ((SD.hstream τ).le_tsum k fun j _ => sq_nonneg _)

/-- **`eq:P15-limit-bounds`' density half, read mode-wise.**

    ∫⁻_{(0,∞)} modeWeight P q k τ · (⟨k⟩^q‖ρ̂(τ,k)‖)² dτ ≤ (2K_ρε₀)² .

`lintegral_mono` against `modeWeight_mul_sq_le`, then the bundle's `rhoTail` at horizon `0`
verbatim.

**This is where the junk-freeness of `rhoTail` is spent.** `rhoTail` is stated in `ℝ≥0∞` precisely
so that it carries finiteness; at the real-valued `Rho_eps` the bound returns `0` on a
non-integrable family and this lemma would be vacuous. -/
theorem modeWeight_tail_le
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh) (q : ℝ)
    (k : LatticeVec d) :
    (∫⁻ τ in Set.Ioi (0 : ℝ), ENNReal.ofReal (modeWeight P q k τ
        * (latticeBracket k ^ q * ‖bareTrace (SD.f τ 0) τ k‖) ^ 2))
      ≤ ENNReal.ofReal ((2 * KRho * eps0) ^ 2) := by
  refine le_trans (lintegral_mono fun τ => ?_) (SD.rhoTail 0 le_rfl)
  exact ENNReal.ofReal_le_ofReal (modeWeight_mul_sq_le SD q k τ)

/-! ## The mode-wise rate -/

/-- **The constant of the mode-wise rate**, `(64·C₁·K_E·K_ρ²)^{1/3}`.

Exactly `dampConst`'s second factor: the mode-wise statement is about the density alone, so the
field's `1 + C_W·2^{γ_W/2}` is absent. -/
noncomputable def modeDampConst (d qsup : ℕ) (KRho KEner : ℝ) : ℝ :=
  (64 * currentSupConst d qsup * KEner * KRho ^ 2) ^ ((1 : ℝ) / 3)

theorem modeDampConst_nonneg (d qsup : ℕ) (KRho : ℝ) {KEner : ℝ} (hKEner : 0 ≤ KEner) :
    0 ≤ modeDampConst d qsup KRho KEner := by
  have h1 : (0 : ℝ) ≤ currentSupConst d qsup := currentSupConst_nonneg d qsup
  refine Real.rpow_nonneg ?_ _
  positivity

/-- **`thm:P15-damping`, mode-wise — the strong form.**

    ⟨k⟩^q‖ρ̂(t,k)‖
      ≤ (64C₁K_EK_ρ²)^{1/3}·ε₀ · ⟨t⟩^{-2b/3} · ⟨k,tk⟩^{-2σ/3}
          · exp(-(2/3)λ_∞⟨k,tk⟩^s) · ⟨k⟩^{2q/3}

for every `k ≠ 0` and every `t ≥ 0`, with **no summability hypothesis at all**: the statement is
about a single mode, so no `ℓ²_k` sum of the density appears and only the bundle's own `hstream`
(inside `modeWeight_mul_sq_le`) is consumed.

`FunctionSpaces.lipschitz_tail_decay_weighted'` at `h τ := ⟨k⟩^q‖ρ̂(τ,k)‖`, `w := modeWeight P q k`,
`A := 2K_ρε₀` and `M := 2C₁K_Eε₀`: `hlip` is `lipschitz_partialDensityHNorm` at the **singleton**
`S = {k}` (which is why that lemma is stated for an arbitrary finite mode set), `hint` is
`modeWeight_tail_le`, and the two weight hypotheses are `modeWeight_pos` and
`monotoneOn_modeWeight`. The conclusion's factored form is `modeWeight_rpow_neg_third` and the
constant identity is the one `Limit.damping` already performs.

**Divergence, disclosed.** The Gevrey radius is frozen at its limiting value `λ_∞` rather than
carried as `λ(t)`, because the weight must be nondecreasing in `t` for the tail-decay argument and
`λ(t)` is strictly decreasing; and the residual `⟨k⟩^{2q/3}` factor on the right is the cost of
stating the estimate at the `H^q`-weighted mode rather than at the bare one. Everything else is
exact: the rate is the honest cube root of the weight that `Ener_eps`/`Rho_eps` actually propagate.
`λ_∞ > 0` (`lamInf_pos`) is what makes the exponential factor genuine decay, and
`tendsto_lam_atTop` is why freezing loses nothing asymptotically. -/
theorem damping_modewise
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh) {q : ℝ}
    (hq : qAdmissible P q) {qsup : ℕ} (hqsup : d < 2 * qsup)
    (hqm : qsup + 1 ≤ mrange)
    (hdt0 : ∀ k : LatticeVec d, HasDerivWithinAt (fun s => bareTrace (SD.f s 0) s k)
      (SD.dtTrace 0 k) (Set.Ici (0 : ℝ)) 0)
    {k : LatticeVec d} (hk : k ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    latticeBracket k ^ q * ‖bareTrace (SD.f t 0) t k‖
      ≤ modeDampConst d qsup KRho KEner * eps0
          * jbr t ^ (-2 * P.b / 3)
          * mixedBracket k (t • latticeToEuclidean k) ^ (-2 * P.sigma / 3)
          * Real.exp (-(2 / 3) * P.lamInf * mixedBracket k (t • latticeToEuclidean k) ^ P.s)
          * latticeBracket k ^ (2 * q / 3) := by
  classical
  set M : ℝ := currentSupConst d qsup * (2 * KEner * eps0) with hMdef
  set A : ℝ := 2 * KRho * eps0 with hAdef
  set hf : ℝ → ℝ := fun τ => latticeBracket k ^ q * ‖bareTrace (SD.f τ 0) τ k‖ with hfdef
  have hnn : ∀ τ : ℝ, 0 ≤ hf τ := by
    intro τ
    rw [hfdef]
    exact mul_nonneg (Real.rpow_nonneg (latticeBracket_nonneg k) _) (norm_nonneg _)
  -- `hlip`, from the finite-mode-set Lipschitz bound at the singleton `{k}`
  have hsingleton : ∀ τ : ℝ,
      partialDensityHNorm q (SD.f τ 0) τ {⟨k, hk⟩} = hf τ := by
    intro τ
    rw [partialDensityHNorm, Finset.sum_singleton]
    exact Real.sqrt_sq (hnn τ)
  have hlip : ∀ τ τ' : ℝ, 0 ≤ τ → 0 ≤ τ' → |hf τ - hf τ'| ≤ M * |τ - τ'| := by
    intro τ τ' hτ hτ'
    have hstep := lipschitz_partialDensityHNorm SD hq hqsup hqm hdt0 {⟨k, hk⟩} hτ hτ'
    rw [hsingleton τ, hsingleton τ', ← hMdef] at hstep
    exact hstep
  -- `hint`, the mode-wise weighted tail bound
  have hint : (∫⁻ τ in Set.Ioi (0 : ℝ), ENNReal.ofReal (modeWeight P q k τ * hf τ ^ 2))
      ≤ ENNReal.ofReal (A ^ 2) := by
    rw [hAdef]
    exact modeWeight_tail_le SD q k
  -- the tail-decay lemma at the mode weight
  have hM0 : (0 : ℝ) ≤ M := by
    have h1 : (0 : ℝ) ≤ currentSupConst d qsup := currentSupConst_nonneg d qsup
    have h2 : (0 : ℝ) ≤ KEner := SD.hKEner
    have h3 : (0 : ℝ) ≤ eps0 := SD.heps0
    rw [hMdef]
    positivity
  have hdecay : hf t ≤ (8 * M * A ^ 2) ^ ((1 : ℝ) / 3) * modeWeight P q k t ^ (-(1 : ℝ) / 3) :=
    FunctionSpaces.lipschitz_tail_decay_weighted' hM0
      (fun τ _ => modeWeight_pos P q k τ)
      (fun τ τ' hτ hττ' => monotoneOn_modeWeight P q k (Set.mem_Ici.mpr hτ)
        (Set.mem_Ici.mpr (le_trans hτ hττ')) hττ')
      hnn hlip hint ht le_rfl (modeWeight_pos P q k t)
  -- the constant
  have hC1 : (0 : ℝ) ≤ 64 * currentSupConst d qsup * KEner * KRho ^ 2 := by
    have h1 : (0 : ℝ) ≤ currentSupConst d qsup := currentSupConst_nonneg d qsup
    have h2 : (0 : ℝ) ≤ KEner := SD.hKEner
    positivity
  have hconst : (8 * M * A ^ 2) ^ ((1 : ℝ) / 3) = modeDampConst d qsup KRho KEner * eps0 := by
    have h0 : (0 : ℝ) ≤ eps0 := SD.heps0
    have hprod : 8 * M * A ^ 2
        = (64 * currentSupConst d qsup * KEner * KRho ^ 2) * eps0 ^ 3 := by
      rw [hMdef, hAdef]; ring
    rw [hprod, Real.mul_rpow hC1 (by positivity), modeDampConst]
    congr 1
    rw [← Real.rpow_natCast eps0 3, ← Real.rpow_mul h0]
    norm_num
  rw [hconst, modeWeight_rpow_neg_third] at hdecay
  refine le_trans (le_of_eq ?_) (le_trans hdecay (le_of_eq ?_))
  · rw [hfdef]
  · ring

/-- **The uniform rate is what remains of the mode-wise rate after the Gevrey factors are dropped.**

    ⟨k⟩^q‖ρ̂(t,k)‖ ≤ (64C₁K_EK_ρ²)^{1/3}·ε₀·⟨t⟩^{-2b/3}·⟨k⟩^{2q/3}   for k ≠ 0, t ≥ 0 .

`damping_modewise` with `⟨k,tk⟩^{-2σ/3} ≤ 1` (`one_le_mixedBracket`, `sigma_nonneg`) and
`exp(-(2/3)λ_∞⟨k,tk⟩^s) ≤ 1` (`lamInf_pos`, `s_pos`).

This exists to make the strong/weak relation a **theorem rather than prose**: it exhibits
`⟨t⟩^{-2b/3}` as exactly the residue of the mode-wise rate. It is a *companion* to
`damping`/`damping_of_scatteringData`, not a replacement — those bound the summed
`‖ρ(t)‖_{H^q_x} + ‖E(t)‖_{H^{q+1}_x}`, this bounds each mode — and neither implies the other. -/
theorem damping_modewise_uniform_le
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh) {q : ℝ}
    (hq : qAdmissible P q) {qsup : ℕ} (hqsup : d < 2 * qsup)
    (hqm : qsup + 1 ≤ mrange)
    (hdt0 : ∀ k : LatticeVec d, HasDerivWithinAt (fun s => bareTrace (SD.f s 0) s k)
      (SD.dtTrace 0 k) (Set.Ici (0 : ℝ)) 0)
    {k : LatticeVec d} (hk : k ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    latticeBracket k ^ q * ‖bareTrace (SD.f t 0) t k‖
      ≤ modeDampConst d qsup KRho KEner * eps0 * jbr t ^ (-2 * P.b / 3)
          * latticeBracket k ^ (2 * q / 3) := by
  have hC0 : (0 : ℝ) ≤ modeDampConst d qsup KRho KEner :=
    modeDampConst_nonneg d qsup KRho SD.hKEner
  have he0 : (0 : ℝ) ≤ eps0 := SD.heps0
  have hjb : (0 : ℝ) < jbr t ^ (-2 * P.b / 3) := Real.rpow_pos_of_pos (jbr_pos t) _
  have hLq : (0 : ℝ) < latticeBracket k ^ (2 * q / 3) := latticeBracket_rpow_pos _ k
  have hbr : mixedBracket k (t • latticeToEuclidean k) ^ (-2 * P.sigma / 3) ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos (one_le_mixedBracket _ _) ?_
    have := sigma_nonneg P
    linarith
  have hexp : Real.exp (-(2 / 3) * P.lamInf
      * mixedBracket k (t • latticeToEuclidean k) ^ P.s) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have h1 : (0 : ℝ) < P.lamInf := lamInf_pos P
    have h2 : (0 : ℝ) < mixedBracket k (t • latticeToEuclidean k) ^ P.s :=
      Real.rpow_pos_of_pos (mixedBracket_pos _ _) _
    nlinarith
  have hbr0 : (0 : ℝ) ≤ mixedBracket k (t • latticeToEuclidean k) ^ (-2 * P.sigma / 3) :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hexp0 : (0 : ℝ) < Real.exp (-(2 / 3) * P.lamInf
      * mixedBracket k (t • latticeToEuclidean k) ^ P.s) := Real.exp_pos _
  have hbase : (0 : ℝ) ≤ modeDampConst d qsup KRho KEner * eps0 * jbr t ^ (-2 * P.b / 3) := by
    positivity
  calc latticeBracket k ^ q * ‖bareTrace (SD.f t 0) t k‖
      ≤ modeDampConst d qsup KRho KEner * eps0 * jbr t ^ (-2 * P.b / 3)
          * mixedBracket k (t • latticeToEuclidean k) ^ (-2 * P.sigma / 3)
          * Real.exp (-(2 / 3) * P.lamInf * mixedBracket k (t • latticeToEuclidean k) ^ P.s)
          * latticeBracket k ^ (2 * q / 3) := damping_modewise SD hq hqsup hqm hdt0 hk ht
    _ ≤ modeDampConst d qsup KRho KEner * eps0 * jbr t ^ (-2 * P.b / 3) * 1 * 1
          * latticeBracket k ^ (2 * q / 3) := by
        gcongr
    _ = modeDampConst d qsup KRho KEner * eps0 * jbr t ^ (-2 * P.b / 3)
          * latticeBracket k ^ (2 * q / 3) := by ring

end Limit

end LandauDamping
