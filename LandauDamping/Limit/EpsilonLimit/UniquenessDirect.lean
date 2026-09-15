import LandauDamping.Limit.EpsilonLimit.JointRegularity.RhsLimit
import LandauDamping.Limit.CauchyRepair.UniqClass

/-!
# R9 — the `α = 0` difference right-hand side, bounded *linearly* in the difference's own size

`_formalization/r9_direct_field_bound.blueprint.md` rests on one correct observation:
`Limit.bareTrace b t k = b k (t·k)` is a **pointwise evaluation**, not an integral or a
moment sum, so the field of a coefficient field is controlled by whatever pointwise bound that
field satisfies — with no `IsVelocityMomentFamily`, no velocity-frequency Sobolev embedding and no
moment hierarchy anywhere.  `norm_bareFieldCoeff_le_of_gevrey` is that statement, already landed.

This module carries the observation all the way to the object R9 needs: the right-hand side of the
`α = 0` **difference** equation,

    unregDiffRhs W t b b' f⁰ 0
      = −𝓕[b₀−b'₀]·(∇_v f̂⁰)₀ − 𝓕[b₀−b'₀]·𝒟ₜb₀ − 𝓕[b'₀]·𝒟ₜ(b₀−b'₀) ,

bounded by a constant times `N`, where `N` is the Gevrey sup size of the difference `b₀ − b'₀`
*alone* (`norm_unregDiffRhs_zero_gevrey_le`).  Every existing bound on this expression in the
development runs through `xlowNorm` of the whole retained moment family — that is the refuted route
of `_formalization/r9_order0_uniqueness.blueprint.md`.  The bound here does not: its only inputs are
pointwise Gevrey bounds on `b₀`, on `b'₀` and on their difference, all three of which the `ε`-limit
supplies unconditionally (`EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon`).  The
`ε`-limit instance `EpsilonLimitEquationSetup.norm_unregDiffRhs_zero_limit_le` closes the section
with no analytic hypothesis beyond a Gevrey envelope for the competitor.

## The rate loss, and why R9 still does not close

The bound is linear in `N` — the property a Grönwall needs — but its **rate is strictly smaller
than the rate of its input**: `N` is measured at rate `λ`, the conclusion decays at
`rhsGevreyRate λ λ₀ = min(λ,λ₀)/4`.  That loss is not slack in the proof.  It is forced by the
third term, `𝓕[b'₀]·𝒟ₜ(b₀−b'₀)`, in which the streaming symbol `i(η − t·k)` — one velocity
derivative — falls on the *difference*: at the shifted point the symbol is of size
`⟨k−ℓ, η−t·ℓ⟩`, and the only thing available to absorb a first power of that bracket is a slice of
the difference's own Gevrey exponent, since the exponent at that point has already been spent
matching the outer weight.

**At equal rates the estimate is false**, so the loss is not slack in the proof.  Keep only the
summand at one fixed `ℓ₀ ≠ 0` and travel along `η = 0`, `|k| → ∞`: then `⟨k,0⟩ ∼ |k|` and
`⟨k−ℓ₀, −t·ℓ₀⟩ ∼ |k| − O(1)`, so for `s < 1` the two `s`-th powers differ by `o(1)` and the weight
ratio tends to `1`, while the streaming factor `‖η − t·k‖ = t|k|` diverges.  No constant makes the
equal-rate supremum finite.

Sharply: absorbing `x` against `e^{−δx^s}` costs `δ^{−1/s}`, so the estimate at output rate
`λ − δ` carries a constant `≍ δ^{−1/s}`.  Iterating a Grönwall `n` times
with the loss split evenly (`δ = λ/2n`) gives an `n`-th term

    M·(2n/λ)^{n/s}·(Ct)^n/n!  ≍  M·[C′·t·n^{1/s − 1}]^n ,

which diverges for every `t > 0` as soon as `s < 1`, and converges exactly at `s = 1` — the
classical Cauchy–Kovalevskaya threshold.  `LDParameters.hs`/`hsstar` force `P.s < 1` strictly, so
the Grönwall of `_formalization/r9_gevrey_gronwall.blueprint.md` Stage 2 cannot be run in this
scale.  Register entry `MATH-R9-gevrey-transport-loss`; the two terms that *do* close in a fixed
norm are the first two, whose field factor carries the difference and whose derivative falls on
data.

Nothing here is a workaround for the refuted `xlowNorm` route: no statement below mentions
`IsVelocityMomentFamily`, `xlowNorm`, `fiber_sup_le_moment_sum` or any velocity moment beyond
`α = 0`.

## Interval and regime

The closed horizon `t ∈ [0,T]`, every lattice mode, every velocity frequency; Gevrey order
`s ∈ (0,1]`, at the `ε`-limit `P.s ∈ (1/3,1)`.  The kernel obeys the source decay
`‖Ŵ(k)‖ ≤ C_W|k|^{−(1+γ)}` off the origin with `γ ≥ 1`, exactly as everywhere else in this tree.

## Source

`_formalization/r9_direct_field_bound.blueprint.md` Stages 1–2;
`_formalization/main_theorem_repairs_handoff.md#R9`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The quadratic shear bound, with the two slots decoupled

`norm_shearDot_dtMul_gevrey_le` (`JointRegularity/RhsDecay.lean`) bounds
`𝓕[b]·𝒟ₜb`, the same datum in both slots, which is all `eq:unreg-profile` at a single solution
needs.  The difference right-hand side pairs *different* data in the two slots — the difference in
one and a solution in the other — so the amplitude must be bilinear, `Ca·Cb` in place of `Ca²`.
The proofs below are the diagonal ones with that single change; the diagonal statement is their
instance at `Cb = Ca`, and re-pointing it as such is deferred (`DEBT-R9-quad-pair-twin`). -/

/-- The amplitude of the bilinear quadratic bound: `Ca` is the field slot's Gevrey constant and
`Cb` the streamed slot's. -/
def quadPairGevreyConst (d : ℕ) (C_W Ca Cb lam s T : ℝ) : ℝ :=
  (d : ℝ) * (C_W * (Ca * Cb)) * ((1 + T) * gevreyTailConst (lam / 4) s 1)
    * shearGevreyMass d lam s

theorem quadPairGevreyConst_nonneg (d : ℕ) {C_W Ca Cb lam s T : ℝ} (hCW0 : 0 ≤ C_W)
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hlam : 0 < lam) (hs0 : 0 < s) (hT : 0 ≤ T) :
    0 ≤ quadPairGevreyConst d C_W Ca Cb lam s T := by
  have hK : (0 : ℝ) < gevreyTailConst (lam / 4) s 1 :=
    gevreyTailConst_pos (by linarith) hs0 zero_le_one
  have hmass := shearGevreyMass_nonneg d lam s
  rw [quadPairGevreyConst]
  have h1 : (0 : ℝ) ≤ (d : ℝ) * (C_W * (Ca * Cb)) := by positivity
  have h2 : (0 : ℝ) ≤ (1 + T) * gevreyTailConst (lam / 4) s 1 := by
    have h1T : (0 : ℝ) ≤ 1 + T := by linarith
    exact mul_nonneg h1T hK.le
  exact mul_nonneg (mul_nonneg h1 h2) hmass

/-- **The bilinear quadratic term, termwise.**  Each summand of the `α = 0` shear sum splits into
an `(k,η)`-factor carrying Gevrey decay at rate `λ/4` and an `ℓ`-factor which is the summand of
`shearGevreyMass`.

The three inputs are `norm_bareFieldCoeff_le_of_gevrey` at the *field* datum `b`,
`norm_dtSymbol_le_shift` with `Nonlinear.dtSymbol_shift` for the streaming symbol (shear-invariant,
hence constant in `ℓ`), and the *streamed* datum `c`'s own Gevrey bound at the shifted point. -/
theorem norm_shearTerm_dtMul_pair_gevrey_le {W : LatticeVec d → ℂ}
    {C_W gamma Ca Cb lam s T t : ℝ}
    (hgam : 1 ≤ gamma) (hCW0 : 0 ≤ C_W)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    {b c : MixedCoeffField d d} (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hlam : 0 < lam) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hb : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖b m xi‖ ≤ Ca * Real.exp (-(lam * mixedBracket m xi ^ s)))
    (hc : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖c m xi‖ ≤ Cb * Real.exp (-(lam * mixedBracket m xi ^ s)))
    (ht : t ∈ Set.Icc (0 : ℝ) T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) (l : LatticeVec d) :
    ‖shearTerm t (bareFieldCoeff W b t) (dtMul t c) k eta l‖
      ≤ ((d : ℝ) * (C_W * (Ca * Cb)) * ((1 + T) * gevreyTailConst (lam / 4) s 1)
            * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)))
          * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))) := by
  have hT : (0 : ℝ) ≤ T := le_trans ht.1 ht.2
  have hK : (0 : ℝ) < gevreyTailConst (lam / 4) s 1 :=
    gevreyTailConst_pos (by linarith) hs0 zero_le_one
  have hsplit := exp_mul_exp_le_shear_split (d := d) hlam.le hs0 hs1 t k l eta
  have hshift := shift_mul_exp_le (d := d) hlam hs0 ht k eta
  have hfield := norm_bareFieldCoeff_le_of_gevrey (d := d) hgam hCW0 hW hCa hb t l
  have hterm : ∀ j : Fin d,
      ‖bareFieldCoeff W b t l j
          * dtMul t c j (k - l) (eta - t • latticeToEuclidean l)‖
        ≤ (C_W * Ca * Cb) * (((1 + T) * gevreyTailConst (lam / 4) s 1
              * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)))
            * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s)))) := by
    intro j
    have hdt : ‖dtMul t c j (k - l) (eta - t • latticeToEuclidean l)‖
        ≤ ‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
            * (Cb * Real.exp (-(lam
                * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s))) := by
      rw [dtMul_apply, Nonlinear.dtSymbol_shift, norm_mul]
      exact mul_le_mul (norm_dtSymbol_le_shift t k eta j)
        (hc (k - l) (eta - t • latticeToEuclidean l)) (norm_nonneg _) (norm_nonneg _)
    have hP1 : (0 : ℝ) ≤ C_W * Ca * (latticeNorm l
        * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s))) :=
      le_trans (norm_nonneg _) (hfield j)
    have hmul : ‖bareFieldCoeff W b t l j
          * dtMul t c j (k - l) (eta - t • latticeToEuclidean l)‖
        ≤ (C_W * Ca * (latticeNorm l
              * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s))))
            * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
              * (Cb * Real.exp (-(lam
                  * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s)))) := by
      rw [norm_mul]
      exact mul_le_mul (hfield j) hdt (norm_nonneg _) hP1
    refine hmul.trans ?_
    have hstep : (latticeNorm l
            * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s)))
          * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
            * Real.exp (-(lam
                * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s)))
        ≤ ((1 + T) * gevreyTailConst (lam / 4) s 1
              * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)))
            * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))) := by
      calc (latticeNorm l
              * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s)))
            * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
              * Real.exp (-(lam
                  * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s)))
          = latticeNorm l * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
              * (Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                * Real.exp (-(lam
                    * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s)))) := by ring
        _ ≤ latticeNorm l * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
              * (Real.exp (-(lam / 2 * mixedBracket k eta ^ s))
                * Real.exp (-(lam / 2 * latticeBracket l ^ s)))) := by
            gcongr
            exact latticeNorm_nonneg l
        _ = (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s)))
              * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
                * Real.exp (-(lam / 2 * mixedBracket k eta ^ s))) := by ring
        _ ≤ (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s)))
              * ((1 + T) * gevreyTailConst (lam / 4) s 1
                * Real.exp (-(lam / 4 * mixedBracket k eta ^ s))) := by
            refine mul_le_mul_of_nonneg_left hshift ?_
            exact mul_nonneg (latticeNorm_nonneg l) (Real.exp_pos _).le
        _ = ((1 + T) * gevreyTailConst (lam / 4) s 1
              * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)))
            * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))) := by ring
    have hCC : (0 : ℝ) ≤ C_W * Ca * Cb := by positivity
    calc (C_W * Ca * (latticeNorm l
            * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s))))
          * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
            * (Cb * Real.exp (-(lam
                * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s))))
        = (C_W * Ca * Cb) * ((latticeNorm l
              * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s)))
            * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
              * Real.exp (-(lam
                  * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s)))) := by ring
      _ ≤ (C_W * Ca * Cb) * (((1 + T) * gevreyTailConst (lam / 4) s 1
              * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)))
            * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s)))) :=
          mul_le_mul_of_nonneg_left hstep hCC
  calc ‖shearTerm t (bareFieldCoeff W b t) (dtMul t c) k eta l‖
      ≤ ∑ j : Fin d, ‖bareFieldCoeff W b t l j
          * dtMul t c j (k - l) (eta - t • latticeToEuclidean l)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, (C_W * Ca * Cb) * (((1 + T) * gevreyTailConst (lam / 4) s 1
            * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)))
          * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s)))) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ((d : ℝ) * (C_W * (Ca * Cb)) * ((1 + T) * gevreyTailConst (lam / 4) s 1)
            * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)))
          * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        ring

/-- **The bilinear quadratic term of `eq:unreg-profile` at `α = 0`, in the joint Gevrey class.**

    ‖(𝓕[b]·𝒟ₜc)(k,η)‖ ≤ quadPairGevreyConst·e^{−(λ/4)⟨k,η⟩^s}       on `t ∈ [0,T]`.

The `tsum` over internal modes is dominated termwise by `norm_shearTerm_dtMul_pair_gevrey_le`,
whose `ℓ`-factor sums to `shearGevreyMass`; the `(k,η)`-factor is a constant of the summation.

The amplitude is bilinear: it is linear in the field slot's constant `Ca` **and** linear in the
streamed slot's constant `Cb`.  That is the property the difference estimate below consumes twice,
once with the difference in each slot. -/
theorem norm_shearDot_dtMul_pair_gevrey_le {W : LatticeVec d → ℂ}
    {C_W gamma Ca Cb lam s T t : ℝ}
    (hgam : 1 ≤ gamma) (hCW0 : 0 ≤ C_W)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    {b c : MixedCoeffField d d} (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hlam : 0 < lam) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hb : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖b m xi‖ ≤ Ca * Real.exp (-(lam * mixedBracket m xi ^ s)))
    (hc : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖c m xi‖ ≤ Cb * Real.exp (-(lam * mixedBracket m xi ^ s)))
    (ht : t ∈ Set.Icc (0 : ℝ) T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖shearDot t (bareFieldCoeff W b t) (dtMul t c) k eta‖
      ≤ quadPairGevreyConst d C_W Ca Cb lam s T
          * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)) := by
  set A : ℝ := (d : ℝ) * (C_W * (Ca * Cb)) * ((1 + T) * gevreyTailConst (lam / 4) s 1)
      * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)) with hA
  have hmaj : ∀ l : LatticeVec d,
      ‖shearTerm t (bareFieldCoeff W b t) (dtMul t c) k eta l‖
        ≤ A * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))) := fun l =>
    norm_shearTerm_dtMul_pair_gevrey_le hgam hCW0 hW hCa hCb hlam hs0 hs1 hb hc ht k eta l
  have hbase : Summable (fun l : LatticeVec d =>
      latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))) :=
    summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow (d := d)
      (c := lam / 2) (s := s) (by linarith) hs0
  have hsumM : Summable (fun l : LatticeVec d =>
      A * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s)))) := hbase.mul_left A
  have hsumN : Summable (fun l : LatticeVec d =>
      ‖shearTerm t (bareFieldCoeff W b t) (dtMul t c) k eta l‖) :=
    Summable.of_nonneg_of_le (fun l => norm_nonneg _) hmaj hsumM
  calc ‖shearDot t (bareFieldCoeff W b t) (dtMul t c) k eta‖
      = ‖∑' l : LatticeVec d, shearTerm t (bareFieldCoeff W b t) (dtMul t c) k eta l‖ := rfl
    _ ≤ ∑' l : LatticeVec d, ‖shearTerm t (bareFieldCoeff W b t) (dtMul t c) k eta l‖ :=
        norm_tsum_le_tsum_norm hsumN
    _ ≤ ∑' l : LatticeVec d,
          A * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))) :=
        hsumN.tsum_le_tsum hmaj hsumM
    _ = A * shearGevreyMass d lam s := by rw [tsum_mul_left, shearGevreyMass]
    _ = quadPairGevreyConst d C_W Ca Cb lam s T
          * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)) := by
        rw [hA, quadPairGevreyConst]
        ring

/-! ## The `α = 0` difference right-hand side -/

/-- `unregDiffRhs`'s three terms at `α = 0`, with the two streaming brackets collapsed by
`dtMoment_zero` and the family subtraction evaluated.  No hypothesis: both sides are the same
`tsum`s. -/
theorem unregDiffRhs_zero_eq (W : LatticeVec d → ℂ) (t : ℝ)
    (b b' f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    unregDiffRhs W t b b' f0 0 k eta
      = -(shearDot t (bareFieldCoeff W (b 0 - b' 0) t) (gradVCoeff f0 0) k eta)
        - shearDot t (bareFieldCoeff W (b 0 - b' 0) t) (dtMul t (b 0)) k eta
        - shearDot t (bareFieldCoeff W (b' 0) t) (dtMul t (b 0 - b' 0)) k eta := by
  rw [unregDiffRhs_apply]
  simp only [dtMoment_zero, Pi.sub_apply]

/-- The amplitude of the `α = 0` difference bound.  `Ca` and `Cb` are the Gevrey constants of the
two solutions' zeroth coefficients and `N` that of their difference; **every summand is linear in
`N`**, which is what a Grönwall would consume. -/
def unregDiffZeroGevreyConst (d : ℕ) (C_W Ca Cb N C_f0 lam lam0 s T : ℝ) : ℝ :=
  bgGevreyConst d C_W N C_f0 lam lam0 s T
    + quadPairGevreyConst d C_W N Ca lam s T
    + quadPairGevreyConst d C_W Cb N lam s T

theorem unregDiffZeroGevreyConst_nonneg (d : ℕ) {C_W Ca Cb N C_f0 lam lam0 s T : ℝ}
    (hCW0 : 0 ≤ C_W) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hN : 0 ≤ N) (hCf0 : 0 ≤ C_f0)
    (hlam : 0 < lam) (hlam0 : 0 < lam0) (hs0 : 0 < s) (hT : 0 ≤ T) :
    0 ≤ unregDiffZeroGevreyConst d C_W Ca Cb N C_f0 lam lam0 s T := by
  have h1 := bgGevreyConst_nonneg d hCW0 hN hCf0 hlam hlam0 hs0 hT
  have h2 := quadPairGevreyConst_nonneg d (Ca := N) (Cb := Ca) hCW0 hN hCa hlam hs0 hT
  have h3 := quadPairGevreyConst_nonneg d (Ca := Cb) (Cb := N) hCW0 hCb hN hlam hs0 hT
  rw [unregDiffZeroGevreyConst]
  linarith

/-- **The `α = 0` difference right-hand side, bounded linearly in the difference's own Gevrey
size.**

    ‖unregDiffRhs W t b b' f⁰ 0 (k,η)‖ ≤ C(N)·e^{−(min(λ,λ₀)/4)·⟨k,η⟩^s} ,  `C(N)` linear in `N`,

for every `t ∈ [0,T]`, every lattice mode and every velocity frequency, where `N` is a Gevrey sup
bound at rate `λ` for the difference `b₀ − b'₀` alone.

This is the estimate both prior R9 attempts wanted and neither could state: the field factor is
handled by `norm_bareFieldCoeff_le_of_gevrey`, a **pointwise evaluation** of the datum at the
characteristic point `(ℓ, t·ℓ)`, so no velocity-moment family, no `xlowNorm` and no
velocity-frequency Sobolev embedding appears — and the whole bound is proportional to `N`, not to a
fixed a-priori constant.

**The rate is strictly smaller than the input rate**, and the module docstring records why that is
forced by the third term and why it blocks the Grönwall for `s < 1`
(`MATH-R9-gevrey-transport-loss`).  The statement is therefore an estimate, not a uniqueness
theorem, and it must not be read as one.

Faithfulness: exact, at `α = 0`. -/
theorem norm_unregDiffRhs_zero_gevrey_le {W : LatticeVec d → ℂ}
    {C_W gamma Ca Cb N C_f0 lam lam0 s T t : ℝ}
    (hgam : 1 ≤ gamma) (hCW0 : 0 ≤ C_W)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    {b b' f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hN : 0 ≤ N)
    (hlam : 0 < lam) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hb : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖b 0 m xi‖ ≤ Ca * Real.exp (-(lam * mixedBracket m xi ^ s)))
    (hb' : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖b' 0 m xi‖ ≤ Cb * Real.exp (-(lam * mixedBracket m xi ^ s)))
    (hdiff : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖b 0 m xi - b' 0 m xi‖ ≤ N * Real.exp (-(lam * mixedBracket m xi ^ s)))
    (hf0hom : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ xi : EuclideanSpace ℝ (Fin d), f0 alpha m xi = 0)
    (hlam0 : 0 < lam0)
    (hf0dec : ∀ xi : EuclideanSpace ℝ (Fin d), ‖f0 0 0 xi‖ ≤ C_f0 * Real.exp (-(lam0 * ‖xi‖)))
    (ht : t ∈ Set.Icc (0 : ℝ) T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖unregDiffRhs W t b b' f0 0 k eta‖
      ≤ unregDiffZeroGevreyConst d C_W Ca Cb N C_f0 lam lam0 s T
          * Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s)) := by
  have hT : (0 : ℝ) ≤ T := le_trans ht.1 ht.2
  have hCf0 : (0 : ℝ) ≤ C_f0 := by
    have h := hf0dec 0
    have hpos : (0 : ℝ) < Real.exp (-(lam0 * ‖(0 : EuclideanSpace ℝ (Fin d))‖)) := Real.exp_pos _
    nlinarith [norm_nonneg (f0 0 0 (0 : EuclideanSpace ℝ (Fin d)))]
  have hMB : (0 : ℝ) ≤ mixedBracket k eta ^ s :=
    (Real.rpow_pos_of_pos (mixedBracket_pos k eta) s).le
  -- the difference, read as a coefficient field
  have hdiff' : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖(b 0 - b' 0) m xi‖ ≤ N * Real.exp (-(lam * mixedBracket m xi ^ s)) := by
    intro m xi
    simpa using hdiff m xi
  -- the three terms
  have hbg := norm_shearDot_gradVCoeff_gevrey_le (d := d) hgam hCW0 hW hN hlam hs0 hs1 hdiff'
    hf0hom hlam0 hf0dec ht k eta
  have hq1 := norm_shearDot_dtMul_pair_gevrey_le (d := d) (b := b 0 - b' 0) (c := b 0)
    hgam hCW0 hW hN hCa hlam hs0 hs1 hdiff' hb ht k eta
  have hq2 := norm_shearDot_dtMul_pair_gevrey_le (d := d) (b := b' 0) (c := b 0 - b' 0)
    hgam hCW0 hW hCb hN hlam hs0 hs1 hb' hdiff' ht k eta
  have hbgC := bgGevreyConst_nonneg d hCW0 hN hCf0 hlam hlam0 hs0 hT
  have hq1C := quadPairGevreyConst_nonneg d (Ca := N) (Cb := Ca) hCW0 hN hCa hlam hs0 hT
  have hq2C := quadPairGevreyConst_nonneg d (Ca := Cb) (Cb := N) hCW0 hCb hN hlam hs0 hT
  -- relax the three rates to their common lower bound
  have hrelax : ∀ r : ℝ, rhsGevreyRate lam lam0 ≤ r →
      Real.exp (-(r * mixedBracket k eta ^ s))
        ≤ Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s)) := by
    intro r hr
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hr hMB
    linarith
  have hbg' : ‖shearDot t (bareFieldCoeff W (b 0 - b' 0) t) (gradVCoeff f0 0) k eta‖
      ≤ bgGevreyConst d C_W N C_f0 lam lam0 s T
          * Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s)) :=
    hbg.trans (mul_le_mul_of_nonneg_left
      (hrelax _ (rhsGevreyRate_le_bg hlam.le hlam0.le)) hbgC)
  have hq1' : ‖shearDot t (bareFieldCoeff W (b 0 - b' 0) t) (dtMul t (b 0)) k eta‖
      ≤ quadPairGevreyConst d C_W N Ca lam s T
          * Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s)) :=
    hq1.trans (mul_le_mul_of_nonneg_left
      (hrelax _ (rhsGevreyRate_le_quad lam lam0)) hq1C)
  have hq2' : ‖shearDot t (bareFieldCoeff W (b' 0) t) (dtMul t (b 0 - b' 0)) k eta‖
      ≤ quadPairGevreyConst d C_W Cb N lam s T
          * Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s)) :=
    hq2.trans (mul_le_mul_of_nonneg_left
      (hrelax _ (rhsGevreyRate_le_quad lam lam0)) hq2C)
  rw [unregDiffRhs_zero_eq]
  calc ‖-(shearDot t (bareFieldCoeff W (b 0 - b' 0) t) (gradVCoeff f0 0) k eta)
          - shearDot t (bareFieldCoeff W (b 0 - b' 0) t) (dtMul t (b 0)) k eta
          - shearDot t (bareFieldCoeff W (b' 0) t) (dtMul t (b 0 - b' 0)) k eta‖
      ≤ ‖-(shearDot t (bareFieldCoeff W (b 0 - b' 0) t) (gradVCoeff f0 0) k eta)
            - shearDot t (bareFieldCoeff W (b 0 - b' 0) t) (dtMul t (b 0)) k eta‖
          + ‖shearDot t (bareFieldCoeff W (b' 0) t) (dtMul t (b 0 - b' 0)) k eta‖ :=
        norm_sub_le _ _
    _ ≤ (‖-(shearDot t (bareFieldCoeff W (b 0 - b' 0) t) (gradVCoeff f0 0) k eta)‖
            + ‖shearDot t (bareFieldCoeff W (b 0 - b' 0) t) (dtMul t (b 0)) k eta‖)
          + ‖shearDot t (bareFieldCoeff W (b' 0) t) (dtMul t (b 0 - b' 0)) k eta‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
    _ = (‖shearDot t (bareFieldCoeff W (b 0 - b' 0) t) (gradVCoeff f0 0) k eta‖
            + ‖shearDot t (bareFieldCoeff W (b 0 - b' 0) t) (dtMul t (b 0)) k eta‖)
          + ‖shearDot t (bareFieldCoeff W (b' 0) t) (dtMul t (b 0 - b' 0)) k eta‖ := by
        rw [norm_neg]
    _ ≤ (bgGevreyConst d C_W N C_f0 lam lam0 s T
              * Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s))
            + quadPairGevreyConst d C_W N Ca lam s T
              * Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s)))
          + quadPairGevreyConst d C_W Cb N lam s T
              * Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s)) :=
        add_le_add (add_le_add hbg' hq1') hq2'
    _ = unregDiffZeroGevreyConst d C_W Ca Cb N C_f0 lam lam0 s T
          * Real.exp (-(rhsGevreyRate lam lam0 * mixedBracket k eta ^ s)) := by
        rw [unregDiffZeroGevreyConst]
        ring

/-! ## The `ε`-limit instance -/

/-- The amplitude of the `ε`-limit's `α = 0` difference bound, against a competitor with Gevrey
constant `Cb` and difference size `N`. -/
def limitDiffRhsConst {P : LDParameters d} (D : EpsilonLimitEquationSetup P) (Cb N : ℝ) : ℝ :=
  unregDiffZeroGevreyConst d D.toEpsilonLimitSetup.C_W
    (gevreySupConst d P 0 D.toEpsilonLimitSetup.M) Cb N D.equil.C_f0
    (lam P D.toEpsilonLimitSetup.T) D.equil.lam0 P.s D.toEpsilonLimitSetup.T

/-- **The blueprint's Checkpoint 1 and 2-item-3, at the landed `ε`-limit.**

    ‖unregDiffRhs W t â₀^∞(t) c f̂⁰ 0 (k,η)‖ ≤ C(N)·e^{−λ′⟨k,η⟩^{P.s}} ,   `C(N)` linear in `N`,

where `c` is any competing `α = 0` representative obeying a Gevrey envelope at the horizon rate and
`N` bounds the Gevrey size of `â₀^∞(t) − c`.  The setup's own side is discharged from the
horizon-uniform decay `EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon`, so the only
hypotheses are the two about the competitor.

Concretely: the difference equation's right-hand side is controlled by the difference alone, with
**no `IsVelocityMomentFamily`, no `S3RegX`, no `xlowNorm` bound and no conjugate symmetry** — the
four facts `_formalization/r9_order0_uniqueness.blueprint.md`'s outcome section records as
unavailable at the `ε`-limit.  What it does not do is close the Grönwall: the output rate
`limitRhsRate D` is strictly below the input rate `lam P T`, and the module docstring records why
that loss is forced and fatal at `P.s < 1`.

Faithfulness: exact, at `α = 0` and on the closed horizon. -/
theorem EpsilonLimitEquationSetup.norm_unregDiffRhs_zero_limit_le {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T)
    {c : MixedCoeffField d d} {Cb N : ℝ} (hCb : 0 ≤ Cb) (hN : 0 ≤ N)
    (hc : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖c m xi‖ ≤ Cb * Real.exp (-(lam P D.toEpsilonLimitSetup.T * mixedBracket m xi ^ P.s)))
    (hdiff : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖D.toEpsilonLimitSetup.limitCoeffRep t m xi - c m xi‖
        ≤ N * Real.exp (-(lam P D.toEpsilonLimitSetup.T * mixedBracket m xi ^ P.s)))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖unregDiffRhs D.toEpsilonLimitSetup.W t
        (fun _ => D.toEpsilonLimitSetup.limitCoeffRep t) (fun _ => c)
        D.toEpsilonLimitSetup.f0 0 k eta‖
      ≤ limitDiffRhsConst D Cb N
          * Real.exp (-(limitRhsRate D * mixedBracket k eta ^ P.s)) := by
  have hC := D.toEpsilonLimitSetup.C 1 one_pos
  exact norm_unregDiffRhs_zero_gevrey_le hC.hgam hC.hCW.le hC.hW
    (gevreySupConst_nonneg d P hC.hq 0 D.toEpsilonLimitSetup.M_nonneg) hCb hN
    (lam_pos P D.toEpsilonLimitSetup.T) (s_pos P) (s_le_one P)
    (fun m xi => D.toEpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon ht m xi)
    (fun m xi => hc m xi) (fun m xi => hdiff m xi)
    (fun alpha m hm xi => D.toEpsilonLimitSetup.f0_eq_zero_of_ne alpha hm xi)
    D.equil.hlam0 D.norm_f0_zeroMode_exp_le ht k eta

end

end Limit

end LandauDamping
