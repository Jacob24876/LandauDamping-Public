import LandauDamping.RegularizedVP.Concrete.Continuity

/-!
# Joint continuity when **both** slots of the tame product move

`Concrete/Continuity.lean` proves `B3′` — `Continuous (uncurry NL_ε)` — for the shape the
linearized instance needs: `(t, x) ↦ 𝓕_ε[x](t) · g` with the second slot a **fixed** `g`, which
for `L₁` is the equilibrium datum `∇_v f⁰`. The quadratic instance needs the same statement for
`L₂`, where the second slot is `𝒟ₜ S_ε x = ∇_v S_ε x − t ∇_z S_ε x` and therefore moves with
both variables.

## Why this is one lemma and not a re-proof

The asymmetry recorded on the `Concrete/Continuity` page is the whole mathematics of the fixed-`g`
case: in `x` the estimate `A2` gives a Lipschitz bound **uniform in `t`**, while in `t` there is
no bound uniform in `x` and one has to run dominated convergence in `L²` at a *fixed* datum. None
of that changes here. What is added is only the bilinear bookkeeping needed to move the second
slot, and it is bought with the operator bound `A4` rather than with any new convergence:

    𝓕(x,t)·G(t,x) − 𝓕(x₀,t₀)·G(t₀,x₀)
      = 𝓕(x,t)·(G(t,x) − G(t₀,x₀))  +  (𝓕(x,t)·G(t₀,x₀) − 𝓕(x₀,t₀)·G(t₀,x₀)).

The second bracket is exactly the fixed-`g` statement at `g := G(t₀,x₀)`. The first is bounded by
`d · ‖𝓕(x,t)‖ · ‖G(t,x) − G(t₀,x₀)‖ ≤ d·C₁·‖L‖·‖x‖ · ‖G(t,x) − G(t₀,x₀)‖`, in which `A1`'s
constant is used only as a **local** bound — `‖x‖` is continuous, so it is bounded near `x₀` — and
the second factor tends to `0` because `G` is continuous. So `A1` is again used only through a
bound uniform in `t` at a bounded datum, never through a bound uniform in `x`, which does not
exist.

`0 ≤ C₁` has to be hypothesized here, where the fixed-`g` version could leave it free: that
version consumes `A1` only at the single point `x₀`, whereas the product bound above multiplies by
it. Both concrete suppliers (`FepsTotal_norm_le`, `FepsTotal_diff_norm_le`) produce `∃ C ≥ 0`, so
nothing is lost.

## What this does *not* assume about `G`

`G` is an arbitrary jointly continuous family. In particular it is **not** assumed affine in `t`,
even though the only intended instance `G t x = ∇_v S_ε x − t ∇_z S_ε x` is: the affineness is what
makes that instance continuous, and it is discharged where the instance is built rather than
carried as a hypothesis here. That keeps this lemma reusable for any later `𝒟ₜ`-like second slot.
-/

open MeasureTheory Geometry Filter Topology
open CylinderFourier PeriodicBox FieldTrace CoordSobolev
open scoped ENNReal NNReal

namespace RegularizedVP

variable {d M N : ℕ}

/-- **The product bound with the second slot displaced.**

`‖𝓕·b − 𝓕·b₀‖ ≤ d · ‖𝓕‖ · ‖b − b₀‖`, i.e. `A4` applied to the difference in the second slot.
Kept as a named step because the ambient `prodLowConcrete` is a `Finset.sum` of `Lp` classes and
the subtraction has to be pushed through it once. -/
theorem norm_prodLowConcrete_sub_right_le (a : PhaseSupW d N)
    (b b₀ : Fin d → Lp ℂ 2 (muXast d (M + 0))) :
    ‖prodLowConcrete d M N a b - prodLowConcrete d M N a b₀‖
      ≤ (d : ℝ) * ‖a‖ * ‖b - b₀‖ := by
  have hsub : prodLowConcrete d M N a b - prodLowConcrete d M N a b₀
      = prodLowConcrete d M N a (b - b₀) := by
    rw [prodLowConcrete_eq, prodLowConcrete_eq, prodLowConcrete_eq, ← map_sub]
  rw [hsub]
  exact norm_prodLowConcrete_le a (b - b₀)

/-- **`B3′` with both slots moving.**

`(t, x) ↦ 𝓕(x,t) · G(t,x)` is jointly continuous, given the fixed-slot hypotheses of
`continuous_prodLowConcrete_of_estimates` (`A1`, `A2`, pointwise `t`-continuity of the field along
the section) together with `0 ≤ C₁` and joint continuity of the second slot.

Regime: every `d`, `M`, `N`, all of `ℝ × X_*`. No time restriction — the hypotheses are stated on
all of `ℝ`, matching `FepsTotal`'s totality in `t`. -/
theorem continuous_prodLowConcrete_of_estimates_varying (d M N : ℕ)
    (FF : Xast d M → ℝ → PhaseSupW d N) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (L : Xast d M →L[ℂ] H_phys d)
    (hA1 : ∀ (x : Xast d M) (t : ℝ), ‖FF x t‖ ≤ C₁ * ‖L x‖)
    (hA2 : ∀ (x y : Xast d M) (t : ℝ), ‖FF x t - FF y t‖ ≤ C₂ * ‖L (x - y)‖)
    (hcont : ∀ (x : Xast d M) (j : Fin d) (p : ZV d),
      Continuous (fun t : ℝ => fieldAlongSection d N (FF x t) j p))
    (G : ℝ → Xast d M → (Fin d → Lp ℂ 2 (muXast d (M + 0))))
    (hG : Continuous (Function.uncurry G)) :
    Continuous (Function.uncurry fun (t : ℝ) (x : Xast d M) =>
      prodLowConcrete d M N (FF x t) (G t x)) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  -- The frozen-second-slot comparison map, continuous at `p₀` by the fixed-`g` theorem.
  set b₀ : Fin d → Lp ℂ 2 (muXast d (M + 0)) := G p₀.1 p₀.2 with hb₀
  set Ψ : ℝ × Xast d M → Lp ℂ 2 (muXast d M) :=
    fun p => prodLowConcrete d M N (FF p.2 p.1) (G p.1 p.2) with hΨ
  set Ψ₀ : ℝ × Xast d M → Lp ℂ 2 (muXast d M) :=
    fun p => prodLowConcrete d M N (FF p.2 p.1) b₀ with hΨ₀
  have hΨ₀cont : ContinuousAt Ψ₀ p₀ :=
    (continuous_prodLowConcrete_of_estimates d M N FF hC₂ L hA1 hA2 hcont b₀).continuousAt
  -- The displacement tends to `0`: `A4` times a locally bounded `‖x‖` times `‖G p − b₀‖ → 0`.
  have hdom : ∀ p : ℝ × Xast d M,
      ‖Ψ p - Ψ₀ p‖ ≤ ((d : ℝ) * C₁ * ‖L‖) * (‖p.2‖ * ‖G p.1 p.2 - b₀‖) := by
    intro p
    have h1 : ‖Ψ p - Ψ₀ p‖ ≤ (d : ℝ) * ‖FF p.2 p.1‖ * ‖G p.1 p.2 - b₀‖ := by
      rw [hΨ, hΨ₀]
      exact norm_prodLowConcrete_sub_right_le (FF p.2 p.1) (G p.1 p.2) b₀
    have h2 : ‖FF p.2 p.1‖ ≤ C₁ * (‖L‖ * ‖p.2‖) :=
      (hA1 p.2 p.1).trans (mul_le_mul_of_nonneg_left (L.le_opNorm p.2) hC₁)
    have h3 : (d : ℝ) * ‖FF p.2 p.1‖ ≤ (d : ℝ) * (C₁ * (‖L‖ * ‖p.2‖)) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)
    calc ‖Ψ p - Ψ₀ p‖ ≤ (d : ℝ) * ‖FF p.2 p.1‖ * ‖G p.1 p.2 - b₀‖ := h1
      _ ≤ ((d : ℝ) * (C₁ * (‖L‖ * ‖p.2‖))) * ‖G p.1 p.2 - b₀‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = ((d : ℝ) * C₁ * ‖L‖) * (‖p.2‖ * ‖G p.1 p.2 - b₀‖) := by ring
  have hgcont : ContinuousAt
      (fun p : ℝ × Xast d M => ((d : ℝ) * C₁ * ‖L‖) * (‖p.2‖ * ‖G p.1 p.2 - b₀‖)) p₀ := by
    have h1 : Continuous fun p : ℝ × Xast d M => ‖p.2‖ := continuous_snd.norm
    have h2 : Continuous fun p : ℝ × Xast d M => ‖G p.1 p.2 - b₀‖ :=
      (hG.sub continuous_const).norm
    exact ((continuous_const.mul (h1.mul h2))).continuousAt
  have hgzero : ((d : ℝ) * C₁ * ‖L‖) * (‖p₀.2‖ * ‖G p₀.1 p₀.2 - b₀‖) = 0 := by
    rw [hb₀]; simp
  have hdiff : Tendsto (fun p : ℝ × Xast d M => Ψ p - Ψ₀ p) (𝓝 p₀) (𝓝 0) := by
    refine squeeze_zero_norm hdom ?_
    have := hgcont.tendsto
    rwa [hgzero] at this
  -- Recombine: `Ψ = (Ψ − Ψ₀) + Ψ₀`.
  have hsum : Tendsto (fun p : ℝ × Xast d M => (Ψ p - Ψ₀ p) + Ψ₀ p) (𝓝 p₀)
      (𝓝 (0 + Ψ₀ p₀)) := hdiff.add hΨ₀cont.tendsto
  have hfun : (fun p : ℝ × Xast d M => (Ψ p - Ψ₀ p) + Ψ₀ p) = Ψ := by
    funext p; abel
  have hval : (0 : Lp ℂ 2 (muXast d M)) + Ψ₀ p₀ = Ψ p₀ := by
    rw [zero_add, hΨ, hΨ₀, hb₀]
  rw [hfun, hval] at hsum
  exact hsum

/-- **`B3′` for the quadratic instance's `L₂` slot**, at the concrete field functional.

`continuous_prodLowConcrete_of_estimates_varying` with `FF := FepsTotal`, whose three hypotheses
are the landed `FepsTotal_norm_le` (`A1`), `FepsTotal_diff_norm_le` (`A2`) and
`continuous_fieldAlongSection_FepsTotal`. The second slot is left arbitrary and jointly
continuous, so this is the shape any `𝒟ₜ S_ε`-style transport term consumes.

Regime: `ε > 0`, `0 ≤ T`, all of `ℝ × X_*`; the horizon `T` enters only through the constants,
since `FepsTotal` is total in `t`. -/
theorem continuous_prodLowConcrete_FepsTotal_varying (d M N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (physRep : Xast d M →L[ℂ] H_phys d)
    (G : ℝ → Xast d M → (Fin d → Lp ℂ 2 (muXast d (M + 0))))
    (hG : Continuous (Function.uncurry G)) :
    Continuous (Function.uncurry fun (t : ℝ) (x : Xast d M) =>
      prodLowConcrete d M N
        (FepsTotal d M N hε W hC_W hγW hW q hq hT physRep x t) (G t x)) := by
  obtain ⟨C₁, hC₁, hA1⟩ := FepsTotal_norm_le d M N hε W hC_W hγW hW q hq hT physRep
  obtain ⟨C₂, hC₂, hA2⟩ := FepsTotal_diff_norm_le d M N hε W hC_W hγW hW q hq hT physRep
  exact continuous_prodLowConcrete_of_estimates_varying d M N
    (fun x t => FepsTotal d M N hε W hC_W hγW hW q hq hT physRep x t)
    hC₁ hC₂ physRep hA1 hA2
    (fun x j p =>
      continuous_fieldAlongSection_FepsTotal d M N hε W hC_W hγW hW q hq hT physRep x j p)
    G hG

end RegularizedVP
