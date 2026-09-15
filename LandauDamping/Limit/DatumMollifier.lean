import LandauDamping.Gevrey.InitialBounds
import LandauDamping.Gevrey.SmallDataAt
import LandauDamping.Limit.Existence.Gevrey.Envelope

/-!
# R2 Stage 1 — the mollified initial datum, and the two norms it moves

`_formalization/r2_datum_mollification.blueprint.md`, Stage 1. The public datum of `thm:MV`
(`cleanLD.tex:124-125`) is measured at the Gevrey exponent **`s`**; the landed construction wants
its datum at **`s★ > s`** (`Limit.GevData.hingev`, `Limit.InitialClass`). This file builds the
`δ`-family that is supposed to bridge the two, and proves the two facts Stage 1 owes.

## The mollifier is the landed `S_ε`, applied to the datum

No new multiplier is introduced. `FieldTrace.Seps δ` is multiplication by the Gaussian symbol
`σ_δ(k,η) = e^{-δ²⟨k,η⟩²}` (`FieldTrace.sepsSymbol`), and that is already the right shape: it is a
contraction (`|σ_δ| ≤ 1`, so it cannot *increase* any weighted norm) and it beats every Gevrey
weight of exponent `≤ 1` (so it manufactures the `s★` envelope). `Limit.mollifyDatum` is `Seps δ`
applied moment-by-moment to a datum family, at a `δ` that has nothing to do with the `ε` that
regularizes the equation.

## The two Stage-1 facts

* **Item 1** (`gevBound_sstar_mollifyDatum`): for every `δ > 0` the mollified datum carries
  `GevData.hingev`'s shape, `GevBound P.lam1 P.sstar (mollifyGevConst P.lam1 δ Gin)`, with the
  explicit finite constant `Gin · e^{λ₁²/(4δ²)}` — which blows up as `δ → 0`, as expected.
* **Item 2** (`weightedCoeffSq_Seps_le` and its corollaries): mollifying does **not** increase the
  weighted `L²` norm, at **every** weight, with constant `1` and no hypothesis on `δ`; and it is
  monotone in `δ` (`weightedCoeffSq_Seps_antitone`). The weight-agnostic form is deliberate: it
  covers both the source's exponent-`s` functional (`datumGevreySSum`) and the functional the
  landed construction actually spends (`gevreyNormSharp`, inside `SmallData`).

## What Stage 1 measured about Stage 2 — read before continuing the route

**As written on 2026-09-03 this section said the obstruction was the exponent. It is not, any
more.** `gevreyNormSharp` (and with it `SmallData`) was retyped to `P.s` on 2026-09-04
(`Gevrey/InitialBounds.lean`, `MATH-MAIN-same-exponent`), so the headline's quantitative datum input
`SmallData P (fun α => mixedCoeffUncurry (f_in α)) eps0` is now measured at the weight
`⟨k,η⟩^{σ+b+5} e^{λ₁⟨k,η⟩^{s}}` — at the source's own exponent.

What survives is a *narrower* gap, and it is still a gap: the source's displayed `ε`
(`datumGevreySSum`) carries **no Sobolev factor**, and `gevreyNormSharp` carries `⟨k,η⟩^{σ+b+5}`.
`datumGevreyS_le_gevreyNormSharp` records the comparison that does exist, and it still runs the
**wrong way** — the source's norm is *dominated by*, not dominating, the one `SmallData` measures.
Mollification cannot repair that either: `weightedCoeffSq_Seps_le` bounds the mollified quantity by
the *unmollified* one, so it manufactures no missing polynomial decay, exactly as it manufactured no
missing exponent. See the report attached to `MATH-MAIN-same-exponent`.

## 2026-09-04: the datum-threshold gap was closed **without** this file, and here is why

R2 Stage A (`_formalization/r2_real_blueprint.blueprint.md`) went looking for the mollified datum to
supply `Limit.InitialClass`'s `s★`-typed fields to `Density.Nb_Hin_le`, whose `SmallData` input had
just been retyped to `P.s`. It cannot, and the reason is sharper than the norm-direction obstruction
recorded above.

Read `Density.Nb_Hin_le`'s use of item 11b (`FieldTrace.tsum_fiber_sup_le`): the fields it consumes
are `hvelin`, `hregin` and `hL2in` — **no `GevBound`-shaped field at all**, so
`gevBound_sstar_mollifyDatum` above supplies nothing that consumer needs. Of the three, `hvelin`,
`hL2in` and (one step earlier, for item 12) `hbddin` do transfer to `S_δ c` for free, by
`norm_Seps_le_self`. `hregin` does not: `FieldTrace.S3RegX q g` is `ContDiff ℝ ∞ g` together with
`Integrable` and `MemLp 2` of **every iterated coordinate derivative** of order `≤ q`, and
multiplying `g` by the Gaussian symbol `σ_δ` — or by any weight ratio — changes those conditions
through Leibniz. Bounding `∂^γ σ_δ` for `|γ| ≤ q` is a Faà-di-Bruno development, not a free
domination, in either direction. So no multiplier of this shape can manufacture the regularity half
of the initial class.

What actually closed the gap is the opposite move, and it needs no mollifier and no constant: the
whole `N_b[H^in]` chain was retyped to `P.s` (`Gevrey/Density/Initial.lean`,
`Gevrey/Density/InitialNb.lean`), which is *strictly stronger* at item 13 and free at items 11b/12,
and only `InitialClass.hregin` moved with it — a hypothesis **weakening**, since
`W_{·,λ₁,s} ≤ W_{·,λ₁,s★}`. `hL2in`/`hbddin` followed later the same day (R2 Stage C), at no cost:
`Nb_Hin_le` was already weakening both to `P.s` on entry. The only datum-side field still at `s★`
is `Limit.GevData.hingev`, and it is not `InitialClass`'s: it is the *mode-uniform* envelope that
seeds the solution carrier, whose whole chain (`Limit/Existence/Gevrey/`) is stated at `P.sstar`.

Nothing in this file is retracted: every statement below is true and `weightedCoeffSq_Seps_le` /
`smallData_mollifyDatum` remain the datum-side half of any regularize-construct-limit argument. They
are simply not what the `Nb_Hin_le` break needed. See `MATH-MAIN-same-exponent`.

## Interval and regime

Every `d ≥ 1`, every `δ > 0` for item 1 (item 2 needs no sign condition on `δ` at all), every
lattice mode and velocity frequency, no time and no field. `mollifyGevConst` is finite for every
`δ ≠ 0` and unbounded as `δ → 0`.

## Source

`cleanLD.tex` `thm:MV` (`:105-125`) for the datum functional;
`_formalization/r2_datum_mollification.blueprint.md` Stage 1 for the two items. No source label is
claimed: the mollified family is a device of this route, not an object of the paper.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The mollified datum -/

/-- **The mollified datum family** `f_in^δ := S_δ f_in`, moment by moment.

`FieldTrace.Seps δ` is multiplication by the Gaussian symbol `e^{-δ²⟨k,η⟩²}`. The parameter `δ` is
the datum's own regularization scale and is unrelated to the `ε` carried by the regularized profile
equation; the two never meet in this file. -/
def mollifyDatum (δ : ℝ) (f_in : (Fin d → ℕ) → MixedCoeffField d d) :
    (Fin d → ℕ) → MixedCoeffField d d :=
  fun α => Seps δ (f_in α)

@[simp]
theorem mollifyDatum_apply (δ : ℝ) (f_in : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    mollifyDatum δ f_in α k η = (sepsSymbol δ k η : ℂ) * f_in α k η :=
  rfl

/-- The pointwise modulus of `S_δ c` is `σ_δ` times that of `c`. The one unfolding every bound
below starts from. -/
theorem norm_Seps_eq (δ : ℝ) (c : MixedCoeffField d d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖Seps δ c k η‖ = sepsSymbol δ k η * ‖c k η‖ := by
  rw [Seps_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sepsSymbol_nonneg δ k η)]

/-- `S_δ` is a pointwise contraction: `|σ_δ| ≤ 1`. No hypothesis on `δ`. -/
theorem norm_Seps_le_self (δ : ℝ) (c : MixedCoeffField d d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) : ‖Seps δ c k η‖ ≤ ‖c k η‖ := by
  rw [norm_Seps_eq]
  nlinarith [sepsSymbol_le_one δ k η, sepsSymbol_nonneg δ k η, norm_nonneg (c k η)]

/-! ## Item 1 — the manufactured `s★` envelope -/

/-- **The `δ`-dependent envelope constant** `G · e^{λ²/(4δ²)}`.

`λ²/(4δ²)` is the exact maximum over `r ∈ ℝ` of `λ r - δ² r²`, so the constant is the sharp one for
the route taken in `exp_rpow_mul_sepsSymbol_le` (which first spends `⟨k,η⟩^{s★} ≤ ⟨k,η⟩`). It is
finite for every `δ ≠ 0` and unbounded as `δ → 0`; the blueprint's premise is that this constant is
never spent quantitatively. -/
def mollifyGevConst (lam δ G : ℝ) : ℝ :=
  G * Real.exp (lam ^ 2 / (4 * δ ^ 2))

theorem mollifyGevConst_nonneg {lam δ G : ℝ} (hG : 0 ≤ G) : 0 ≤ mollifyGevConst lam δ G :=
  mul_nonneg hG (Real.exp_pos _).le

theorem mollifyGevConst_pos {lam δ G : ℝ} (hG : 0 < G) : 0 < mollifyGevConst lam δ G :=
  mul_pos hG (Real.exp_pos _)

/-- **The Gaussian beats every Gevrey weight of exponent at most `1`**, with the sharp constant:

    e^{λ⟨k,η⟩^{p}} · σ_δ(k,η) ≤ e^{λ²/(4δ²)}   for  0 ≤ λ,  0 ≤ p ≤ 1,  δ ≠ 0 .

Two steps and no analysis: `⟨k,η⟩ ≥ 1` and `p ≤ 1` give `⟨k,η⟩^p ≤ ⟨k,η⟩`
(`CylinderFourier.one_le_mixedBracket`), and then `λ r - δ² r² ≤ λ²/(4δ²)` is
`(2δ²r - λ)² ≥ 0` divided by `4δ²`.

This is where the exponent hypothesis `P.sstar ≤ 1` (`LDParameters.hsstar`) is spent — the bound is
false for `p > 2`, and at `p = 2` it needs `λ < δ²`. -/
theorem exp_rpow_mul_sepsSymbol_le {lam p δ : ℝ} (hlam : 0 ≤ lam) (hδ : δ ≠ 0) (hp1 : p ≤ 1)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    Real.exp (lam * mixedBracket k η ^ p) * sepsSymbol δ k η
      ≤ Real.exp (lam ^ 2 / (4 * δ ^ 2)) := by
  set r : ℝ := mixedBracket k η with hr
  have hr1 : (1 : ℝ) ≤ r := one_le_mixedBracket k η
  have hrp : r ^ p ≤ r := by
    calc r ^ p ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 hp1
      _ = r := Real.rpow_one r
  have hd2 : (0 : ℝ) < 4 * δ ^ 2 := by positivity
  have hquad : lam * r - δ ^ 2 * r ^ 2 ≤ lam ^ 2 / (4 * δ ^ 2) := by
    rw [le_div_iff₀ hd2]
    nlinarith [sq_nonneg (2 * δ ^ 2 * r - lam)]
  have hstep : lam * r ^ p - δ ^ 2 * r ^ 2 ≤ lam ^ 2 / (4 * δ ^ 2) := by
    have : lam * r ^ p ≤ lam * r := by nlinarith
    linarith
  rw [sepsSymbol_def, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hneg : -(δ ^ 2) * r ^ 2 = -(δ ^ 2 * r ^ 2) := by ring
  rw [hneg]
  linarith

/-- **Item 1, at one coefficient field.** A *bare sup bound* on `c` is already enough: for every
`δ ≠ 0` the mollified field carries a Gevrey envelope at the **larger** exponent `p ≤ 1` and the
same radius, with the explicit finite constant `mollifyGevConst lam δ G`.

Only `‖c‖ ≤ G` is used, not any Gevrey decay of `c` — the Gaussian supplies the whole envelope.
Regime: every `λ ≥ 0`, every `p ≤ 1`, every `δ ≠ 0`. -/
theorem gevBound_Seps_of_norm_le {lam p δ G : ℝ} (hlam : 0 ≤ lam) (hδ : δ ≠ 0) (hp1 : p ≤ 1)
    {c : MixedCoeffField d d} (hc : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖c k η‖ ≤ G) :
    GevBound lam p (mollifyGevConst lam δ G) (Seps δ c) := by
  have hG : 0 ≤ G := le_trans (norm_nonneg _) (hc 0 0)
  intro k η
  have hsym : Real.exp (lam * mixedBracket k η ^ p) * sepsSymbol δ k η
      ≤ Real.exp (lam ^ 2 / (4 * δ ^ 2)) := exp_rpow_mul_sepsSymbol_le hlam hδ hp1 k η
  have hpos : (0 : ℝ) ≤ Real.exp (lam * mixedBracket k η ^ p) * sepsSymbol δ k η :=
    mul_nonneg (Real.exp_pos _).le (sepsSymbol_nonneg δ k η)
  calc Real.exp (lam * mixedBracket k η ^ p) * ‖Seps δ c k η‖
      = (Real.exp (lam * mixedBracket k η ^ p) * sepsSymbol δ k η) * ‖c k η‖ := by
        rw [norm_Seps_eq]; ring
    _ ≤ Real.exp (lam ^ 2 / (4 * δ ^ 2)) * G := by
        exact mul_le_mul hsym (hc k η) (norm_nonneg _) (Real.exp_pos _).le
    _ = mollifyGevConst lam δ G := by rw [mollifyGevConst]; ring

/-- **Item 1, at the datum family: `GevData.hingev`'s shape for `f_in^δ`.**

From the *public* datum envelope — Gevrey at the source's own exponent `P.s` and radius `λ₁` — the
mollified family carries the envelope the construction asks for, at `P.sstar` and the same radius,
with the finite constant `Gin · e^{λ₁²/(4δ²)}`.

The constant depends on `δ` and blows up as `δ → 0`. That is the intended shape (blueprint
"possibly blowing up as `δ→0`"); what the route needs is that it is *finite* for each `δ > 0`, and
it is.

Faithfulness: exact for what it states (a property of a constructed family; no source label). -/
theorem gevBound_sstar_mollifyDatum {P : LDParameters d} {Gin δ : ℝ} (hδ : δ ≠ 0)
    {f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (hin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), GevBound P.lam1 P.s Gin (f_in α)) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      GevBound P.lam1 P.sstar (mollifyGevConst P.lam1 δ Gin) (mollifyDatum δ f_in α) := by
  have hlam1 : (0 : ℝ) ≤ P.lam1 := by
    have := P.hlam2; have := P.hlam2inf; have := P.hlaminf1; linarith
  intro α hα
  exact gevBound_Seps_of_norm_le hlam1 hδ P.hsstar
    (fun k η => (hin α hα).norm_le hlam1 k η)

/-! ## Item 2 — mollifying never increases a weighted norm -/

/-- **Item 2, the master form: `S_δ` is a contraction at every weight**, with constant `1` and no
hypothesis on `δ`.

Weight-agnostic on purpose. Every functional in this project that measures the datum —
`gevreyNormSharp` (what `SmallData` spends, at exponent `s★`), `datumGevreyS` (the
source's own, at exponent `s`), `Limit.sobolevNormQ` — is `√((weightedCoeffSq W ·).toReal)` at some
`W`, so all of them inherit this one inequality rather than each needing its own proof.

The content is `|σ_δ| ≤ 1` fed to `weightedCoeffSq_mono_field`; this is the same route as the
landed `Limit.gevreyNormB_Seps_le` and `Limit.sobolevNormQ_Seps_le`, stated once at a free
weight. -/
theorem weightedCoeffSq_Seps_le (W : MixedWeight d d) (δ : ℝ) (c : MixedCoeffField d d) :
    weightedCoeffSq W (mixedCoeffUncurry (Seps δ c))
      ≤ weightedCoeffSq W (mixedCoeffUncurry c) := by
  refine weightedCoeffSq_mono_field _ (fun k => Filter.Eventually.of_forall (fun η => ?_))
  simp only [mixedCoeffUncurry_apply]
  exact norm_Seps_le_self δ c k η

/-- **Item 2's monotonicity half**: the mollified weighted norm is *antitone* in `δ²`, so the
family `δ ↦ ‖S_δ c‖_W` increases as `δ` decreases to `0` and the bound of
`weightedCoeffSq_Seps_le` is its supremum.

`σ_{δ₂} ≤ σ_{δ₁}` pointwise whenever `δ₁² ≤ δ₂²`, because `⟨k,η⟩² ≥ 0`. -/
theorem weightedCoeffSq_Seps_antitone (W : MixedWeight d d) {δ₁ δ₂ : ℝ} (h : δ₁ ^ 2 ≤ δ₂ ^ 2)
    (c : MixedCoeffField d d) :
    weightedCoeffSq W (mixedCoeffUncurry (Seps δ₂ c))
      ≤ weightedCoeffSq W (mixedCoeffUncurry (Seps δ₁ c)) := by
  refine weightedCoeffSq_mono_field _ (fun k => Filter.Eventually.of_forall (fun η => ?_))
  simp only [mixedCoeffUncurry_apply]
  rw [norm_Seps_eq, norm_Seps_eq, sepsSymbol_def, sepsSymbol_def]
  have hbr : (0 : ℝ) ≤ mixedBracket k η ^ 2 := sq_nonneg _
  have hexp : Real.exp (-(δ₂ ^ 2) * mixedBracket k η ^ 2)
      ≤ Real.exp (-(δ₁ ^ 2) * mixedBracket k η ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith
  nlinarith [Real.exp_pos (-(δ₂ ^ 2) * mixedBracket k η ^ 2), norm_nonneg (c k η)]

/-- Finiteness in a weighted space transfers to the mollified field, for free from
`weightedCoeffSq_Seps_le`. This is the side condition every `toReal` comparison below needs. -/
theorem weightedCoeffSq_Seps_ne_top (W : MixedWeight d d) (δ : ℝ) {c : MixedCoeffField d d}
    (hfin : weightedCoeffSq W (mixedCoeffUncurry c) ≠ ⊤) :
    weightedCoeffSq W (mixedCoeffUncurry (Seps δ c)) ≠ ⊤ :=
  ne_top_of_le_ne_top hfin (weightedCoeffSq_Seps_le W δ c)

/-! ## The source's exponent-`s` datum functional, and the one the construction spends -/

/-- **`cleanLD.tex:124-125`'s datum functional, coefficient side, at one multi-index**:
`‖e^{λ₁⟨∇_{x,v}⟩^{s}}(v^α h_in)‖_{L²}` in the mixed-coefficient carrier, i.e.
`√(𝓜(W, ·))` at the pure Gevrey weight `W = ⟨k,η⟩^0 e^{λ₁⟨k,η⟩^{s}}`.

Two things to note against `gevreyNormSharp`, which is what the landed construction
actually spends: this one is at the source's exponent **`P.s`**, and it carries **no** Sobolev
factor (the source's `ε` has none). `datumGevreyS_le_gevreyNormSharp` compares them.

Faithfulness: exact — the coefficient-side transcription of the displayed `ε` of `thm:MV`, one
multi-index at a time. -/
def datumGevreyS (P : LDParameters d) (a : CoeffIndex d d → ℂ) : ℝ :=
  Real.sqrt (weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s) a).toReal

theorem datumGevreyS_nonneg (P : LDParameters d) (a : CoeffIndex d d → ℂ) :
    0 ≤ datumGevreyS P a :=
  Real.sqrt_nonneg _

/-- **`cleanLD.tex:124-125`'s `ε`**: the datum functional summed over `|α| ≤ ⌊m⌋`.

Faithfulness: weaker: the source sums over `|α| ≤ m` with `m` an integer; here the index set is
the landed `multiIndexLeDeg d ⌊P.m⌋₊`, matching every other moment sum in this repository. -/
def datumGevreySSum (P : LDParameters d) (f : (Fin d → ℕ) → MixedCoeffField d d) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), datumGevreyS P (mixedCoeffUncurry (f α))

/-- **Item 2 at the source's functional, one multi-index.** -/
theorem datumGevreyS_Seps_le (P : LDParameters d) (δ : ℝ) {c : MixedCoeffField d d}
    (hfin : weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s) (mixedCoeffUncurry c) ≠ ⊤) :
    datumGevreyS P (mixedCoeffUncurry (Seps δ c)) ≤ datumGevreyS P (mixedCoeffUncurry c) := by
  rw [datumGevreyS, datumGevreyS]
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin (weightedCoeffSq_Seps_le _ δ c))

/-- **Item 2, the headline of Stage 1: the mollified datum's Gevrey-`s` norm is bounded by the
original's, uniformly in `δ` — indeed monotonically, with constant `1`.**

    ε(f_in^δ) ≤ ε(f_in)   for every δ, with ε the functional of `cleanLD.tex:124-125`.

No hypothesis on `δ`, no constant, no degradation as `δ → 0`. The only hypothesis is the
finiteness of the *original* datum's norm, which is exactly the statement that the public `ε` of
`thm:MV` is a real number.

Faithfulness: exact for what it states (a property of a constructed family; no source label). -/
theorem datumGevreySSum_mollifyDatum_le (P : LDParameters d) (δ : ℝ)
    {f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s) (mixedCoeffUncurry (f_in α)) ≠ ⊤) :
    datumGevreySSum P (mollifyDatum δ f_in) ≤ datumGevreySSum P f_in :=
  Finset.sum_le_sum fun α hα => datumGevreyS_Seps_le P δ (hfin α hα)

/-! ## The same fact at `SmallData`'s functional, and the comparison that blocks Stage 2 -/

/-- **Item 2 at `gevreyNormSharp`**, the functional `SmallData` measures.

The finiteness side condition is at `P.s`, tracking `gevreyNormSharp`'s own weight since the
2026-09-04 retype (`MATH-MAIN-same-exponent`). -/
theorem gevreyNormSharp_Seps_le (P : LDParameters d) (δ : ℝ) {c : MixedCoeffField d d}
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) P.lam1 P.s)
      (mixedCoeffUncurry c) ≠ ⊤) :
    gevreyNormSharp P (mixedCoeffUncurry (Seps δ c))
      ≤ gevreyNormSharp P (mixedCoeffUncurry c) := by
  rw [gevreyNormSharp_def, gevreyNormSharp_def]
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin (weightedCoeffSq_Seps_le _ δ c))

/-- Mollification decreases the parameterized sharp norm at every radius. -/
theorem gevreyNormSharpAt_Seps_le (P : LDParameters d) (mu δ : ℝ)
    {c : MixedCoeffField d d}
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) mu P.s)
      (mixedCoeffUncurry c) ≠ ⊤) :
    gevreyNormSharpAt P mu (mixedCoeffUncurry (Seps δ c))
      ≤ gevreyNormSharpAt P mu (mixedCoeffUncurry c) := by
  rw [gevreyNormSharpAt, gevreyNormSharpAt]
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin (weightedCoeffSq_Seps_le _ δ c))

/-- **Mollifying preserves `SmallData` at the same budget**, for every `δ`.

True and cheap — but read the module docstring before quoting it for the route: it presupposes the
*original* datum already satisfies `SmallData`, i.e. already has a finite `s★` norm, which is
precisely what the public exponent-`s` hypothesis does **not** give. -/
theorem smallData_mollifyDatum {P : LDParameters d} {mu eps0 δ : ℝ}
    {f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (h : SmallDataAt P mu (fun α => mixedCoeffUncurry (f_in α)) eps0) :
    SmallDataAt P mu (fun α => mixedCoeffUncurry (mollifyDatum δ f_in α)) eps0 where
  eps_pos := h.eps_pos
  finite := fun α hα => weightedCoeffSq_Seps_ne_top _ δ (h.finite α hα)
  budget := le_trans (Finset.sum_le_sum fun α hα =>
    gevreyNormSharpAt_Seps_le P mu δ (h.finite α hα)) h.budget

/-- **The comparison between the source's datum functional and the one the construction spends —
and it runs the wrong way.**

    datumGevreyS P a  ≤  gevreyNormSharp P a ,

because `⟨k,η⟩ ≥ 1` and `σ+b+5 ≥ 0` make the sharp weight pointwise larger. So a bound on the
*public* `ε` of `thm:MV` gives **no** bound on `SmallData`'s `eps0`, at any constant; the
implication the blueprint's Stage 2 needs is the converse of this one, and it is false.

**Rewritten 2026-09-04 (`MATH-MAIN-same-exponent`).** Both sides now sit at the **same** Gevrey
exponent `P.s`, since `gevreyNormSharp` was retyped there; the gap between the two functionals is
purely the Sobolev factor `⟨k,η⟩^{σ+b+5}` that the source's `ε` does not carry, and the proof is
`CylinderFourier.sobolevGevreyWeight_mono_sigma` alone. The old statement also spent
`P.s ≤ P.sstar`, which is no longer available on this path and is no longer needed.

The obstruction this records is therefore *narrower* than it was, but it is still an obstruction:
`weightedCoeffSq_Seps_le` bounds the mollified quantity by the *unmollified* one, so mollifying
cannot manufacture the missing `⟨k,η⟩^{σ+b+5}` decay any more than it could manufacture the missing
exponent. Recorded on `MATH-MAIN-same-exponent`. -/
theorem datumGevreyS_le_gevreyNormSharp (P : LDParameters d) {a : CoeffIndex d d → ℂ}
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) P.lam1 P.s) a ≠ ⊤) :
    datumGevreyS P a ≤ gevreyNormSharp P a := by
  have hr : (0 : ℝ) ≤ P.sigma + P.b + 5 := by
    have := P.hsigma; have := P.hb; have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith
  have hpt : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      sobolevGevreyWeight 0 P.lam1 P.s k η
        ≤ sobolevGevreyWeight (P.sigma + P.b + 5) P.lam1 P.s k η :=
    fun k η => sobolevGevreyWeight_mono_sigma hr P.lam1 P.s k η
  rw [datumGevreyS, gevreyNormSharp_def]
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin (weightedCoeffSq_mono_weight hpt a))

end

end Limit

end LandauDamping
