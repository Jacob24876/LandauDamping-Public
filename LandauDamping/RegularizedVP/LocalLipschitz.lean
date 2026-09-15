import LandauDamping.RegularizedVP.Field

/-!
# L5 -- local Lipschitz, growth and joint continuity of `NL_ε`

`prop:P00B-local-lipschitz` (L5): on `[0,T] × ball_R` the regularized field has affine
growth and is Lipschitz, and it is jointly continuous on all of `ℝ × X_*`.

## The physical → carrier bridges

The imported field estimates A1/A2 bound the field norm by `C^F` times the **physical**
`L²` norm `‖physRep ·‖`. Every downstream node needs the bound in terms of the
**carrier** norm `‖·‖`. Base-norm domination supplies exactly the missing inequality
`‖physRep h‖ ≤ ‖A₀h‖ ≤ ‖h‖`, whose composed form is constant-free
(`ImportedRegularizedEstimates.norm_physRep_le`). Composing A1/A2 with it and with
monotonicity of the `C^F`-multiply gives the two reusable bridges

* `Feps_norm_le_Xast` -- `‖𝓕_ε[f](t)‖ ≤ C^F ‖f‖_{X_*}` (from A1);
* `Feps_diff_norm_le_Xast` -- `‖𝓕_ε[f](t) − 𝓕_ε[g](t)‖ ≤ C^F ‖f − g‖_{X_*}` (from A2),

both on `t ∈ [0,T]`, consumed by every later step.

## Honest constants

The `L₂`-Lipschitz step carries a factor `2` forced by the `(I)+(II)` triangle split,
so `L2_diff_norm_le_Xast`'s constant is `2·C^P·C^F·(C^S)²·R` rather than the nominal
`C^P·C^F·(C^S)²·R`. The final assembly absorbs it into the shared constant
`C := C^P·C^F·(‖∇_v f⁰‖ + 2(C^S)²)`; since `L` is existentially quantified the theorem
interface is unchanged. The constants are recorded in the uniform-by-type shape the
project requires -- `∃ L, 0 ≤ L ∧ ∀ t f g, …`, never `∀ t f g, ∃ L`.

Every constant is opaque and **not uniform in `ε`**: the bundle is stated for a fixed
`ε`, and no statement here claims otherwise.

## Provenance

Ported from `PDE/Kinetic/RegularizedVP/LocalLipschitz.lean` at TestProject tag
`phase4-reference` (`d806e17`). Statements and proofs verbatim except that the physical
norm is `‖E.physRep ·‖` rather than `‖BoxTorusMixedL2Iso.physicalOf d M r s E.hr E.hs ·‖`
(`Q1-C`), which also shortens the two bridges: the source chains the two halves of
`base_norm_domination` by hand where here the collapsed
`ImportedRegularizedEstimates.norm_physRep_le` is available.
-/

open MeasureTheory

namespace RegularizedVP

variable {d M m N : ℕ} {ε s r T : ℝ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] {vDecayClass : Prop}

/-- **A1 physical→`X_*` bridge.**

The imported field bound A1 (`field_bound`) composed with base-norm domination: for
every `f : X_*` and `t ∈ [0,T]`, `‖𝓕_ε[f](t)‖ ≤ C^F ‖f‖_{X_*}`.

A1 gives `‖𝓕_ε[f](t)‖ ≤ C^F ‖physRep f‖`; the contraction bound `‖physRep f‖ ≤ ‖f‖` and
monotonicity of the `C^F`-multiply (`CF_nonneg`) replace the physical norm by the
carrier norm. -/
theorem Feps_norm_le_Xast
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (f : Xast d M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖E.Feps f t‖ ≤ E.CF * ‖f‖ := by
  calc ‖E.Feps f t‖
      ≤ E.CF * ‖E.physRep f‖ := E.field_bound f t ht
    _ ≤ E.CF * ‖f‖ := mul_le_mul_of_nonneg_left (E.norm_physRep_le f) E.CF_nonneg

/-- **A2 physical→`X_*` difference bridge.**

The imported field-difference bound A2 (`field_diff_bound`) composed with base-norm
domination at `f - g`: for every `f g : X_*` and `t ∈ [0,T]`,
`‖𝓕_ε[f](t) − 𝓕_ε[g](t)‖ ≤ C^F ‖f − g‖_{X_*}`. -/
theorem Feps_diff_norm_le_Xast
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (f g : Xast d M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖E.Feps f t - E.Feps g t‖ ≤ E.CF * ‖f - g‖ := by
  calc ‖E.Feps f t - E.Feps g t‖
      ≤ E.CF * ‖E.physRep (f - g)‖ := E.field_diff_bound f g t ht
    _ ≤ E.CF * ‖f - g‖ := mul_le_mul_of_nonneg_left (E.norm_physRep_le (f - g)) E.CF_nonneg

/-! ## Local growth bound on `[0,T] × ball_R` -/

/-- **Local growth bound for `NL_ε`** (`eq:P00B-NL-local-bound`, L5 Steps 1-2).

On `[0,T] × ball_R` (`‖f‖ ≤ R`), the regularized field obeys the affine growth bound
`‖NL_ε(t,f)‖ ≤ C·(1+R)·(1+‖f‖)` with `C := C^P·C^F·(‖∇_v f⁰‖ + (C^S)²) ≥ 0`.

* **Step 1 (`L₁`).** `norm_neg` + A4 (`tame_product`) at `a = 𝓕_ε[f](t)`, `b = ∇_v f⁰`,
  then the A1 bridge give `‖L₁ t f‖ ≤ C^P·C^F·‖∇_v f⁰‖·‖f‖`.
* **Step 2 (`L₂`).** `norm_neg` + D6 (`inclMm_norm_le`) + A3 (`smoothing_bound`,
  dropping the other summand by nonnegativity) on the outer `S_ε` and on `𝒟ₜ S_ε f`, A4,
  and the A1 bridge give `‖L₂ t f‖ ≤ C^P·C^F·(C^S)²·‖f‖²`; the ball estimate
  `‖f‖² ≤ R·‖f‖` downgrades this to `C^P·C^F·(C^S)²·R·‖f‖`.

Summing through `NL_ε = L₁ + L₂` and absorbing into `C·(1+R)` closes the bound. Uses
only A1-A4 + D6 (no B-enrichment). -/
theorem NLeps_growth_bound
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (R : ℝ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (f : Xast d M) (hf : ‖f‖ ≤ R) :
    ‖E.NL t f‖ ≤ E.CP * E.CF * (‖E.gradVf0‖ + E.CS ^ 2) * (1 + R) * (1 + ‖f‖) := by
  have hfnn : (0 : ℝ) ≤ ‖f‖ := norm_nonneg f
  have hRnn : (0 : ℝ) ≤ R := le_trans hfnn hf
  have hFeps : ‖E.Feps f t‖ ≤ E.CF * ‖f‖ := Feps_norm_le_Xast E f t ht
  -- Step 1: `‖L₁ t f‖ ≤ C^P·C^F·‖∇_v f⁰‖·‖f‖`.
  have hL1 : ‖L1 E.toRegularizedOperators t f‖ ≤ E.CP * E.CF * ‖E.gradVf0‖ * ‖f‖ := by
    simp only [L1, norm_neg]
    calc ‖E.prodLow (E.Feps f t) E.gradVf0‖
        ≤ E.CP * ‖E.Feps f t‖ * ‖E.gradVf0‖ := E.tame_product _ _
      _ ≤ E.CP * (E.CF * ‖f‖) * ‖E.gradVf0‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFeps E.CP_nonneg)
              (norm_nonneg _)
      _ = E.CP * E.CF * ‖E.gradVf0‖ * ‖f‖ := by ring
  -- Step 2: `‖L₂ t f‖ ≤ C^P·C^F·(C^S)²·R·‖f‖` (via `‖f‖² ≤ R·‖f‖` on the ball).
  have hL2 : ‖L2 E.toRegularizedOperators t f‖ ≤ E.CP * E.CF * E.CS ^ 2 * R * ‖f‖ := by
    -- A3 (drop `‖S_ε f‖ ≥ 0`): `‖𝒟ₜ S_ε f‖ ≤ C^S·‖f‖`.
    have hDt : ‖E.Dt t (E.Seps f)‖ ≤ E.CS * ‖f‖ := by
      have h1 := E.smoothing_bound f t ht
      have h2 := norm_nonneg (E.Seps f)
      linarith
    -- A4 + the A1 bridge + `hDt`: `‖𝓕_ε[f]·𝒟ₜ S_ε f‖ ≤ C^P·C^F·C^S·‖f‖²`.
    have hgbound :
        ‖E.prodLow (E.Feps f t) (E.Dt t (E.Seps f))‖
          ≤ E.CP * E.CF * E.CS * (‖f‖ * ‖f‖) := by
      calc ‖E.prodLow (E.Feps f t) (E.Dt t (E.Seps f))‖
          ≤ E.CP * ‖E.Feps f t‖ * ‖E.Dt t (E.Seps f)‖ := E.tame_product _ _
        _ ≤ E.CP * (E.CF * ‖f‖) * (E.CS * ‖f‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hFeps E.CP_nonneg) hDt
                (norm_nonneg _) (mul_nonneg E.CP_nonneg (mul_nonneg E.CF_nonneg hfnn))
        _ = E.CP * E.CF * E.CS * (‖f‖ * ‖f‖) := by ring
    -- A3 (drop `‖𝒟ₜ S_ε g‖ ≥ 0`) on the outer `S_ε`.
    have hSepsg :
        ‖E.Seps (E.prodLow (E.Feps f t) (E.Dt t (E.Seps f)))‖
          ≤ E.CS * ‖E.prodLow (E.Feps f t) (E.Dt t (E.Seps f))‖ := by
      have h1 := E.smoothing_bound (E.prodLow (E.Feps f t) (E.Dt t (E.Seps f))) t ht
      have h2 := norm_nonneg
        (E.Dt t (E.Seps (E.prodLow (E.Feps f t) (E.Dt t (E.Seps f)))))
      linarith
    simp only [L2, norm_neg]
    calc ‖E.inclMm (E.Seps (E.prodLow (E.Feps f t) (E.Dt t (E.Seps f))))‖
        ≤ ‖E.Seps (E.prodLow (E.Feps f t) (E.Dt t (E.Seps f)))‖ := E.inclMm_norm_le _
      _ ≤ E.CS * ‖E.prodLow (E.Feps f t) (E.Dt t (E.Seps f))‖ := hSepsg
      _ ≤ E.CS * (E.CP * E.CF * E.CS * (‖f‖ * ‖f‖)) :=
            mul_le_mul_of_nonneg_left hgbound E.CS_nonneg
      _ = E.CP * E.CF * E.CS ^ 2 * (‖f‖ * ‖f‖) := by ring
      _ ≤ E.CP * E.CF * E.CS ^ 2 * (R * ‖f‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hfnn)
              (mul_nonneg (mul_nonneg E.CP_nonneg E.CF_nonneg) (sq_nonneg _))
      _ = E.CP * E.CF * E.CS ^ 2 * R * ‖f‖ := by ring
  -- Sum the two pieces and absorb into the shared constant `C·(1+R)`.
  have habs :
      E.CP * E.CF * ‖E.gradVf0‖ * ‖f‖ + E.CP * E.CF * E.CS ^ 2 * R * ‖f‖
        ≤ E.CP * E.CF * (‖E.gradVf0‖ + E.CS ^ 2) * (1 + R) * (1 + ‖f‖) := by
    have hab : (0 : ℝ) ≤ E.CP * E.CF := mul_nonneg E.CP_nonneg E.CF_nonneg
    have hG : (0 : ℝ) ≤ ‖E.gradVf0‖ := norm_nonneg _
    have hS : (0 : ℝ) ≤ E.CS ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg hab (add_nonneg hG hS),
               mul_nonneg (mul_nonneg hab hS) hfnn,
               mul_nonneg (mul_nonneg hab (add_nonneg hG hS)) hRnn,
               mul_nonneg (mul_nonneg (mul_nonneg hab hG) hRnn) hfnn]
  calc ‖E.NL t f‖
      ≤ ‖L1 E.toRegularizedOperators t f‖ + ‖L2 E.toRegularizedOperators t f‖ := by
        rw [E.NL_eq_L1_add_L2]; exact norm_add_le _ _
    _ ≤ E.CP * E.CF * ‖E.gradVf0‖ * ‖f‖ + E.CP * E.CF * E.CS ^ 2 * R * ‖f‖ :=
          add_le_add hL1 hL2
    _ ≤ E.CP * E.CF * (‖E.gradVf0‖ + E.CS ^ 2) * (1 + R) * (1 + ‖f‖) := habs

/-! ## Lipschitz of `L₁` -/

/-- **Lipschitz bound for `L₁`** (L5 Step 3).

For `t ∈ [0,T]` and any `f g : X_*`,
`‖L₁(t,f) − L₁(t,g)‖ ≤ C^P·C^F·‖∇_v f⁰‖·‖f − g‖`.

`L₁(t,·) = -𝓕_ε[·](t)·∇_v f⁰`. Rewriting the tame product as the bounded bilinear
`prodLowL` (B1) and using slot-1 linearity collapses the difference to a single
evaluation `-(prodLow (𝓕_ε[f](t) − 𝓕_ε[g](t)) ∇_v f⁰)`. A4 bounds its norm, and the A2
bridge replaces the field difference by `C^F·‖f − g‖`. No ball restriction is needed
(`∇_v f⁰` is a fixed datum). -/
theorem L1_diff_norm_le_Xast
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (f g : Xast d M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖L1 E.toRegularizedOperators t f - L1 E.toRegularizedOperators t g‖
      ≤ E.CP * E.CF * ‖E.gradVf0‖ * ‖f - g‖ := by
  have hFeps : ‖E.Feps f t - E.Feps g t‖ ≤ E.CF * ‖f - g‖ :=
    Feps_diff_norm_le_Xast E f g t ht
  -- B1: collapse the `L₁` difference to a single bilinear evaluation at the field difference.
  have hkey :
      L1 E.toRegularizedOperators t f - L1 E.toRegularizedOperators t g
        = -(E.prodLow (E.Feps f t - E.Feps g t) E.gradVf0) := by
    simp only [L1, E.prodLow_eq, map_sub, ContinuousLinearMap.sub_apply]
    abel
  calc ‖L1 E.toRegularizedOperators t f - L1 E.toRegularizedOperators t g‖
      = ‖E.prodLow (E.Feps f t - E.Feps g t) E.gradVf0‖ := by rw [hkey, norm_neg]
    _ ≤ E.CP * ‖E.Feps f t - E.Feps g t‖ * ‖E.gradVf0‖ := E.tame_product _ _
    _ ≤ E.CP * (E.CF * ‖f - g‖) * ‖E.gradVf0‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFeps E.CP_nonneg)
            (norm_nonneg _)
    _ = E.CP * E.CF * ‖E.gradVf0‖ * ‖f - g‖ := by ring

/-! ## Lipschitz of `L₂` -/

set_option maxHeartbeats 1000000 in
-- The `Lp`-instance unification on `Xast d M` and `Xast d (M + m)` is heavy: the proof
-- rewrites through four bundle `_eq` fields and two `set` abbreviations while every norm
-- carries an `Lp` instance forwarded from a `withDensity` measure. The `set` calls keep
-- the terms small; this margin covers the remaining bookkeeping. Inherited from the
-- source, which needed the same limit for the same reason.
/-- **Lipschitz bound for `L₂`** (L5 Step 4).

For `t ∈ [0,T]` and `f g : X_*` on the ball `‖f‖ ≤ R`, `‖g‖ ≤ R`,
`‖L₂(t,f) − L₂(t,g)‖ ≤ 2·C^P·C^F·(C^S)²·R·‖f − g‖`.

* **Pull through the linear outer operators.** `L₂(t,·) = -ι_m(S_ε(P_·))` with
  `P_h := 𝓕_ε[h](t)·𝒟ₜ S_ε h`. Rewriting `ι_m`/`S_ε` as their bounded linear forms (B2,
  applied only to the *outer* `S_ε`) and using `map_sub` collapses the difference to
  `-(ι_mᴸ(S_εᴸ(P_f − P_g)))`. D6 and A3 (dropping the other summand) give
  `‖L₂(t,f) − L₂(t,g)‖ ≤ C^S·‖P_f − P_g‖`.
* **Bilinear add-split.** `P_f − P_g = (I) + (II)` with
  `(I) = prodLowᴸ(𝓕_ε[f](t) − 𝓕_ε[g](t))(𝒟ₜ S_ε f)` and
  `(II) = prodLowᴸ(𝓕_ε[g](t))(𝒟ₜ S_ε f − 𝒟ₜ S_ε g)` (B1).
* **Slot bounds.** `(I)`: A4 + the A2 bridge + A3 on `𝒟ₜ S_ε f` (`≤ C^S·R`).
  `(II)`: the slot-2 difference is `𝒟ₜ S_ε(f − g)` (B4 linearity + B2), then A4 + the A1
  bridge on `𝓕_ε[g](t)` (`≤ C^F·R`) + A3. Each `≤ C^P·C^F·C^S·R·‖f − g‖`.

The factor `2` is the honest cost of the `(I)+(II)` triangle inequality and is recorded
rather than hidden; the assembly absorbs it into the shared `C`.

The repeated tame products are abbreviated by `set` to keep the heavy `Lp`-instance
unification small; the raised `maxHeartbeats` guards the remaining norm bookkeeping. -/
theorem L2_diff_norm_le_Xast
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (R : ℝ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (f g : Xast d M) (hf : ‖f‖ ≤ R) (hg : ‖g‖ ≤ R) :
    ‖L2 E.toRegularizedOperators t f - L2 E.toRegularizedOperators t g‖
      ≤ 2 * (E.CP * E.CF * E.CS ^ 2 * R) * ‖f - g‖ := by
  have hRnn : (0 : ℝ) ≤ R := le_trans (norm_nonneg f) hf
  -- The A1/A2 bridges and A3 smoothing on the relevant arguments.
  have hFepsdiff : ‖E.Feps f t - E.Feps g t‖ ≤ E.CF * ‖f - g‖ :=
    Feps_diff_norm_le_Xast E f g t ht
  have hDtf : ‖E.Dt t (E.Seps f)‖ ≤ E.CS * R := by
    have h1 := E.smoothing_bound f t ht
    have h2 := norm_nonneg (E.Seps f)
    have h3 : ‖E.Dt t (E.Seps f)‖ ≤ E.CS * ‖f‖ := by linarith
    exact le_trans h3 (mul_le_mul_of_nonneg_left hf E.CS_nonneg)
  have hFepsg : ‖E.Feps g t‖ ≤ E.CF * R :=
    le_trans (Feps_norm_le_Xast E g t ht) (mul_le_mul_of_nonneg_left hg E.CF_nonneg)
  -- B4′ + B2: the slot-2 difference is `𝒟ₜ S_ε(f − g)`. `Dt_Seps_affine` is stated at the
  -- argument `Seps h`, so `Seps_eq` must not fire first -- it would rewrite `Seps` to `SepsL`
  -- and block the match. The composite CLMs `gradVSeps`/`gradZSeps` have domain `X_*`, so
  -- `map_sub` applies to them directly.
  have hDtdiff : E.Dt t (E.Seps f) - E.Dt t (E.Seps g) = E.Dt t (E.Seps (f - g)) := by
    simp only [E.Dt_Seps_affine, map_sub, smul_sub]
    abel
  have hDtSepsdiff : ‖E.Dt t (E.Seps (f - g))‖ ≤ E.CS * ‖f - g‖ := by
    have h1 := E.smoothing_bound (f - g) t ht
    have h2 := norm_nonneg (E.Seps (f - g))
    linarith
  -- (I) and (II) bounds (A4 + the bridges above).
  have hI : ‖E.prodLow (E.Feps f t - E.Feps g t) (E.Dt t (E.Seps f))‖
      ≤ E.CP * E.CF * E.CS * R * ‖f - g‖ := by
    calc ‖E.prodLow (E.Feps f t - E.Feps g t) (E.Dt t (E.Seps f))‖
        ≤ E.CP * ‖E.Feps f t - E.Feps g t‖ * ‖E.Dt t (E.Seps f)‖ := E.tame_product _ _
      _ ≤ E.CP * (E.CF * ‖f - g‖) * (E.CS * R) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hFepsdiff E.CP_nonneg) hDtf
              (norm_nonneg _) (mul_nonneg E.CP_nonneg (mul_nonneg E.CF_nonneg (norm_nonneg _)))
      _ = E.CP * E.CF * E.CS * R * ‖f - g‖ := by ring
  have hII : ‖E.prodLow (E.Feps g t) (E.Dt t (E.Seps f) - E.Dt t (E.Seps g))‖
      ≤ E.CP * E.CF * E.CS * R * ‖f - g‖ := by
    rw [hDtdiff]
    calc ‖E.prodLow (E.Feps g t) (E.Dt t (E.Seps (f - g)))‖
        ≤ E.CP * ‖E.Feps g t‖ * ‖E.Dt t (E.Seps (f - g))‖ := E.tame_product _ _
      _ ≤ E.CP * (E.CF * R) * (E.CS * ‖f - g‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hFepsg E.CP_nonneg) hDtSepsdiff
              (norm_nonneg _) (mul_nonneg E.CP_nonneg (mul_nonneg E.CF_nonneg hRnn))
      _ = E.CP * E.CF * E.CS * R * ‖f - g‖ := by ring
  -- Abbreviate the two tame products to keep the `Lp`-instance unification small.
  set Pf := E.prodLow (E.Feps f t) (E.Dt t (E.Seps f)) with hPfdef
  set Pg := E.prodLow (E.Feps g t) (E.Dt t (E.Seps g)) with hPgdef
  -- B1 bilinear add-split `P_f − P_g = (I) + (II)`.
  have hsplit :
      Pf - Pg
        = E.prodLow (E.Feps f t - E.Feps g t) (E.Dt t (E.Seps f))
          + E.prodLow (E.Feps g t) (E.Dt t (E.Seps f) - E.Dt t (E.Seps g)) := by
    rw [hPfdef, hPgdef]
    simp only [E.prodLow_eq, map_sub, ContinuousLinearMap.sub_apply]
    abel
  have hprod : ‖Pf - Pg‖ ≤ 2 * (E.CP * E.CF * E.CS * R * ‖f - g‖) := by
    rw [hsplit]
    calc ‖E.prodLow (E.Feps f t - E.Feps g t) (E.Dt t (E.Seps f))
            + E.prodLow (E.Feps g t) (E.Dt t (E.Seps f) - E.Dt t (E.Seps g))‖
        ≤ ‖E.prodLow (E.Feps f t - E.Feps g t) (E.Dt t (E.Seps f))‖
          + ‖E.prodLow (E.Feps g t) (E.Dt t (E.Seps f) - E.Dt t (E.Seps g))‖ :=
            norm_add_le _ _
      _ ≤ E.CP * E.CF * E.CS * R * ‖f - g‖ + E.CP * E.CF * E.CS * R * ‖f - g‖ :=
            add_le_add hI hII
      _ = 2 * (E.CP * E.CF * E.CS * R * ‖f - g‖) := by ring
  -- B2: collapse the `L₂` difference through `ι_mᴸ ∘ S_εᴸ` (outer `S_ε` only).
  have hL2id :
      L2 E.toRegularizedOperators t f - L2 E.toRegularizedOperators t g
        = -(E.inclMmL (E.SepsL (Pf - Pg))) := by
    simp only [L2]
    rw [← hPfdef, ← hPgdef, E.Seps_eq Pf, E.Seps_eq Pg]
    simp only [E.inclMm_eq, map_sub]
    abel
  calc ‖L2 E.toRegularizedOperators t f - L2 E.toRegularizedOperators t g‖
      = ‖E.inclMmL (E.SepsL (Pf - Pg))‖ := by rw [hL2id, norm_neg]
    _ ≤ ‖E.SepsL (Pf - Pg)‖ := by rw [← E.inclMm_eq]; exact E.inclMm_norm_le _
    _ ≤ E.CS * ‖Pf - Pg‖ := by
          rw [← E.Seps_eq (Pf - Pg)]
          have h1 := E.smoothing_bound (Pf - Pg) t ht
          have h2 := norm_nonneg (E.Dt t (E.Seps (Pf - Pg)))
          linarith
    _ ≤ E.CS * (2 * (E.CP * E.CF * E.CS * R * ‖f - g‖)) :=
          mul_le_mul_of_nonneg_left hprod E.CS_nonneg
    _ = 2 * (E.CP * E.CF * E.CS ^ 2 * R) * ‖f - g‖ := by ring

/-! ## Joint continuity of `NL_ε` -/

/-- **Joint continuity of `NL_ε`** (L5 Step 5): `Continuous (uncurry NL_ε) : ℝ × X_* → X_*`,
with no ball restriction.

**This is now the bundle field `NL_jointContinuous` rather than a theorem**, and the change is
`P16a` gate 2 (register `MATH-P16-feps-continuity`). It used to be derived from B1–B4 plus a
`Feps_jointContinuous` field asserting that `t ↦ 𝓕_ε[f](t)` is continuous in the norm of `W`.
That assertion is **false at the honest field space**: `W^{N,∞}_{z,v}`'s norm is a supremum over
all `(z,v)`, the field functional is a pullback along the characteristic shift, and
`(z,v) ↦ (z+tv, hv)` is a bijection, so the `t`-difference has sup norm equal to the field's
oscillation for *every* nonzero time step. The only bundle satisfying it was `Feps := 0`.

The source states the clause on `NL_ε` and in `X_*` — `prop:P00B-local-lipschitz`'s "Moreover
`(t,f) ↦ NL_ε(t,f)` is continuous from `[0,T] × X_*` to `X_*`" — where it is true, because `X_*`
is an integral norm and dominated convergence applies to the same pointwise limit. So the bundle
assumes exactly the source's clause, and this alias records that L5 Step 5 is discharged by
hypothesis rather than by B1–B4.

The rest of L5 is unaffected: the growth and Lipschitz bounds above use only A1–A4 and
B1–B4′, none of which changed. -/
theorem NLeps_jointContinuous
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass) :
    Continuous (Function.uncurry (NLeps E.toRegularizedOperators)) :=
  E.NL_jointContinuous

/-! ## Final assembly -- the L5 deliverable -/

set_option maxHeartbeats 800000 in
-- The assembly chains the three preceding bounds through two `nlinarith` calls on
-- products of five opaque nonnegative reals, on top of the same `Lp`-instance
-- unification cost as `L2_diff_norm_le_Xast`. Inherited from the source.
/-- **`regularizedNL_locallyLipschitz`** -- the L5 deliverable
(`prop:P00B-local-lipschitz`, `eq:P00B-NL-local-bound`, `eq:P00B-NL-local-lip`).

For any radius `R > 0` the regularized field `NL_ε` is locally Lipschitz with affine
growth on `[0,T] × ball_R`, and jointly continuous:

```
(∃ L ≥ 0, ∀ t ∈ [0,T], ∀ f g, ‖f‖ ≤ R → ‖g‖ ≤ R →
    ‖NL_ε(t,f)‖ ≤ L·(1+‖f‖) ∧ ‖NL_ε(t,f) − NL_ε(t,g)‖ ≤ L·‖f−g‖)
  ∧ Continuous (uncurry NL_ε)
```

**Constant bookkeeping.** The witness is `L := C·(1+R)` with
`C := C^P·C^F·(‖∇_v f⁰‖ + 2·(C^S)²)`, opaque, **not uniform in `ε`**, uniform in `t`.
The `2` is the honest factor forced by the `(I)+(II)` triangle split in
`L2_diff_norm_le_Xast`; since `L` is existentially quantified this leaves the interface
unchanged. The absorption is verified rather than asserted:

* **growth** is `NLeps_growth_bound`, whose constant `C^P·C^F·(‖∇_v f⁰‖ + (C^S)²)·(1+R)`
  is `≤ C·(1+R)` (the extra `(C^S)²` only enlarges `C`);
* **Lipschitz** is `L1_diff_norm_le_Xast` plus `L2_diff_norm_le_Xast`, combined on
  `NL_ε = L₁ + L₂` and absorbed by
  `C^P·C^F·‖∇_v f⁰‖ + 2·C^P·C^F·(C^S)²·R ≤ C·(1+R)`;
* **joint continuity** is `NLeps_jointContinuous`, kept in full (Picard consumes it). -/
theorem regularizedNL_locallyLipschitz
    (E : ImportedRegularizedEstimates d M m N ε s r T W vDecayClass)
    (R : ℝ) (hR : 0 < R) :
    (∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ f g : Xast d M,
        ‖f‖ ≤ R → ‖g‖ ≤ R →
        ‖E.NL t f‖ ≤ L * (1 + ‖f‖) ∧ ‖E.NL t f - E.NL t g‖ ≤ L * ‖f - g‖)
      ∧ Continuous (Function.uncurry E.NL) := by
  have hRnn : (0 : ℝ) ≤ R := le_of_lt hR
  have hab : (0 : ℝ) ≤ E.CP * E.CF := mul_nonneg E.CP_nonneg E.CF_nonneg
  have hG : (0 : ℝ) ≤ ‖E.gradVf0‖ := norm_nonneg _
  have hS : (0 : ℝ) ≤ E.CS ^ 2 := sq_nonneg _
  -- The honest shared constant, absorbing the `2` from the `L₂`-Lipschitz piece.
  set C : ℝ := E.CP * E.CF * (‖E.gradVf0‖ + 2 * E.CS ^ 2) with hCdef
  have hCnn : 0 ≤ C := by rw [hCdef]; positivity
  refine ⟨⟨C * (1 + R), mul_nonneg hCnn (by linarith), ?_⟩, ?_⟩
  · -- Growth ∧ Lipschitz on the ball, for every `t ∈ [0,T]`.
    intro t ht f g hf hg
    refine ⟨?_, ?_⟩
    · -- Growth, enlarging `C^P·C^F·(‖∇_v f⁰‖+(C^S)²)` to `C`.
      have h1R : (0 : ℝ) ≤ 1 + R := by linarith
      have h1f : (0 : ℝ) ≤ 1 + ‖f‖ := by positivity
      have hCge : E.CP * E.CF * (‖E.gradVf0‖ + E.CS ^ 2) ≤ C := by
        rw [hCdef]; nlinarith [mul_nonneg hab hS]
      calc ‖E.NL t f‖
          ≤ E.CP * E.CF * (‖E.gradVf0‖ + E.CS ^ 2) * (1 + R) * (1 + ‖f‖) :=
            NLeps_growth_bound E R t ht f hf
        _ ≤ C * (1 + R) * (1 + ‖f‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCge h1R) h1f
    · -- Lipschitz via `norm_add_le` on `NL_ε = L₁ + L₂`, absorbed into `C`.
      have hL1 := L1_diff_norm_le_Xast E f g t ht
      have hL2 := L2_diff_norm_le_Xast E R t ht f g hf hg
      have hfg : (0 : ℝ) ≤ ‖f - g‖ := norm_nonneg _
      have hcoef : E.CP * E.CF * ‖E.gradVf0‖
          + 2 * (E.CP * E.CF * E.CS ^ 2 * R) ≤ C * (1 + R) := by
        rw [hCdef]
        nlinarith [mul_nonneg hab hS, mul_nonneg (mul_nonneg hab hG) hRnn]
      have hsplit : E.NL t f - E.NL t g
          = (L1 E.toRegularizedOperators t f - L1 E.toRegularizedOperators t g)
            + (L2 E.toRegularizedOperators t f - L2 E.toRegularizedOperators t g) := by
        rw [E.NL_eq_L1_add_L2, E.NL_eq_L1_add_L2]; abel
      calc ‖E.NL t f - E.NL t g‖
          = ‖(L1 E.toRegularizedOperators t f - L1 E.toRegularizedOperators t g)
              + (L2 E.toRegularizedOperators t f - L2 E.toRegularizedOperators t g)‖ := by
            rw [hsplit]
        _ ≤ ‖L1 E.toRegularizedOperators t f - L1 E.toRegularizedOperators t g‖
              + ‖L2 E.toRegularizedOperators t f - L2 E.toRegularizedOperators t g‖ :=
            norm_add_le _ _
        _ ≤ E.CP * E.CF * ‖E.gradVf0‖ * ‖f - g‖
              + 2 * (E.CP * E.CF * E.CS ^ 2 * R) * ‖f - g‖ := add_le_add hL1 hL2
        _ = (E.CP * E.CF * ‖E.gradVf0‖ + 2 * (E.CP * E.CF * E.CS ^ 2 * R)) * ‖f - g‖ := by
            ring
        _ ≤ C * (1 + R) * ‖f - g‖ := mul_le_mul_of_nonneg_right hcoef hfg
  · -- Joint continuity, full strength (Picard consumes it).
    have key : Function.uncurry E.NL
        = Function.uncurry (NLeps E.toRegularizedOperators) := rfl
    rw [key]
    exact NLeps_jointContinuous E

end RegularizedVP
