import LandauDamping.Volterra.Resolvent.Perturbative.Kernel

/-!
# Uniqueness of the resolvent (P10a Layer 4)

`thm:P10a-uniqueness`. Two objects satisfying `ass:P10a-resolvent` at the **same** kernel
`def:P10a-Kern` agree — almost everywhere on `(0,∞)` unconditionally, and at every `t ≥ 0` once
both are assumed continuous on `[0,∞)`.

* `eq_zero_ae_of_causal_fixed_point` — the abstract core: a **bounded** measurable solution of the
  homogeneous causal equation `D = D ∗ K` vanishes a.e., whenever `K` obeys `‖K t‖ ≤ βe^{-αt}`
  with `β < α`. Mentions no Landau-damping object.
* `perturbativeRes_unique_ae` — the honest content of `thm:P10a-uniqueness` at the P10 kernel:
  a.e. equality on `(0,∞)`.
* `perturbativeRes_unique_of_continuousOn` — the source's literal pointwise-everywhere
  conclusion, at the price of a continuity hypothesis on both resolvents.

## Finding M1: the source's conclusion needs a hypothesis the source does not carry

`thm:P10a-uniqueness` concludes `R₁(t) = R₂(t)` for **every** `t ≥ 0`. That is not derivable from
`ass:P10a-resolvent`: clause (ii) (`eq:P10a-resolvent-identity`) is an **almost-everywhere**
identity and clause (i) is a *bound*, so redefining `R₁` at the single point `t = 1` preserves both
clauses and breaks pointwise equality. The source's proof step "taking the supremum over `t ≥ 0`"
is where the slip happens: the inequality `|D(t)| ≤ Nβ/α` is available only for a.e. `t`, so the
argument delivers `esssup|D| ≤ (β/α)·esssup|D|`, hence `D = 0` a.e.

Both forms are formalized. `perturbativeRes_unique_ae` is the true one at the source's hypotheses;
`perturbativeRes_unique_of_continuousOn` is the labelled `thm:P10a-uniqueness` and **adds**
`ContinuousOn` on `[0,∞)` for both resolvents (human gate GATE-B, answered CONT 2026-08-19: keep
the source's literal conclusion and disclose the added hypothesis). The residual scope question is
`_formalization/deferrals.yaml#MATH-P10a-uniqueness-ae`.

## The contraction, without an essential supremum

The source contracts the essential supremum once. Here the same contraction is **iterated** from
the pointwise bound `‖D t‖ ≤ N` that clause (i) already supplies:

    ‖D t‖ ≤ (β/α)^n · N   for a.e. `t > 0`, for every `n`,

and `(β/α)^n → 0` because `β < α`. The iteration form is what avoids an `esssup` — and, more
importantly, it avoids reflecting a null set through `τ ↦ t − τ`, because the majorant is applied
to the **commuted** convolution `D ∗ K = K ∗ D` (`causalConv_comm`, valid pointwise with no
integrability hypothesis), where the `D` factor is evaluated on `(0,t] ⊆ (0,∞)` directly.

## Placement

The abstract section is Landau-damping-free and joins
`_formalization/deferrals.yaml#PROM-P10a-neumann`'s promotion inventory.

**No bridge to the Gaussian tree.** Nothing here **uses** `Volterra.ModelKernelBound`,
`Volterra.eps0`, `rhoNeumann` or `volterraSolution_unique` (`rem:P10a-no-bridge`), and nothing
imports `Volterra/GaussianKernel.lean`, `Volterra/GaussianMain.lean` or
`Volterra/Uniqueness.lean`, even transitively — in particular this is a *different* uniqueness
statement from `volterraSolution_unique`, which identifies solutions of the Gaussian-kernel
equation rather than resolvents. As in `Perturbative/Kernel.lean`, the guarantee is a use-site one:
`ModelKernelBound` and `eps0` are in the transitive closure through `Resolvent/Reduction`, and what
rules out a bridge is that the two kernel hypotheses are provably incompatible.
-/

open MeasureTheory CylinderFourier PeriodicBox

namespace Volterra.Resolvent

/-! ## The elementary exponential integrals -/

/-- `∫_{(0,t]} e^{-aτ} dτ = (1 − e^{-at})/a` for `a > 0`, `t ≥ 0`, by the fundamental theorem of
calculus for the primitive `τ ↦ −e^{-aτ}/a`. -/
theorem integral_exp_neg_mul_Ioc {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (∫ τ in Set.Ioc (0 : ℝ) t, Real.exp (-(a * τ))) = (1 - Real.exp (-(a * t))) / a := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ : ℝ => -(Real.exp (-(a * τ)) / a)) (Real.exp (-(a * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun τ : ℝ => -(a * τ)) (-a) x := by
      simpa using ((hasDerivAt_id x).const_mul a).neg
    have h2 : HasDerivAt (fun τ : ℝ => Real.exp (-(a * τ))) (Real.exp (-(a * x)) * -a) x :=
      (Real.hasDerivAt_exp _).comp x h1
    have h3 := (h2.div_const a).neg
    convert h3 using 1
    field_simp
  have hint : IntervalIntegrable (fun τ : ℝ => Real.exp (-(a * τ))) volume 0 t := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, mul_zero, neg_zero, Real.exp_zero]
  ring

/-- The bound the contraction spends: `∫_{(0,t]} e^{-a(t−τ)} dτ ≤ a⁻¹` for `a > 0`, `t ≥ 0`.

The substitution `σ = t − τ` is `intervalIntegral.integral_comp_sub_left`; the resulting
`(1 − e^{-at})/a` is at most `1/a` because the exponential is positive. -/
theorem integral_exp_neg_mul_sub_Ioc_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (∫ τ in Set.Ioc (0 : ℝ) t, Real.exp (-(a * (t - τ)))) ≤ a⁻¹ := by
  have hcomp : (∫ τ in Set.Ioc (0 : ℝ) t, Real.exp (-(a * (t - τ))))
      = ∫ x in Set.Ioc (0 : ℝ) t, Real.exp (-(a * x)) := by
    rw [← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht]
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
      (fun u : ℝ => Real.exp (-(a * u))) t
    rw [show t - t = (0 : ℝ) by ring, show t - 0 = t by ring] at h
    exact h
  rw [hcomp, integral_exp_neg_mul_Ioc ha ht, div_le_iff₀ ha, inv_mul_cancel₀ ha.ne']
  linarith [Real.exp_pos (-(a * t))]

/-! ## Two generic facts about the causal convolution -/

/-- The causal integrand of a pair that is **bounded on `[0,∞)`** is integrable on `(0,t]`: the
interval has finite measure and the integrand is measurable and bounded by `A·C` there. -/
theorem integrableOn_shift_mul_of_bounded {a c : ℝ → ℂ} {A C t : ℝ}
    (ha : Measurable a) (hc : Measurable c)
    (haB : ∀ s : ℝ, 0 ≤ s → ‖a s‖ ≤ A) (hcB : ∀ s : ℝ, 0 ≤ s → ‖c s‖ ≤ C) :
    IntegrableOn (fun τ => a (t - τ) * c τ) (Set.Ioc 0 t) := by
  have hA : (0 : ℝ) ≤ A := le_trans (norm_nonneg _) (haB 0 le_rfl)
  have hC : (0 : ℝ) ≤ C := le_trans (norm_nonneg _) (hcB 0 le_rfl)
  refine Measure.integrableOn_of_bounded (M := A * C) measure_Ioc_lt_top.ne
    (((ha.comp (measurable_const.sub measurable_id)).mul hc).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have h1 : ‖a (t - τ)‖ ≤ A := haB _ (by linarith [hτ.2])
  have h2 : ‖c τ‖ ≤ C := hcB _ hτ.1.le
  rw [norm_mul]
  exact mul_le_mul h1 h2 (norm_nonneg _) hA

/-- **The causal convolution is linear in its first slot**, at a point where both causal
integrands are integrable. Only the difference is needed here (`eq:P10a-homog`: the two resolvent
identities are subtracted). -/
theorem causalConv_sub_of_integrableOn {a b c : ℝ → ℂ} {t : ℝ}
    (ha : IntegrableOn (fun τ => a (t - τ) * c τ) (Set.Ioc 0 t))
    (hb : IntegrableOn (fun τ => b (t - τ) * c τ) (Set.Ioc 0 t)) :
    causalConv (fun s => a s - b s) c t = causalConv a c t - causalConv b c t := by
  rw [causalConv_def, causalConv_def, causalConv_def, ← integral_sub ha hb]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ _ => ?_
  ring

/-! ## The contraction step -/

/-- **One contraction step** (`eq:P10a-uniq-ineq`). If `‖K s‖ ≤ βe^{-αs}` on `[0,∞)` and
`‖D‖ ≤ C` a.e. on `(0,∞)`, then

`‖(D ∗ K)(t)‖ ≤ (β/α)·C`  for every `t ≥ 0`.

The a.e. hypothesis is on `D` restricted to `(0,∞)`, and it is used **through the commuted
convolution** `D ∗ K = K ∗ D` (`causalConv_comm`, pointwise and hypothesis-free): in that spelling
the `D` factor is evaluated at the integration variable `τ ∈ (0,t] ⊆ (0,∞)`, so no null set has to
be transported through `τ ↦ t − τ`. -/
theorem norm_causalConv_le_of_ae_bound {D K : ℝ → ℂ} {C beta alpha t : ℝ}
    (hDm : Measurable D) (hKm : Measurable K) (halpha : 0 < alpha) (hbeta : 0 ≤ beta)
    (hC : 0 ≤ C) (hKb : ∀ s : ℝ, 0 ≤ s → ‖K s‖ ≤ beta * Real.exp (-(alpha * s)))
    (hDb : ∀ᵐ τ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖D τ‖ ≤ C) (ht : 0 ≤ t) :
    ‖causalConv D K t‖ ≤ beta / alpha * C := by
  have hgcont : Continuous fun τ : ℝ => beta * C * Real.exp (-(alpha * (t - τ))) := by fun_prop
  have hg : IntegrableOn (fun τ : ℝ => beta * C * Real.exp (-(alpha * (t - τ))))
      (Set.Ioc 0 t) := hgcont.integrableOn_Ioc
  have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ioi (0 : ℝ) := fun x hx => hx.1
  have hle : ∀ᵐ τ ∂(volume.restrict (Set.Ioc (0 : ℝ) t)),
      ‖K (t - τ)‖ * ‖D τ‖ ≤ beta * C * Real.exp (-(alpha * (t - τ))) := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hDb,
      ae_restrict_mem measurableSet_Ioc] with τ hτC hτ
    have h1 : ‖K (t - τ)‖ ≤ beta * Real.exp (-(alpha * (t - τ))) := hKb _ (by linarith [hτ.2])
    calc ‖K (t - τ)‖ * ‖D τ‖
        ≤ (beta * Real.exp (-(alpha * (t - τ)))) * C :=
          mul_le_mul h1 hτC (norm_nonneg _) (mul_nonneg hbeta (Real.exp_pos _).le)
      _ = beta * C * Real.exp (-(alpha * (t - τ))) := by ring
  have hbd := norm_causalConv_le_ae hKm hDm hg hle
  rw [causalConv_comm D K t]
  refine hbd.trans ?_
  rw [MeasureTheory.integral_const_mul]
  calc beta * C * ∫ τ in Set.Ioc (0 : ℝ) t, Real.exp (-(alpha * (t - τ)))
      ≤ beta * C * alpha⁻¹ :=
        mul_le_mul_of_nonneg_left (integral_exp_neg_mul_sub_Ioc_le halpha ht)
          (mul_nonneg hbeta hC)
    _ = beta / alpha * C := by rw [div_eq_mul_inv]; ring

/-! ## The abstract uniqueness core -/

/-- **`thm:P10a-uniqueness`, abstract core.** A *bounded* measurable solution of the homogeneous
causal equation

`D(t) = (D ∗ K)(t)`  for a.e. `t > 0`

vanishes almost everywhere on `(0,∞)`, provided `‖K t‖ ≤ βe^{-αt}` on `[0,∞)` with
`0 ≤ β < α`.

Route: `norm_causalConv_le_of_ae_bound` turns an a.e. bound `‖D‖ ≤ C` into the a.e. bound
`‖D‖ ≤ (β/α)C`, so the pointwise bound `N` of the hypothesis `hDb` iterates to
`‖D t‖ ≤ (β/α)^n N` for a.e. `t`, for every `n`. Countably many a.e. statements intersect
(`ae_all_iff`), and `(β/α)^n → 0` because `β/α < 1`.

Regime: `α > 0` and `0 ≤ β < α` — the smallness `eq:P10a-star` enters only through `β < α`, and
nothing here mentions a frequency, a lattice or a PDE. -/
theorem eq_zero_ae_of_causal_fixed_point {D K : ℝ → ℂ} {N beta alpha : ℝ}
    (hDm : Measurable D) (hKm : Measurable K) (halpha : 0 < alpha) (hbeta : 0 ≤ beta)
    (hlt : beta < alpha) (hKb : ∀ t : ℝ, 0 ≤ t → ‖K t‖ ≤ beta * Real.exp (-(alpha * t)))
    (hDb : ∀ t : ℝ, 0 ≤ t → ‖D t‖ ≤ N)
    (hD : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), D t = causalConv D K t) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), D t = 0 := by
  have hq0 : (0 : ℝ) ≤ beta / alpha := div_nonneg hbeta halpha.le
  have hq1 : beta / alpha < 1 := (div_lt_one halpha).mpr hlt
  have hN : (0 : ℝ) ≤ N := le_trans (norm_nonneg _) (hDb 0 le_rfl)
  have key : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖D t‖ ≤ (beta / alpha) ^ n * N := by
    intro n
    induction n with
    | zero =>
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simpa using hDb t (le_of_lt ht)
    | succ n ih =>
        filter_upwards [hD, ae_restrict_mem measurableSet_Ioi] with t hEq ht
        have hCnn : (0 : ℝ) ≤ (beta / alpha) ^ n * N := mul_nonneg (pow_nonneg hq0 n) hN
        have h := norm_causalConv_le_of_ae_bound hDm hKm halpha hbeta hCnn hKb ih
          (le_of_lt ht)
        rw [hEq]
        calc ‖causalConv D K t‖ ≤ beta / alpha * ((beta / alpha) ^ n * N) := h
          _ = (beta / alpha) ^ (n + 1) * N := by ring
  filter_upwards [ae_all_iff.mpr key] with t ht
  have hlim : Filter.Tendsto (fun n : ℕ => (beta / alpha) ^ n * N) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const N
  exact norm_le_zero_iff.mp (ge_of_tendsto' hlim ht)

/-! ## From almost everywhere to everywhere, on `[0,∞)` -/

/-- **The a.e.-to-everywhere upgrade GATE-B/CONT spends.** Two functions continuous on `[0,∞)`
that agree almost everywhere on `(0,∞)` agree at every `t ≥ 0`.

`Set.EqOn.of_subset_closure` needs `[0,∞) ⊆ closure {t > 0 | f t = g t}`, which is proved by a
measure argument rather than a topological one: if some `(t₀, t₀+ε)` missed the agreement set it
would sit inside a Lebesgue-null set while having measure `ε > 0`. -/
theorem eq_of_ae_eq_of_continuousOn {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), f t = g t) :
    ∀ t : ℝ, 0 ≤ t → f t = g t := by
  classical
  have hnull : volume {t : ℝ | 0 < t ∧ f t ≠ g t} = 0 := by
    have h := (ae_restrict_iff' measurableSet_Ioi).mp hae
    rw [MeasureTheory.ae_iff] at h
    refine measure_mono_null (fun x hx => ?_) h
    exact fun hcon => hx.2 (hcon (Set.mem_Ioi.mpr hx.1))
  have hdense : Set.Ici (0 : ℝ) ⊆ closure {t : ℝ | 0 < t ∧ f t = g t} := by
    intro t0 ht0
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hex : ∃ x ∈ Set.Ioo t0 (t0 + ε), f x = g x := by
      by_contra hcon
      have hsubset : Set.Ioo t0 (t0 + ε) ⊆ {t : ℝ | 0 < t ∧ f t ≠ g t} := fun x hx =>
        ⟨lt_of_le_of_lt ht0 hx.1, fun hfg => hcon ⟨x, hx, hfg⟩⟩
      have hle : volume (Set.Ioo t0 (t0 + ε)) ≤ volume {t : ℝ | 0 < t ∧ f t ≠ g t} :=
        measure_mono hsubset
      rw [hnull, Real.volume_Ioo] at hle
      simp only [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
      linarith
    obtain ⟨x, hx, hfg⟩ := hex
    refine ⟨x, ⟨lt_of_le_of_lt ht0 hx.1, hfg⟩, ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.1])]
    linarith [hx.2]
  exact fun t ht =>
    Set.EqOn.of_subset_closure (fun _ hx => hx.2) hf hg (fun _ hx => le_of_lt hx.1) hdense ht

/-! ## `thm:P10a-uniqueness` at the P10 kernel -/

variable {d : ℕ}

/-- **`thm:P10a-uniqueness`, the form derivable from `ass:P10a-resolvent` alone.** Two objects
satisfying `ass:P10a-resolvent` at the kernel `def:P10a-Kern` — each measurable in `t`, each
`|k|^{-1}`-bounded with its own constants `C_Rᵢ` and its own rate `γᵢ > 0`, each solving the
resolvent identity a.e. — agree **almost everywhere on `(0,∞)`**, at every nonzero mode.

Route: at a fixed `k ≠ 0` the difference `D = R₁(·,k) − R₂(·,k)` is bounded by
`(C_R¹+C_R²)|k|^{-1}` (both `ResDecay` bounds, exponentials `≤ 1`), and subtracting the two
resolvent identities makes it a solution of the homogeneous equation `D = D ∗ K`
(`causalConv_sub_of_integrableOn`; both causal integrands are bounded on a finite interval, hence
integrable). `eq_zero_ae_of_causal_fixed_point` then applies at `β = κ₀|k|^{-1}`,
`α = (λ₀/2)|k|`, where the contraction hypothesis `β < α` is exactly the smallness threshold
`eq:P10a-star` combined with `1 ≤ |k|`: `κ₀ < λ₀/2` is `gammaRes_pos`, and
`|k|^{-1} ≤ 1 ≤ |k|` closes the gap. This is the source's own observation
(`rem:P10a-uniq-scope`) that `β/α = κ₀/(μ|k|²)` is the *same* quantity `eq:P10a-star` was chosen
to make `< 1`.

Faithfulness: the conclusion is equality **almost everywhere** on `(0,∞)`, not at every `t ≥ 0`
as `thm:P10a-uniqueness` states. The source's pointwise claim is not derivable, because clause
(ii) of `ass:P10a-resolvent` is an almost-everywhere identity and clause (i) is a bound, so
modifying a resolvent on a Lebesgue-null set preserves both clauses. See
`perturbativeRes_unique_of_continuousOn` for the pointwise form and the module docstring for
finding M1.

A second, smaller divergence: the source fixes one mode `k` and takes `Res₁, Res₂ : [0,∞) → ℂ`
satisfying the two clauses *at that mode*, whereas the hypotheses here are the landed all-modes
predicates `ResDecay`/`ResIdent`, so the two clauses are assumed at **every** nonzero mode. That
is formally more than the source asks (and the conclusion is correspondingly stated for every
nonzero mode); it costs nothing at the intended call site, where the pair comes from
`thm_P10a_existence`, which supplies the all-modes form. -/
theorem perturbativeRes_unique_ae {W : LatticeVec d → ℂ}
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} {C_W gammaW lam0 C_f0 : ℝ}
    (hC_W : 0 ≤ C_W) (hgammaW : 1 ≤ gammaW) (hC_f0 : 0 ≤ C_f0) (hlam0 : 0 < lam0)
    (hf0m : Measurable f0hat)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gammaW)))
    (hf0 : ∀ η : EuclideanSpace ℝ (Fin d), ‖f0hat η‖ ≤ C_f0 * Real.exp (-(lam0 * ‖η‖)))
    (hstar : C_W * C_f0 < Real.exp 1 * lam0 ^ 2 / 4)
    {Res1 Res2 : ℝ → LatticeVec d → ℂ} {C_R1 C_R2 gamma1 gamma2 : ℝ}
    (hm1 : ∀ k : LatticeVec d, Measurable fun t => Res1 t k)
    (hm2 : ∀ k : LatticeVec d, Measurable fun t => Res2 t k)
    (hgam1 : 0 < gamma1) (hgam2 : 0 < gamma2)
    (hRd1 : ResDecay Res1 C_R1 gamma1) (hRd2 : ResDecay Res2 C_R2 gamma2)
    (hRi1 : ResIdent (kernP10 W f0hat) Res1) (hRi2 : ResIdent (kernP10 W f0hat) Res2) :
    ∀ k : LatticeVec d, k ≠ 0 →
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), Res1 t k = Res2 t k := by
  intro k hk
  have hkap1 : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hkap0 : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le zero_lt_one hkap1
  have hinv1 : (latticeNorm k)⁻¹ ≤ 1 := by
    have h := one_div_le_one_div_of_le zero_lt_one hkap1
    simpa using h
  have hk0nn : (0 : ℝ) ≤ kappa0 C_W C_f0 lam0 := kappa0_nonneg hC_W hC_f0 hlam0
  have hbeta : (0 : ℝ) ≤ kappa0 C_W C_f0 lam0 * (latticeNorm k)⁻¹ :=
    mul_nonneg hk0nn (inv_nonneg.mpr hkap0.le)
  have halpha : (0 : ℝ) < lam0 / 2 * latticeNorm k := mul_pos (by linarith) hkap0
  -- `β < α`: this is `eq:P10a-star` (through `gammaRes_pos`) plus `|k|^{-1} ≤ 1 ≤ |k|`
  have hkaplt : kappa0 C_W C_f0 lam0 < lam0 / 2 := by
    have h := gammaRes_pos (C_W := C_W) (C_f0 := C_f0) hlam0 hstar
    rw [gammaRes_eq_sub] at h
    linarith
  have hlt : kappa0 C_W C_f0 lam0 * (latticeNorm k)⁻¹ < lam0 / 2 * latticeNorm k := by
    have h1 : kappa0 C_W C_f0 lam0 * (latticeNorm k)⁻¹ ≤ kappa0 C_W C_f0 lam0 := by
      simpa using mul_le_mul_of_nonneg_left hinv1 hk0nn
    have h2 : lam0 / 2 ≤ lam0 / 2 * latticeNorm k := by nlinarith
    linarith
  -- the kernel's majorant, and its constant weakening
  have hKb : ∀ s : ℝ, 0 ≤ s → ‖kernP10 W f0hat s k‖
      ≤ kappa0 C_W C_f0 lam0 * (latticeNorm k)⁻¹
        * Real.exp (-(lam0 / 2 * latticeNorm k * s)) :=
    fun s hs => norm_kernP10_le hC_W hgammaW hC_f0 hlam0 hW hf0 hk hs
  have hKconst : ∀ s : ℝ, 0 ≤ s → ‖kernP10 W f0hat s k‖
      ≤ kappa0 C_W C_f0 lam0 * (latticeNorm k)⁻¹ := by
    intro s hs
    have hexp : Real.exp (-(lam0 / 2 * latticeNorm k * s)) ≤ 1 := by
      have hnn : (0 : ℝ) ≤ lam0 / 2 * latticeNorm k * s :=
        mul_nonneg (mul_nonneg (by linarith) hkap0.le) hs
      simpa using Real.exp_le_exp.mpr (by linarith : -(lam0 / 2 * latticeNorm k * s) ≤ 0)
    calc ‖kernP10 W f0hat s k‖
        ≤ kappa0 C_W C_f0 lam0 * (latticeNorm k)⁻¹
          * Real.exp (-(lam0 / 2 * latticeNorm k * s)) := hKb s hs
      _ ≤ kappa0 C_W C_f0 lam0 * (latticeNorm k)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp hbeta
      _ = kappa0 C_W C_f0 lam0 * (latticeNorm k)⁻¹ := mul_one _
  -- each resolvent is `C_R|k|^{-1}`-bounded on `[0,∞)`: this is where `0 < γᵢ` is spent
  have hResB : ∀ (Res : ℝ → LatticeVec d → ℂ) (C_R gam : ℝ), 0 < gam → ResDecay Res C_R gam →
      ∀ s : ℝ, 0 ≤ s → ‖Res s k‖ ≤ C_R * (latticeNorm k)⁻¹ := by
    intro Res C_R gam hgam hRd s hs
    have hCnn : (0 : ℝ) ≤ C_R * (latticeNorm k)⁻¹ :=
      mul_nonneg (hRd.const_nonneg hk) (inv_nonneg.mpr hkap0.le)
    have hexp : Real.exp (-(gam * latticeNorm k * s)) ≤ 1 := by
      have hnn : (0 : ℝ) ≤ gam * latticeNorm k * s :=
        mul_nonneg (mul_nonneg hgam.le hkap0.le) hs
      simpa using Real.exp_le_exp.mpr (by linarith : -(gam * latticeNorm k * s) ≤ 0)
    calc ‖Res s k‖
        ≤ C_R * (latticeNorm k)⁻¹ * Real.exp (-(gam * latticeNorm k * s)) := hRd k hk s hs
      _ ≤ C_R * (latticeNorm k)⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp hCnn
      _ = C_R * (latticeNorm k)⁻¹ := mul_one _
  have hint1 : ∀ t : ℝ, IntegrableOn
      (fun τ => Res1 (t - τ) k * kernP10 W f0hat τ k) (Set.Ioc 0 t) := fun t =>
    integrableOn_shift_mul_of_bounded (hm1 k) (measurable_kernP10 W hf0m k)
      (hResB Res1 C_R1 gamma1 hgam1 hRd1) hKconst
  have hint2 : ∀ t : ℝ, IntegrableOn
      (fun τ => Res2 (t - τ) k * kernP10 W f0hat τ k) (Set.Ioc 0 t) := fun t =>
    integrableOn_shift_mul_of_bounded (hm2 k) (measurable_kernP10 W hf0m k)
      (hResB Res2 C_R2 gamma2 hgam2 hRd2) hKconst
  -- `eq:P10a-homog`: the difference solves the homogeneous causal equation
  have hD : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), Res1 t k - Res2 t k
      = causalConv (fun s => Res1 s k - Res2 s k) (fun s => kernP10 W f0hat s k) t := by
    filter_upwards [hRi1 k hk, hRi2 k hk] with t h1 h2
    rw [causalConv_sub_of_integrableOn (hint1 t) (hint2 t), causalConv_def, causalConv_def, h1, h2]
    ring
  have hDb : ∀ t : ℝ, 0 ≤ t → ‖Res1 t k - Res2 t k‖
      ≤ C_R1 * (latticeNorm k)⁻¹ + C_R2 * (latticeNorm k)⁻¹ := by
    intro t ht
    calc ‖Res1 t k - Res2 t k‖ ≤ ‖Res1 t k‖ + ‖Res2 t k‖ := norm_sub_le _ _
      _ ≤ C_R1 * (latticeNorm k)⁻¹ + C_R2 * (latticeNorm k)⁻¹ :=
          add_le_add (hResB Res1 C_R1 gamma1 hgam1 hRd1 t ht)
            (hResB Res2 C_R2 gamma2 hgam2 hRd2 t ht)
  have hzero := eq_zero_ae_of_causal_fixed_point (D := fun s => Res1 s k - Res2 s k)
    (K := fun s => kernP10 W f0hat s k) ((hm1 k).sub (hm2 k))
    (measurable_kernP10 W hf0m k) halpha hbeta hlt hKb hDb hD
  filter_upwards [hzero] with t ht
  exact sub_eq_zero.mp ht

/-- **`thm:P10a-uniqueness`.** The source's own conclusion: two objects satisfying
`ass:P10a-resolvent` at the kernel `def:P10a-Kern` are equal at **every** `t ≥ 0`, at a fixed
nonzero mode — under the **added** hypothesis that both are continuous on `[0,∞)`.

`perturbativeRes_unique_ae` gives a.e. equality on `(0,∞)`; `eq_of_ae_eq_of_continuousOn` upgrades
it, the agreement set being dense in `[0,∞)` because its complement there is Lebesgue-null.

Faithfulness: this matches the source's pointwise conclusion **only under an added continuity
hypothesis on both resolvents**, which `ass:P10a-resolvent` does not carry. There is no branch
that reproduces the source's statement at the source's hypotheses — the pointwise claim is false
at them (module docstring, finding M1). Human gate GATE-B answered CONT (2026-08-19): keep the
literal conclusion, disclose the hypothesis
(`_formalization/deferrals.yaml#MATH-P10a-uniqueness-ae`). It also inherits
`perturbativeRes_unique_ae`'s second divergence: the two clauses are assumed at every nonzero mode
rather than only at the fixed `k` the source works at. -/
theorem perturbativeRes_unique_of_continuousOn {W : LatticeVec d → ℂ}
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} {C_W gammaW lam0 C_f0 : ℝ}
    (hC_W : 0 ≤ C_W) (hgammaW : 1 ≤ gammaW) (hC_f0 : 0 ≤ C_f0) (hlam0 : 0 < lam0)
    (hf0m : Measurable f0hat)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gammaW)))
    (hf0 : ∀ η : EuclideanSpace ℝ (Fin d), ‖f0hat η‖ ≤ C_f0 * Real.exp (-(lam0 * ‖η‖)))
    (hstar : C_W * C_f0 < Real.exp 1 * lam0 ^ 2 / 4)
    {Res1 Res2 : ℝ → LatticeVec d → ℂ} {C_R1 C_R2 gamma1 gamma2 : ℝ}
    (hm1 : ∀ k : LatticeVec d, Measurable fun t => Res1 t k)
    (hm2 : ∀ k : LatticeVec d, Measurable fun t => Res2 t k)
    (hgam1 : 0 < gamma1) (hgam2 : 0 < gamma2)
    (hRd1 : ResDecay Res1 C_R1 gamma1) (hRd2 : ResDecay Res2 C_R2 gamma2)
    (hRi1 : ResIdent (kernP10 W f0hat) Res1) (hRi2 : ResIdent (kernP10 W f0hat) Res2)
    {k : LatticeVec d} (hk : k ≠ 0)
    (hc1 : ContinuousOn (fun t => Res1 t k) (Set.Ici 0))
    (hc2 : ContinuousOn (fun t => Res2 t k) (Set.Ici 0)) :
    ∀ t : ℝ, 0 ≤ t → Res1 t k = Res2 t k :=
  eq_of_ae_eq_of_continuousOn hc1 hc2
    (perturbativeRes_unique_ae hC_W hgammaW hC_f0 hlam0 hf0m hW hf0 hstar hm1 hm2 hgam1 hgam2
      hRd1 hRd2 hRi1 hRi2 k hk)

end Volterra.Resolvent
