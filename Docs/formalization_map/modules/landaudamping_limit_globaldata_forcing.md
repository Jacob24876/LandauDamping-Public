---
module_path: LandauDamping/Limit/GlobalData/Forcing.lean
import_path: LandauDamping.Limit.GlobalData.Forcing
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p09-energy-bootstrap-improvement
tags:
  - landau-damping
  - p22
  - global-data
  - forcing
  - commutator
  - gevrey
  - summability
---

# `LandauDamping/Limit/GlobalData/Forcing.lean`

P22 **Layer D item D1**, two of the three clauses `Limit.forcingPre_of_solution` still owes at the
constructed solution: `habs` and `hfinD`.

## Main theorems

- `summable_sum_norm_bareFieldCoeff` — the field row `∑_j‖Ê(t,ℓ)_j‖` is `ℓ¹` in the mode.
- `norm_commCoeff_symbolB_le_outer` — a crude pointwise majorant for the commutator coefficient,
  depending on the **outer** frequency alone.
- `exists_norm_gevreyMul_mul_commCoeff_exp_le` — the pairing integrand's stretched-exponential
  majorant in the outer frequency, hoisted out of the theorem below at the P22 Layer E landing.
- `summable_norm_integral_comm_pairing` — `habs` at a single time and a single moment.
- `habs_of_solution` — `Limit.forcingPre_of_solution`'s `habs` slot.
- `hfinD_of_solution` — `Limit.forcingPre_of_solution`'s `hfinD` slot.

## Mathematical role

`Limit.forcingPre_of_solution` (P21 Part B, repaired by P22 Layer B) **is**
`GlobalData09.forcingPre` character for character, but it is stated for an arbitrary coefficient
family satisfying six standing clauses `hρ`, `hmw`, `habs`, `hfinE`, `hfinD`, `hbg`. Three of the
six are not among what `Limit.exists_regProfileSolution_globalData13_unconditional` (Layer A)
delivers — that is exactly the gap `MATH-P21-globaldata09-inhabitation` clause (ii) names. This
module discharges two; the third, `hbg`, is `Limit/GlobalData/Background.lean`.

**`hfinD` is the dissipation-order finiteness, and it was mispriced.** Layer A's seventh conclusion
gives `weightedCoeffSq ≠ ⊤` at the **energy** order `σ + 1`; the dissipation slot is at
`σ + s/2 + 1`. Monotonicity in the order runs the wrong way (the weight *grows* with the order), so
the energy clause cannot supply it. The blueprint asserted it was "free from C1 at `μ := lam P tau`,
because C1's order is a parameter"; C1's order is **pinned** at `σ + 1` and only its radius is free.
The repair is `Limit.weightedCoeffSq_ne_top_of_everyRadius`
(`Limit/GlobalData/ModulusSameExponent.lean`), a ~20-line reduction of C1 to a free order.
Everything else about the item is as planned, with one change made by R2 Stage B: what makes every
order and every radius admissible is now the datum's **every-radius** Gevrey envelope at the single
exponent `P.s` (`Limit.GevBoundEveryRadius`), not the exponent gap `P.s < P.sstar` -- which is
false to rely on at `P.sstar = P.s` (`MATH-MAIN-same-exponent`). `hfinD` is still a two-line
consequence of the same envelope.

**`habs` is what stops `Limit.coeffPairing` from being junk.** That pairing is a `tsum` of Bochner
integrals, so on a non-absolutely-convergent mode family it takes Mathlib's value `0` and every
estimate with it on the left of a chain is *false*, not vacuous — the reason
`Limit.ofReal_abs_re_coeffPairing_le` carries the same hypothesis and says so in its own docstring.
At the constructed solution it follows from the Gevrey envelope alone, in four steps:

1. the commutator's `ℓ`-sum is dominated termwise by the field's `ℓ¹` mass, which is finite by
   `Limit.latticeFactorL1_le` — the order-`1` Sobolev–Gevrey weight is `≥ 1`, so the bare field row
   is dominated by the lattice factor it sits inside;
2. the weight difference is split crudely, `|𝖡(X) − 𝖡(Y)| ≤ 𝖡(X) + 𝖡(Y)`, and the streaming symbol
   is priced at `(1+|t|)⟨X⟩` (`Limit.norm_dtSymbol_le`);
3. the shifted datum is bounded two ways — `‖ŵ(Y)‖ ≤ G` and `𝖡(Y)‖ŵ(Y)‖ ≤ K₀` — which is what
   leaves a majorant of the outer variable alone;
4. pairing that against the energy carrier `𝖡ŵ` produces the Sobolev orders `2σ+3` (at the doubled
   radius `2λ(t)`) and `σ+2`, at which
   `Limit.exists_sobolevGevreyWeight_everyRadius_exp_le` returns a stretched-exponential
   majorant, and `Limit.tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top` sums it.

**No region decomposition appears anywhere in this file**, and none is needed. `habs` is a
qualitative statement, so step 2's split — which discards every gain `eq:P08-main` is built on and
would be hopeless there — costs nothing here. That is the reason this item is ~350 lines rather
than a second copy of `Limit/Forcing/`.

## Compatibility notes

- **`hgev` is taken per-`(t, α)`**, with no uniformity in the time or the multi-index. That is the
  weakest form that works and it is exactly what Layer A delivers, whose Gevrey constant is
  `tau`-graded and admits no `tau`-uniform form (`DEC-P22-layerA-gevrey-constant-graded`,
  `MATH-P20-gevrey-upgrade`). Layer C's `hgev` is *window*-uniform because its
  dominated-convergence argument needs one majorant per window; nothing here does, so nothing here
  asks for one.
- **R2 Stage B retyped the datum hypothesis** from the existential single-radius shape
  `∃ lam' G, 0 < lam' ∧ GevBound lam' P.sstar G …` to `Limit.GevBoundEveryRadius P.s …` — an
  envelope at *every* radius, at the single exponent `P.s`, which is what
  `Limit.gevBound_sepsMoment` gives an `S_ε`-regularized moment family for free. The old shape is
  not lost: `Limit.gevBoundEveryRadius_of_gevBound_sstar` converts it, so the new hypothesis is
  strictly weaker. The reason for the change is that the workhorse the old shape fed
  (`Limit.exists_sobolevGevreyWeight_gevBound_exp_le`) is **false** at `P.sstar = P.s`
  (`MATH-MAIN-same-exponent`), and every object this module is applied to is regularized anyway.
  The conclusions' margins moved from `λ'/4` to the full `λ'`, since `λ'` is now a free parameter
  of the statement rather than a radius read off the datum.
- **`summable_norm_integral_comm_pairing` carries no sign condition on `t`.** The forward half-line
  in the two quantified clauses is `Limit.forcingPre_of_solution`'s own interval, inherited, not
  something the estimate needs.
- **The pointwise majorant is a public theorem since the P22 Layer E landing.** It used to be a
  `have hptw` inside `summable_norm_integral_comm_pairing`'s proof;
  `Limit.ShearCancelLicence`'s `hIC` slot needs it pointwise, so it was hoisted to
  `exists_norm_gevreyMul_mul_commCoeff_exp_le` and the theorem re-pointed at it. **The theorem's
  statement is unchanged**, and the four steps described above are now that lemma's proof.
- **Everything crosses through `[0,∞]`.** The Bochner integral inside the norm is bounded by its own
  `∫⁻` of enorms (`MeasureTheory.enorm_integral_le_lintegral_enorm`), which is total, so no fibrewise
  integrability is assumed; the descent to a real `Summable` is `ENNReal.summable_toReal`.
- **`γ_W ≥ 0` suffices here**, where `Limit.forcingPre_of_solution` itself asks `γ_W ≥ 1`. Only
  `Limit.latticeFactorL1_le` is read, and its own side condition is `0 ≤ γ_W`; the stronger
  hypothesis is spent by `Limit.latticeFactorL2_le` inside `eq:P08-main`, which this module does not
  touch.

## Downstream users

None yet. The consumer is P22 Layer F's `GlobalData09` assembly, which will feed
`habs_of_solution` and `hfinD_of_solution` into `Limit.forcingPre_of_solution` alongside
`Limit.hbg_of_solution`, Layer A's `hfinE` and the solution's own measurability.

**UPDATED at the P23 Layer J landing (2026-08-30).** This section's "none yet" is no longer
true: `Limit.globalData13_of_solution` (`Limit/GlobalData/Data13.lean`),
`Limit.exists_globalData_of_classes` (`.../Assembly.lean`) and
`Limit.global_bound_of_classes` (`.../Headline.lean`) are live consumers of this module,
directly or through one hop. `thm:P14-main` now holds at a constructed solution with no
`GlobalData` hypothesis; what it still carries is the four analytic licences of
`DEC-P23-headline-licences` and the fixed regularization parameter.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **No `alignment:` rows.** Both declarations are *hypothesis slots* of
  `Limit.forcingPre_of_solution` and carry no label of their own; `eq:P09-pointwise`'s row sits on
  `landaudamping_limit_forcing_assembly.md`, where the theorem they feed is stated. The two labels
  the blueprint's item D1 carries — `eq:P07-Theta0` and `ass:P07-R` — belong to the third clause and
  have their rows on `landaudamping_limit_globaldata_background.md`.
- **`MATH-P21-globaldata09-inhabitation` is restated by this landing, not closed.** Its clause (ii)
  is discharged here and in `Limit/GlobalData/Background.lean` — all three owed clauses now exist as
  theorems at the constructed solution, and the composition typechecks — but its clauses (i) and
  (iii) stand: `GlobalData09.energy`, the six integrability clauses and the still-unbuilt term of
  `GlobalData09` are P22 items D3, D4 and F.
- **`HYG-axioms-audit-hard-cap`** — these declarations are not added to `Meta/AxiomsAudit.lean`,
  for the same reason P22 Layers A and C did not add theirs.
