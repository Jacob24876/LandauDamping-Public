---
module_path: LandauDamping/Limit/GlobalData/Background.lean
import_path: LandauDamping.Limit.GlobalData.Background
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p07-energy-linear-background
alignment:
  - label: eq:P07-Theta0
    declaration: thetaZeroSq_equilibriumFibre_ne_top
    status: partial
    divergence: "(F0b)'s finiteness `Theta^0 < infinity`, in the per-index `!= top` form on the
      `ENNReal` layer that this repository states it in (`Background.thetaZeroSq`, so that the
      junk value of the real `Background.ThetaZero` cannot make a bound on it vacuous), PROVED
      from the equilibrium's Gevrey envelope rather than assumed. Narrower than the display in one
      recorded way: the family the maximum runs over is the equilibrium's own coefficient fibres
      `f0 beta 0 (.)` rather than the classical derivatives `partial^beta_xi hat(f0)` the display
      names. At any `Limit.IsVelocityMomentFamily` -- which `Limit.EquilibriumClass.hf0vel` and
      `Limit.MomentData.hf0vel` both supply, so every consumer has one -- the two families agree
      up to unimodular factors `i^{|beta|}` and hence have the SAME `Background.thetaZeroSq`, but
      that identification is not made in this module and no declaration here depends on it."
  - label: ass:P07-R
    declaration: hbg_of_solution
    status: partial
    divergence: "The profile block of `prop:P07-bg-quantified` -- (R)'s solution-side clause plus
      `eq:P07-Theta-alpha`'s budget and the pointwise domination -- supplied at the constructed
      solution's own background term `Limit.regBg eps W t (A t 0) (Limit.gradVCoeff f0 alpha)`.
      Narrower than the assumption in two recorded ways. (a) (R) has two halves and only one of
      them is supplied: the density half `||A rho_eps(t)||_{l^2_k} < infinity` is
      `Limit.forcingPre_of_solution`'s SEPARATE `hrho` slot and is not supplied by this
      declaration. (b) The solution half is delivered in the shape
      `Limit.forcingPre_of_solution` asks for -- a.e.-strong measurability of the coefficient
      field together with `MemLp (Background.weightedField ...) 2`, i.e.
      `def:P07-mult-domain`'s '`B v^alpha f_eps(t)` is defined' -- rather than as the unweighted
      `v^alpha f_eps(t) in L^2` the assumption states first; the two are equivalent given the
      weight's lower bound `1`, but the equivalence is not proved here and the weighted form is
      the one every consumer reads."
tags:
  - landau-damping
  - p22
  - global-data
  - background
  - equilibrium
  - profile
  - cauchy-schwarz
---

# `LandauDamping/Limit/GlobalData/Background.lean`

P22 **Layer D item D1**, third clause: `prop:P07-bg-quantified`'s profile block, at the constructed
solution's own background term.

## Main definitions

- `equilibriumFibre` — the equilibrium's velocity fibre family `β ↦ f⁰_β(0, ·)`.
- `bgThetaZero` — `eq:P07-Theta0`'s budget `Θ⁰` at that family; bound outside every time and every
  multi-index.
- `bgProfileFamily` — the `−i`-twisted fibre family at a fixed multi-index.

## Main theorems

- `bgThetaZero_nonneg` — the budget is nonnegative.
- `bgProfileFamily_self`, `bgProfileFamily_of_ne` — the twist's two branches.
- `norm_bgProfileFamily` — the twist is an isometry index by index.
- `phiOf_bgProfileFamily` — **the profile identity**: `Background.phiOf` of the twisted family at
  the index it is twisted around **is** `Limit.gradVCoeff f0 α · 0`.
- `thetaZeroSq_bgProfileFamily`, `ThetaZero_bgProfileFamily` — the twist leaves `Θ⁰` alone.
- `thetaZeroSq_equilibriumFibre_ne_top` — the budget is finite, from the equilibrium's Gevrey
  envelope.
- `norm_regBg_le` — the pointwise domination, `lem:P10-bg-symbol` plus Cauchy–Schwarz.
- `aestronglyMeasurable_regBg` — the background coefficient is measurable on the carrier.
- `hbg_of_solution` — `Limit.forcingPre_of_solution`'s `hbg` slot.

## Mathematical role

`Limit.forcingPre_of_solution`'s sixth standing clause is P07's own hypothesis block: at each time
and each truncated multi-index a velocity profile `Φ` carrying `ass:P07-R`'s `Θ⁰`-budget, the
pointwise domination `‖Bg(t,α)(k,η)‖ ≤ ‖Ê_ε(t,k)‖·‖Φ(η − t·k)‖`, and two measurability/`L²` clauses.
It is the third of the three clauses `MATH-P21-globaldata09-inhabitation` (ii) names, and it is
supplied here at

```
Bg t α := Limit.regBg ε W t (A t 0) (Limit.gradVCoeff f0 α) ,
```

**the background term of the equation the constructed solution actually satisfies** —
`Limit.regProfileRhs = −regBg − regQuadMoment` (`Limit/Existence/Duhamel.lean`) — not a synthesized
object.

**The profile is the equilibrium's own velocity-gradient fibre, and the homogeneous collapse is
what makes it one.** `f⁰` is spatially homogeneous (`Limit.EquilibriumClass.hf0hom`), so every
component of `Limit.gradVCoeff f0 α` is supported on the zero mode and
`Limit.shearDot_of_homogeneous` reduces the lattice convolution to a single term with **no**
summability hypothesis:

```
Bg t α (k, η) = ∑_j Ê_ε(t,k)_j · (∇_v f⁰)^α_j(0, η − t·k) .
```

`Background.norm_sum_mul_le` — the *bilinear* Cauchy–Schwarz on `EuclideanSpace ℂ (Fin d)`, not
Mathlib's conjugating inner product — turns that into P07's domination, and
`Limit.fieldCoeff_eq_bareFieldCoeff` (`rfl`) identifies the field with
`CylinderFourier.fieldSymbol W (bareTrace (Jeps ε (A t 0)) t)`, which is the **regularized** field
`DEC-P22-regularized-density` selected.

## The one twist the transcription needs, and why it is on the family

`Background.thetaAlphaSq_le` bounds `Θ_α²` by `((√d + m)Θ⁰)²` for a profile of the form
`Background.phiOf g α`. The equilibrium's velocity-gradient fibre is **not** literally `phiOf` of
its own fibre family:

```
phiOf g α ξ j       = i·(ξ_j·g α ξ + α_j·g (α − e_j) ξ) ,
gradVCoeff f0 α j 0 ξ = i·ξ_j·f⁰_α(0,ξ) + α_j·f⁰_{α−e_j}(0,ξ) ,
```

— the second summands differ by a factor `i`, and neither expression dominates the other in modulus,
so no inequality repairs it. The repair is a twist of the **family**: `bgProfileFamily f0 α`
multiplies every index other than `α` itself by `−i`, and `i·(−i) = 1` makes `phiOf` of it at `α`
equal to `gradVCoeff f0 α · 0` **on the nose** (`phiOf_bgProfileFamily`). The `α_j = 0` case needs
no twist and gets none: `α − e_j` is then `α` itself under truncated `ℕ` subtraction, and the
summand it multiplies carries the coefficient `(α_j : ℂ) = 0`.

**Why the twist is invisible to the budget, and why that matters.** `Background.thetaZeroSq` reads
only `‖·‖`, and `‖−i·z‖ = ‖z‖`, so `Background.ThetaZero` of the twisted family is the same real
number as at the untwisted one (`ThetaZero_bgProfileFamily`). That is what lets `bgThetaZero` be
defined without reference to `α` and therefore sit **outside** the `∀ α` quantifier, which is
`AGENTS.md`'s constants-uniform-by-type rule. Had the budget depended on `α`, the `Theta0` binder of
`Limit.forcingPre_of_solution` — and hence `Background.Cstar` and the whole `GlobalData09` bundle —
would have had to move inside it.

## What supplies the budget's finiteness

`Limit.GevData.hf0gev`, a Gevrey envelope on the equilibrium's velocity moments at radius `P.lam1`
and exponent `P.sstar` — a **standing datum hypothesis of P22 Layer A**, so free here.
`thetaZeroSq_equilibriumFibre_ne_top` converts it through
`Limit.exists_sq_sobolevGevreyWeight_gevBound_exp_le_order` at the order `σ + 2` and the fibre
`k = 0`: `Background.thetaZeroSq`'s integrand is exactly `Ψ_{σ+2,λ₁,P.s}(0,ξ)²‖f⁰_β(0,ξ)‖²`, and
`CylinderFourier.mixedBracket 0 ξ = jbr ξ`. The exponent gap `P.s < P.sstar` is what makes it work:
the `e^{2λ₁⟨ξ⟩^{P.s}}` on the left of the display is *larger* than the envelope's own weight and is
beaten anyway.

⚠ **`Limit.EquilibriumClass.hG0bd` is NOT enough on its own**, contrary to the blueprint's price for
this item. It constrains `f̂⁰` and its gradient only — the multi-indices `|β| ≤ 1` — while `Θ⁰` is a
supremum over `|β| ≤ ⌊m⌋`. The Gevrey envelope on the whole truncated moment range is what the
budget needs, and `Limit.GevData` is where it comes from.

## Page status: `partial`, and exactly why

The module has no `sorry` and every declaration is fully proved, so the `partial` is about
**conditionality and label coverage, not completeness**.

- Both `alignment:` rows are `partial`, for the reasons transcribed in the front matter: `Θ⁰` is
  read at the coefficient fibres rather than at classical derivatives of `f̂⁰`, and (R)'s density
  half is a different slot of `Limit.forcingPre_of_solution`. Per
  `scripts/check_page_status.py` those alone would not demote the page.
- What demotes it is `hf0meas`: the fibrewise measurability of the equilibrium's moments is taken
  as a hypothesis, and **no declaration in this repository discharges it at a nondegenerate
  equilibrium**. `Limit.EquilibriumClass.hf0meas` gives it at `β = 0` only. It is satisfied
  non-vacuously (a Maxwellian, and trivially the zero equilibrium), but the instance that matters —
  the equilibrium of an `EquilibriumClass` at every `|β| ≤ ⌊m⌋` — needs a bridge through
  `Limit.IsVelocityMomentFamily` that does not exist yet. See Deferred tasks.

## Compatibility notes

- **`hf0hom` is taken bare, not as a `Limit.EquilibriumClass`**, matching
  `Limit.regProfileSolution_of_glue`'s precedent: it is the only field of that class this
  construction reads, and taking the class would import `ass:P10a-analytic`, `eq:P10a-star` and
  eight further fields into a statement that reads exactly one of them.
- **`t ≥ 0` is used in exactly one place** — `Limit.lam_lt_lam1 : lam P t < P.lam1`, which is
  `Background.thetaAlphaSq_le`'s `hlam_le` slot and is what lets one budget serve every time. The
  domination, the measurability and the profile identity are all sign-free.
- **The `MemLp` conjunct is derived, not assumed.** It is
  `Background.aestronglyMeasurable_weightedField` together with `hfinE`, through
  `Background.weightedCoeffSq_eq_eLpNorm_weightedField_sq` — the same three lines
  `Background.abs_inner_background_le_gevreyNormB` runs internally on its own `Ψ`-side.
- **`Background.norm_sum_mul_le` is the bilinear Cauchy–Schwarz.** The sum `∑_j Ê_j·Φ_j` is not
  Mathlib's `⟪·,·⟫_ℂ`, which conjugates its first slot; the two have equal modulus and P07's own
  lemma is what crosses the gap.

## Downstream users

None yet. The consumer is P22 Layer F's `GlobalData09` assembly, which will feed `hbg_of_solution`
into `Limit.forcingPre_of_solution` alongside `Limit.habs_of_solution` and
`Limit.hfinD_of_solution`.

**UPDATED at the P23 Layer J landing (2026-08-30).** This section's "none yet" is no longer
true: `Limit.globalData13_of_solution` (`Limit/GlobalData/Data13.lean`),
`Limit.exists_globalData_of_classes` (`.../Assembly.lean`) and
`Limit.global_bound_of_classes` (`.../Headline.lean`) are live consumers of this module,
directly or through one hop. `thm:P14-main` now holds at a constructed solution with no
`GlobalData` hypothesis; what it still carries is the four analytic licences of
`DEC-P23-headline-licences` and the fixed regularization parameter.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`hf0meas` is owed at a nondegenerate equilibrium.** `Limit.EquilibriumClass` carries
  `hf0meas : Measurable f0hat`, which is the `β = 0` case through `hf0hat`; the moments
  `β ↦ f⁰_β(0,·)` are related to `f̂⁰` by `Limit.IsVelocityMomentFamily`, and **no declaration in
  this repository turns that relation into measurability of every fibre**. Whoever instantiates
  `hbg_of_solution` at an `EquilibriumClass` owes that bridge. It is the reason this page is
  `partial` rather than `production`.
- **`MATH-P21-globaldata09-inhabitation` is restated by this landing, not closed** — see
  `landaudamping_limit_globaldata_forcing.md`'s entry; the three owed clauses now exist, clauses
  (i) and (iii) of the register entry stand.
- **`DEC-P22-regularized-density` binds here**, inherited: the field the domination is stated
  against is `CylinderFourier.fieldSymbol W (bareTrace (Jeps ε (A t 0)) t)`, i.e. the regularized
  one, which is what makes this clause compose with `Limit.forcingPre_of_solution` at
  `b := fun t => Jeps ε (A t 0)`.
- **`HYG-axioms-audit-hard-cap`** — these declarations are not added to `Meta/AxiomsAudit.lean`,
  for the same reason P22 Layers A and C did not add theirs.
