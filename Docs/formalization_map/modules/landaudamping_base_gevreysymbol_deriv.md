---
module_path: LandauDamping/Base/GevreySymbol/Deriv.lean
import_path: LandauDamping.Base.GevreySymbol.Deriv
namespace: CylinderFourier
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-bracket-deriv
    declaration: norm_iteratedFDeriv_mixedBracket_rpow_le
    status: partial
    divergence: stated for the operator norm of `iteratedFDeriv R N` rather than for each partial
      derivative at a multi-index `gamma` with `|gamma| = N`, which is the source's form. The two
      are equivalent up to the constant - the iterated-Frechet norm dominates every partial
      derivative - and the `iteratedFDeriv` form is the one Mathlib's Leibniz rule
      `norm_iteratedFDeriv_smul_le` consumes, which is what makes the two-term collapse available.
  - label: eq:P11-bracket-deriv
    declaration: bracketDerivConst
    status: partial
    divergence: the constant is **stronger** than the source's display `c(n,N,rho)` - it is
      dimension-free, so there is no `n` argument. Nothing in the proof sees the dimension: the
      whole argument runs through the scalar radicand and the operator norm of one linear map.
tags:
  - landau-damping
  - p11
  - mixed-bracket
  - iterated-derivative
  - symbol-calculus
  - rpow
  - promotion-candidate
---

# The derivative gain of a real power of the mixed bracket (P11 item 9)

## Main definitions
- `radQuad` — the quadratic radicand `R_c(ζ) = c + ‖ζ‖²`, over an arbitrary real normed space.
  The mixed bracket is its square root at `c = 1 + |k|²`, and **every** statement in the file is
  about real powers of it, so `Real.sqrt` never enters the analysis.
- `radQuadRpow` — `R_c^θ`, the object of the induction.
- `gradQuad` — the gradient `2·innerSL`, as a **continuous linear map** `F →L (F →L ℝ)`. Its
  linearity is the engine of the file.
- `radDerivConst` — `(2(1+|θ|+N)(1+N))^N`, in **closed form** rather than by recursion.
- `bracketDerivConst` — `radDerivConst N (ρ/2)`, the constant of `eq:P11-bracket-deriv`.

## Main theorems
- `radQuad_pos`, `one_le_radQuad`, `norm_le_radQuad_rpow_half`, `radQuadRpow_pos` — the four
  elementary facts about the radicand; the third (`‖ζ‖ ≤ R_c^{1/2}`) is what converts the linear
  factor of the Leibniz sum into the missing half-order of decay.
- `gradQuad_apply`, `norm_gradQuad_apply`, `norm_gradQuad_le` — `‖gradQuad ζ‖ = 2‖ζ‖` and
  `‖gradQuad‖ ≤ 2`.
- `contDiff_radQuad`, `hasFDerivAt_radQuad`, `contDiff_radQuadRpow` — smoothness and the gradient.
- `fderiv_radQuadRpow` — the chain rule `D(R_c^θ) = (θ·R_c^{θ-1}) • gradQuad`, which exhibits the
  derivative as **scalar × linear** and is what makes `norm_iteratedFDeriv_smul_le` applicable.
- `two_le_radDerivBase`, `one_le_radDerivConst`, `radDerivConst_nonneg` — the constant is `≥ 1`.
- `radDerivConst_mono_order` — nondecreasing in the order at a fixed exponent; the property the
  `N-1` term of the step consumes.
- `radDerivConst_step` — the step's arithmetic:
  `2|θ|(radDerivConst N (θ-1) + N·radDerivConst (N-1) (θ-1)) ≤ radDerivConst (N+1) θ`.
- `norm_iteratedFDeriv_gradQuad_zero`, `norm_iteratedFDeriv_gradQuad_one_le`, `norm_iteratedFDeriv_gradQuad_eq_zero` — **the two-term collapse**: the linear factor's iterated derivatives are `2‖ζ‖`, then `≤ 2`, then identically `0`. This is what reduces the induction step's Leibniz sum from `N+1` terms to two.
- `norm_iteratedFDeriv_radQuadRpow_le` — **the core induction**:
  `‖D^N (R_c^θ)(ζ)‖ ≤ radDerivConst N θ · R_c(ζ)^{θ-N/2}`, uniformly in `c ≥ 1`.
- `mixedBracket_eq_radQuad_rpow_half`, `one_le_one_add_latticeNorm_sq`, `mixedBracket_rpow_eq_radQuadRpow` — the bridge to the mixed bracket at `c = 1 + |k|²`, the only place the lattice enters.
- `one_le_bracketDerivConst`, `bracketDerivConst_pos` — the constant's positivity.
- `norm_iteratedFDeriv_mixedBracket_rpow_le` — **`lem:P11-bracket-deriv` (`eq:P11-bracket-deriv`)**:
  `‖D^N (⟨k,·⟩^ρ)(η)‖ ≤ bracketDerivConst N ρ · ⟨k,η⟩^{ρ-N}`, for every mode `k` (including
  `k = 0`), every real `ρ` of either sign, every order `N` and every `η`, with **no hypothesis**.

## Mathematical role
Every velocity-frequency derivative of a real power of the mixed bracket gains one full order of
decay, with a constant depending only on the order and the exponent — in particular **uniformly in
the lattice mode**. That uniformity is not an estimate here: the mode enters only through the
radicand's constant `c = 1 + |k|²`, and the bound is proved uniformly in `c ≥ 1`.

This is the input to `lem:P11-symbol-deriv` (item 10), which is what freezes `λ(τ)` at `λ̄` in
`lem:P11-profiles` and hence what makes P11's `C_nl` `τ`-independent.

## Compatibility notes
**Three facts made this elementary, and all three are recorded because the item's reputation says
otherwise.** (i) Rewriting `⟨k,ζ⟩^ρ` as `R_c(ζ)^{ρ/2}` once, at the top, removes `Real.sqrt` from
the entire development and makes the mode-uniformity automatic. (ii) `R_c` is a *quadratic*, so its
gradient is linear and all its own derivatives from order `2` vanish — which collapses the Leibniz
sum of the induction step from `N+1` terms to **two** and turns what looks like a Faà-di-Bruno
expansion into a plain induction. (iii) Because the step consumes orders `N` **and** `N-1`, the
induction runs on the strengthened statement "for every `M ≤ N`", which is a single-step induction
and keeps the constant in closed form instead of a two-term recursion.

Mathlib supplied every analytic ingredient: `norm_iteratedFDeriv_smul_le`,
`norm_iteratedFDeriv_fderiv`, `iteratedFDeriv_const_of_ne`, `iteratedFDeriv_const_smul_apply'`,
`hasStrictFDerivAt_norm_sq`, `HasFDerivAt.rpow_const`, `ContDiff.rpow_const_of_ne`,
`contDiff_norm_sq`, `innerSL_apply_norm`, `norm_innerSL_le`.

Everything up to the mixed-bracket bridge is stated over an **arbitrary real inner product space**,
both because nothing needs more and because `EuclideanSpace ℝ (Fin n)` makes `innerSL`'s instance
search expensive enough to hit the `synthInstance` heartbeat limit — measured, in the first probe of
this item.

## Downstream users
`lem:P11-symbol-deriv` (item 10) and, through it, `lem:P11-sup` (items 11a-11b),
`thm:P11-initial` (item 14) and `lem:P11-profiles` (item 19). None of those is landed yet — see
`MATH-P11-symbolderiv`.

## Deferred tasks
`PROM-P11-symbol`: promotion material for `AnalysisBase`, in namespace `CylinderFourier` so the
move is textual; imports Mathlib plus the bracket module only.
`MATH-P11-symbolderiv`: item 9 is discharged by this module; items 10, 11a, 11b and 14 remain.
Discharging item 9 also discharges P09's `lem:P09-symbol`, which P09 declined at its gate G5.
