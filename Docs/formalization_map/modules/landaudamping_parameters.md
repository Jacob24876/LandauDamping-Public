---
module_path: LandauDamping/Parameters.lean
import_path: LandauDamping.Parameters
namespace: LandauDamping
dependency_layer: Asymptotics
status: production
source: p01-bootstrap-norms
alignment:
  - label: ass:P01-params
    declaration: LDParameters
    status: partial
    divergence: the paper's parameter hierarchy, carried as a structure whose fields
      are exactly its displayed inequalities, with one field strengthened - the smallness
      reads `(1 + a) * delta < lam1 - lamInf` where `ass:P01-params` displays
      `delta < lam1 - lamInf`, so the class of admissible parameter tuples is smaller
      by the factor `(1 + a) < 2` (P09 Slice B, register entry `DEC-10`); the informal
      smallness readings ("0 < a much less than 1", "delta much less than lam1 - lamInf")
      are not encoded, matching the assumption's own note that only the displayed
      inequalities are used in the packet.
  - label: ass:P01-params
    declaration: lam
    status: partial
    divergence: the time-dependent Gevrey radius introduced inside this assumption is
      the closed form `lamInf + delta / <t>^a`, and the Lean `lam` is **not** that
      function - it is P09's derivative-first radius `eq:P09-lamdagger` (see the row
      below), adopted repo-wide by the P09 Slice B packet to resolve `DEC-10`; every
      property of the radius that P01 states and uses survives, but the value does not.
  - label: eq:P09-lamdagger
    declaration: lam
    status: proved
    source: p09-energy-bootstrap-improvement
  - label: eq:P09-lamdagger
    declaration: lam_def
    status: proved
    source: p09-energy-bootstrap-improvement
  - label: eq:P09-lamdagger-sup
    declaration: lam_zero_le
    status: partial
    source: p09-energy-bootstrap-improvement
    divergence: the source gives the exact value
      `lam(0) - lamInf = delta * sqrt(pi) * Gamma(1 + a/2) / Gamma((1+a)/2)` and then two
      bounds; only the first bound, `lam(0) - lamInf <= (1 + a) * delta`, is formalized
      (the exact value needs a Gamma-function evaluation nothing downstream consumes).
  - label: eq:P09-tailbound
    declaration: mul_integral_jbr_rpow_Ioi_zero_le
    status: proved
    source: p09-energy-bootstrap-improvement
tags:
  - landau-damping
  - bootstrap
  - parameters
  - gevrey
  - asymptotics
---

# Landau-damping parameter hierarchy (`LDParameters`)

## Main definitions

- `LDParameters` — **D1**, the Landau-damping parameter hierarchy in dimension `d ≥ 1`. Real fields `s, sstar, m, b, sigma, lam1, lamInf, lam2, a, delta` (with `m : ℝ`) together with **all** 11 proof obligations of the source hierarchy carried verbatim, including the ones P01 does not consume (`lam2` bounds, `a < 1`, `m > d/2`, `σ > b + d + 10`, `1/3 < s`, `s_∗ ≤ 1`). The only nontrivial smallness hypothesis is `hdelta_top : (1 + a)·delta < lam1 - lamInf`, strengthened from P01's `delta < lam1 - lamInf` by the P09 Slice B packet (`DEC-10`) because `lam P 0` is now a bound rather than an equation.
- `jbr` — the Japanese bracket `⟨x⟩ = √(1 + ‖x‖²)`, generic over a `SeminormedAddGroup` (used for both the time variable and frequencies). **Do not apply it to a lattice frequency**: `PeriodicBox.LatticeVec d = Fin d → ℤ` carries Mathlib's Pi *sup* norm, so `jbr k` would silently be the wrong object; every use in this development is at `E = ℝ`.
- `lam` — **the derivative-first Gevrey radius** `λ†(t) = λ_∞ + a·δ·∫_t^∞ ⟨u⟩^(-1-a) du` (`eq:P09-lamdagger`). **Not** P01's closed form: `lam` was redefined by the P09 Slice B packet so that the dissipation `-λ̇` does not vanish at `t = 0`, which is what register entry `DEC-10` was filed about. Its specification is its derivative (`hasDerivAt_lam`, `LandauDamping/Gevrey/Radius.lean`).

## Main theorems

- `one_le_jbr` — `1 ≤ jbr x`.
- `jbr_pos` — `0 < jbr x`.
- `jbr_zero` — `@[simp]` `jbr (0 : E) = 1`.
- `jbr_real` — over the reals, `jbr t = √(1 + t²)` (moved here from `Gevrey/Radius.lean` by P09 Slice B, since the integrability proof below needs it).
- `jbr_rpow_eq_one_add_sq_rpow` — `⟨t⟩^β = (1 + t²)^(β/2)`, the bridge from this development's `jbr` to `AnalysisBase`'s `(1 + u²)`-power integral estimates.
- `integrable_jbr_rpow` — `u ↦ ⟨u⟩^β` is integrable on all of `ℝ` for `β < -1` (Mathlib's `integrable_rpow_neg_one_add_norm_sq` at `E = ℝ`).
- `integrableOn_jbr_rpow_Ioi` — the integrand of `lam` is integrable on every tail `Set.Ioi t`.
- `integral_jbr_rpow_Ioi_nonneg`, `integral_jbr_rpow_Ioi_pos` — the defining tail integral is nonnegative, and strictly positive at every real `t` (infinite-volume tail, everywhere-positive integrand).
- `mul_integral_jbr_rpow_Ioi_zero_le` — **`eq:P09-tailbound`**: `a·∫_0^∞ ⟨u⟩^(-1-a) ≤ 1 + a`, from `AnalysisBase.OneDimIntegralEstimates.integral_one_add_sq_rpow_le` at `β = 1 + a`. The only quantitative input to `lam_zero_le`.
- `lam_def` — the definitional unfolding of `lam`, so consumers never `unfold`.
- `lam_zero_le` — **`eq:P09-lamdagger-sup`**: `lam P 0 - lamInf ≤ (1 + a)·delta`. This **replaces** the landed `@[simp] lam_zero : lam P 0 = lamInf + delta`, which is false for the derivative-first radius (the normalizing integral has no elementary closed form). Every downstream consumer used the equation only in the `≤` direction.
- `lam_zero_lt_lam1` — `lam P 0 < P.lam1`, the initial-radius gap. Statement unchanged from P01; the proof now runs through `lam_zero_le` and the strengthened `hdelta_top`.
- `s_pos`, `s_le_one`, `sigma_nonneg`, `lamInf_pos`, `lam_pos` — the four sign facts the hierarchy supplies, i.e. the sub-list `ass:P07-params` (`0 < s ≤ 1`, `0 ≤ σ`, `0 < λ(t)`). Pure field arithmetic; they exist so that P07's statements can be proved over *free* parameters with exactly the hypotheses they consume (`rem:P07-unused-params`) and a caller holding an `LDParameters` can still discharge them in one step. `lam_pos` holds at every real `t` (the tail integral is nonnegative everywhere), unlike the upper bound `lam_le_lam_zero`.

## Mathematical role

Foundational, reusable layer (D1) of the `p01-bootstrap-norms` packet: fixes the parameter bookkeeping and the Gevrey radius `λ`, the Japanese bracket `⟨·⟩`, and their elementary positivity/initial-value facts. Representation-independent; carries every source inequality so downstream modules `import` rather than restate them.

Since the P09 Slice B packet the radius is P09's `λ†` rather than P01's closed form. The motivation is entirely about the *derivative*: under `λ_∞ + δ⟨t⟩^{-a}` one has `λ̇(0) = 0`, so P08/P09's absorption hypothesis `(Λ)` — `c_λ⟨t⟩^{-2} ≤ -λ̇(t)` — is false at the origin for every `c_λ > 0`, and P09 cannot close. Under `λ†` it holds at every `t ≥ 0` with `c_λ = a·δ` (`neg_deriv_lam_ge`). The cost is recorded in the two `partial` rows above and in `Gevrey/Radius.lean`'s.

## Downstream users

Every module in the repo, transitively. `LandauDamping.Gevrey.Bracket` (the generic `jbr` inequalities) and `LandauDamping.Gevrey.Radius` (the `lam` calculus) are the immediate consumers; `Echo/Rescale.lean` is the only module that *constructs* an `LDParameters` value, and it discharges the strengthened `hdelta_top` unchanged in shape because `a` is not rescaled.

## Compatibility notes

Imports `Mathlib` and `AnalysisBase.FunctionSpaces.OneDimIntegralEstimates` (the second is new with P09 Slice B: `lam_zero_le` needs `integral_one_add_sq_rpow_le`). The bracket `jbr` is the packet-local time/parameter bracket and is distinct from the mixed-frequency bracket reused elsewhere in `AnalysisBase` (`CylinderFourier.latticeBracket`).

This was a verbatim port of `PDE/Asymptotics/LandauDamping/Parameters.lean` at TestProject tag `phase4-reference` until the P09 Slice B packet edited `lam`, `hdelta_top` and `lam_zero`; everything else is still verbatim.

## Deferred tasks

None. Sorry-free, axiom-clean. `MATH-P08-t0` (the explicit `t = 0` counterexample) is **moot rather than closed** after this redefinition: the statement it refutes is no longer a statement this repo makes.
