---
module_path: LandauDamping/Gevrey/Density/RepairDefect.lean
import_path: LandauDamping.Gevrey.Density.RepairDefect
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: production
source: p11-density-source-easy-terms
alignment:
  - label: thm:P11-defect-repaired
    declaration: Nb_defect_le
    status: proved
  - label: eq:P11-defect-repaired
    declaration: Nb_defect_le
    status: proved
  - label: eq:P11-Cdefflat
    declaration: CdefFlat
    status: proved
  - label: eq:P11-ratio-again
    declaration: weight_ratio_le
    status: proved
tags:
  - landau-damping
  - p11
  - gevrey
  - density-source
  - volterra
  - measure-theory
---

# `thm:P11-defect-repaired` — the repaired defect is `O(ε)` (P11 item 28)

## Main definitions
- `Pi1Profile`, `Pi1Bound` — the profile `r^{σ+b+1}e^{−((λ₁−λ̄)/2)r^{s_*}}` and its explicit
  `r`-free majorant.
- `Pi1` — **`eq:P11-Cdefflat`'s `Π₁`**, the supremum over `[1,∞)`.
- `Lam0` — the branch-free part of the transported kernel's amplitude.
- `CdefFlat` — **`eq:P11-Cdefflat`**, `C^♭_def`.
- `defKernelMaj`, `defAmp` — the convolution majorant of the transported kernel and its amplitude.

## Main theorems
- `rpow_mul_exp_neg_mul_rpow_le` — `lem:P11-exp-poly` in the form `Π₁` needs it.
- `sigma_add_b_add_one_pos`, `lam1_sub_lam_zero_pos` — the two parameter signs.
- `Pi1Profile_le_bound`, `bddAbove_Pi1Profile` — **`BddAbove` before `⨆`**.
- `le_Pi1`, `Pi1_pos` — the only way the supremum is ever used, and its positivity.
- `CdefFlat_def`, `GammaStarMoment_nonneg`, `Lam0_nonneg` — constant bookkeeping.
- `gevrey_poly_absorb` — the `Π₁` absorption, `⟨x⟩^{σ+b+1}e^{−(λ₁−λ̄)⟨x⟩^{s_*}} ≤ Π₁e^{−c x^{s_*}}`.
- `weight_ratio_le` — **`eq:P11-ratio-again`**, the transported weight ratio.
- `integrableOn_exp_neg_mul_rpow` — the stretched exponential is integrable for **every** `p > 0`.
- `defKernelMaj_nonneg`, `defAmp_nonneg`, `defKernelMaj_eq`, `defKernelMaj_le_defAmp` — the kernel's
  elementary API.
- `continuous_defKernelMaj`, `integrableOn_defKernelMaj` — its continuity and `L¹(0,∞)` membership.
- `transported_le_aux` — the branch-free half of the transported-kernel estimate.
- `weighted_kernel_le` — **the transported kernel is majorized by a convolution kernel.**
- `integral_defKernelMaj_le`, `eLpNorm_defKernelMaj_le` — the kernel mass, and the two branches.
- `wAbsTrunc_Hdef_le` — the causal domination of Step 1, at a single time: the weighted defect
  coefficient is bounded by a convolution against `defKernelMaj`. Extracted from `Nb_defect_le`'s
  own proof (where it was the local `hdom`) so that the pointwise-in-time consumer
  `Limit.rhoPtSq_Hdef_le` can feed it to `Limit.ofReal_wAbs_sq_le_of_causal_major` at one fixed
  `t`, where `Nb_defect_le` feeds it to `Volterra.volterra_absorption_Lp` over all of them. No
  statement and no proof step changed; `Nb_defect_le` now calls it.
- `Nb_defect_le` — **`thm:P11-defect-repaired`, the deliverable.**

## Mathematical role
The closure step of the packet, and the only place the `ε` appears in a functional bound:
`N_b[H^def](T) ≤ C^♭_def·ε·N_b[ρ̂_ε](T)`, with `C^♭_def` independent of `T`, of `ε ∈ (0,1]` and of
`k`.

`rem:P11-two-branches` is the whole idea. `K` **is** small at high `|k|` — its weighted Schur norm
carries `|k|^{-2}` — and it is **not** small at large `t`, where `∫_0^∞|K(u,k)|du` is a fixed
positive number. So discarding `|k| > 1/ε` costs `O(ε²)` while discarding `ε|k|t ≳ 1` would cost
`O(1)`. Everything else in this packet is bookkeeping around that one asymmetry.

## Compatibility notes

**The Schur test is replaced by a causal convolution, at the same constant.** The transported kernel
`M^♭(t,τ,k)` is majorized by `m_k(t−τ)`, a function of the time separation alone
(`weighted_kernel_le`), so the step is an `L¹ ∗ L² → L²` absorption and P10's own
`Volterra.volterra_absorption_Lp` applies per mode with `‖m_k‖_{L¹(0,∞)}` in place of the source's
`√(AB)`. For a convolution kernel the Schur row and column suprema are **both equal** to that `L¹`
mass, so this is the source's Schur test with the two suprema computed once instead of twice — the
same constant, not a weaker one, and the reason no row of this page is `partial`.

**The `|k|` exponent in the source's intermediate display is `|k|^{-2}`, re-derived.** The prefactor
contributes one `|k|^{-1}` and the substitution `y = ((λ₁−λ̄)/2)(|k|u)^{s_*}` contributes a second,
so `∫_0^∞ m_k = bfac·|k|^{-2}·C^♭_def`, not the `|k|^{-1-1/s_*}` of the source's display. The
theorem is unaffected — both branches still give `≤ ε` — and the argument gets **simpler**: the low
branch needs only `|k| ≥ 1` and the high branch only `|k| > 1/ε` with `ε ≤ 1`, with no appeal to
`1 + 1/s_* ≥ 2`. Recorded here rather than as a divergence because no statement changes.

**`Π₁` is a `Real.iSup`, so its `BddAbove` is proved before it is used.** This is the packet's
fourth supremum (`GammaStar`, `Ener_eps`, `Phisharp`, `Π₁`) and the same junk-value trap: Mathlib
returns `0` on an unbounded set, which would make `C^♭_def = 0`, `ε₁ = 0` and `thm:P11-assembly-flat`
**vacuous** while compiling green. `Pi1_pos` is in the axiom audit for exactly that reason. The
boundedness is `lem:P11-exp-poly` at `α = (σ+b+1)/s_*`: `e^{−y} ≤ C y^{−α}` cancels the polynomial
exactly.

**The stretched exponential's integrability is supplied here.** Mathlib's
`integrableOn_rpow_mul_exp_neg_mul_rpow` asks for `1 ≤ p`, which `s_* ≤ 1` does not give; the two
pieces (boundedness by `1` on `(0,1]`, and `lem:P11-exp-poly` at `α = 2/p` turning the stretched
exponential into `u^{-2}` on `(1,∞)`) are proved instead. The closed-form mass is then Mathlib's
`integral_exp_neg_mul_rpow`, which does hold at every `p > 0`.

## Downstream users
`thm:P11-assembly-flat` (item 30, `Gevrey/Density/Assembly.lean`).
