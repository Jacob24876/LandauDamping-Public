---
module_path: LandauDamping/Gevrey/Density/SchurBridge.lean
import_path: LandauDamping.Gevrey.Density.SchurBridge
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: production
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-time-schur-kernels
    declaration: timeKernel1_eq_zero_of_notMem
    status: partial
    divergence: a time-support fact about the lemma's kernel `N_1`, not one of its four supremum
      estimates (those are on `Gevrey/Density/Easy.lean`). It records that `N_1(t, .)` vanishes off
      `[0, t]`, which is what makes the row direction's `Ici 0` integral equal to the `Ioc 0 t` one.
  - label: lem:P11-time-schur-kernels
    declaration: timeKernel2_eq_zero_of_notMem
    status: partial
    divergence: the same time-support fact for `N_2`, which vanishes off `[0, t/2)`.
  - label: lem:P11-time-schur-kernels
    declaration: rowBoundE_timeKernel1
    status: partial
    divergence: the lemma's first supremum in the carrier `SchurTest` consumes -- a `lintegral` over
      `Ici 0` in `R>=0inf`, rather than the Bochner integral over `Ioc 0 T` of
      `rowBound_timeKernel1`. The value is the same and `T`-free.
  - label: lem:P11-time-schur-kernels
    declaration: colBoundE_timeKernel1
    status: partial
    divergence: the lemma's second supremum in the `Ici 0` / `R>=0inf` carrier; the slice-length
      computation is unchanged.
  - label: lem:P11-time-schur-kernels
    declaration: rowBoundE_tk2base
    status: partial
    divergence: the lemma's third supremum in the `Ici 0` / `R>=0inf` carrier, and stated at
      `tk2base` rather than at `N_2` -- the single `w`-factor is stripped, because it belongs to the
      heat integral of `lem:P11-heat` and not to the Schur constant.
  - label: lem:P11-time-schur-kernels
    declaration: colBoundE_tk2base
    status: partial
    divergence: the lemma's fourth supremum in the `Ici 0` / `R>=0inf` carrier, at `tk2base`, with
      the `pi/2` an exact improper integral rather than a limit of the `Ioc 0 T` values.
tags:
  - landau-damping
  - p11
  - gevrey
  - schur-test
  - density-source
---

# The Schur bridge of `thm:P11-easy` (P11 item 23)

## Main theorems
- `timeKernel1_eq_zero_of_notMem` — `N₁(t,·)` vanishes off `[0,t]`.
- `timeKernel2_eq_zero_of_notMem` — `N₂(w,t,·)` vanishes off `[0,t]` (in fact off `[0,t/2)`).
- `timeKernel2_ne_zero_of_mem` — **`N₂`'s column direction is genuinely unbounded in time.**
- `timeKernel1_eq_zero_of_time_large` — `N₁`'s column direction, by contrast, is compactly supported:
  its indicator forces `τ ≤ t ≤ max (2τ) 2`.
- `restrict_Ici_eq_Ioi` — the endpoint is null, so `volume ↾ Ici 0 = volume ↾ Ioi 0`.
- `lintegral_jbr_rpow_neg_nuP` — `∫⁻_{[0,∞)}⟨τ⟩^{-ν} = c_ν`, the row constant, in `ℝ≥0∞`.
- `jbr_rpow_neg_two_eq`, `lintegral_jbr_rpow_neg_two` — `⟨t⟩^{-2} = (1+t²)⁻¹` and
  **`∫⁻_{[0,∞)}⟨t⟩^{-2} = π/2`**, the constant of `N₂`'s column bound.
- `cnu_pos` — `c_ν > 0`, the positivity `Cnl_pos` needs.
- `rowBoundE_timeKernel1`, `colBoundE_timeKernel1` — **`N₁`'s two Schur bounds on `[0,∞)`**,
  `5^{b/2}c_ν` and `2·5^{b/2}`.
- `rowBoundE_tk2base`, `colBoundE_tk2base` — **`Ñ₂`'s two Schur bounds on `[0,∞)`**, `C_gap c_ν` and
  `(π/2)C_gap`, at `N₂` with its `⟨w⟩^{sα}` already stripped.
- `measurable_uncurry_timeKernel1`, `measurable_uncurry_tk2base` — joint measurability of the two
  kernels in `(t,τ)`, which is what `SchurTest`'s kernel hypothesis asks for.

## Mathematical role
`SchurTest.schur_test_l2` states its hypotheses as `RowBound`/`ColBound`, i.e. bounds on
`rowSum`/`colSum`, which are `lintegral`s over **`Ici 0`**. Item 21's four suprema are Bochner
integrals over **`Ioc 0 T`**. Item 23 has to cross both the domain and the integral, and this file
settles the domain half.

## Compatibility notes

**The domain seam is not symmetric between the two Schur directions, and §Risks 5 of the blueprint
treats it as though it were.** That risk says `Ici 0` vs `Ioc 0 T` "appears three times" and
recommends fixing the domain once, through P10's `trunc`/`wAbsTrunc`. Measured here, the two
directions need different things:

* **Row direction — not a seam at all.** Both kernels carry their own time-support indicator, so
  `N₁(t,·)` and `N₂(w,t,·)` vanish off `[0,t]`. Hence the `Ici 0` integral *is* the `Ioc 0 t` integral
  (up to the null point `τ = 0`), and item 21's row bounds apply at `T := t` with no truncation device
  whatsoever. `trunc`/`wAbsTrunc` are not needed on this side.
* **`N₁`'s column direction — also not a seam.** Its indicator forces `t ∈ [τ, max (2τ) 2]`, a bounded
  window, so the same support argument works.
* **`N₂`'s column direction — the only place the domain is genuinely crossed.** `N₂(w,·,τ)` is
  nonzero throughout the unbounded set `(max (2τ) 2, ∞)` (`timeKernel2_ne_zero_of_mem`), so no
  support argument exists. It is nevertheless *not* crossed by a monotone limit in `T`, as an earlier
  reading of this page expected: `⟨t⟩^{-2}` is integrable on `(0,∞)` outright, and Mathlib's
  `integral_Ioi_inv_one_add_sq` gives the improper value `π/2` exactly. So `colBoundE_tk2base` quotes
  a value rather than a limit, and the `Ioc 0 T` bound `colBound_timeKernel2` is not used at all by
  item 23.

This is the sharpest form of `sec:P11-machine`(5)'s remark that the two Schur directions are
"genuinely different mechanisms": `N₁`'s column bound is a slice-length computation on a compact
window, `N₂`'s is a decay computation on an unbounded one, and only the latter needs a limit.

**The Bochner-to-`lintegral` conversion was not needed either.** The four `[0,∞)` bounds here are
proved *directly* in `ℝ≥0∞`, from the same pointwise majorants item 21 used, against the two
`lintegral` values `∫⁻⟨τ⟩^{-ν} = c_ν` and `∫⁻⟨t⟩^{-2} = π/2`. Converting item 21's Bochner statements
would have needed an `IntegrableOn` for each kernel, which item 21 deliberately avoids (it uses
`integral_mono_of_nonneg`, which needs no integrability on the left).

**Scope.** The `k`-diagonal kernel construction, its `rowSum`/`colSum` evaluation and the `ℝ≥0∞`
Schur test itself are in `Base/SchurTestENN.lean`; `thm:P11-easy` is in
`Gevrey/Density/EasyBound.lean`.

## Downstream users
`LandauDamping/Gevrey/Density/EasyDensity.lean` and `LandauDamping/Gevrey/Density/EasyBound.lean` —
`thm:P11-easy` (item 23).
