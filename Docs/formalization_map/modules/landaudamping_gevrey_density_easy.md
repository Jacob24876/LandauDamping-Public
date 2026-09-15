---
module_path: LandauDamping/Gevrey/Density/Easy.lean
import_path: LandauDamping.Gevrey.Density.Easy
namespace: LandauDamping
dependency_layer: Kinetic
status: partial
source: p11-density-source-easy-terms
alignment:
  - label: def:P11-profiles
    declaration: Phisharp
    status: proved
  - label: def:P11-profiles
    declaration: varrho
    status: proved
  - label: def:P11-profiles
    declaration: gfun
    status: proved
  - label: def:P11-profiles
    declaration: Phiflat
    status: proved
  - label: eq:P11-q-nu
    declaration: nuP
    status: partial
    divergence: the exponent only, at the concrete `q = (d+1)/2` that `eq:P11-q-nu` fixes; the
      display's companion clause `q > d/2` is not restated because `q = (d+1)/2` makes it
      arithmetic, and the `ell`-splitting the display also carries is `lem:P11-lsum` (item 20),
      not landed.
  - label: lem:P11-time-schur-kernels
    declaration: cnu
    status: partial
    divergence: the row constant `c_nu` and its finiteness only; the lemma's four suprema are the
      four `rowBound_`/`colBound_` rows below, all landed.
  - label: lem:P11-time-schur-kernels
    declaration: rowBound_timeKernel1
    status: partial
    divergence: one of the lemma's four suprema - the `d tau` bound for `N_1`.
  - label: lem:P11-time-schur-kernels
    declaration: rowBound_timeKernel2
    status: partial
    divergence: one of the lemma's four suprema - the `d tau` bound for `N_2`; its `<t>^{-2}` factor
      is discarded here and kept by the column bound instead.
  - label: lem:P11-time-schur-kernels
    declaration: colBound_timeKernel1
    status: partial
    divergence: one of the lemma's four suprema - the `d t` bound for `N_1`, by the slice-length
      computation; this is the supremum that spends `nu >= 1` rather than the rows' strict `nu > 1`.
  - label: lem:P11-time-schur-kernels
    declaration: colBound_timeKernel2
    status: partial
    divergence: one of the lemma's four suprema - the `d t` bound for `N_2`, whose constant `pi/2`
      is `arctan T < pi/2` on `Ioc 0 T`; **no improper integral** is used, so the bound is `T`-free
      without a limit argument.
  - label: eq:P11-mu
    declaration: muw
    status: proved
  - label: eq:P11-Cstar
    declaration: Cstar
    status: proved
  - label: lem:P11-lsum
    declaration: Vsum
    status: partial
    divergence: the summed object of `eq:P11-lsum` only; the estimate itself (item 20) is not
      landed.
tags:
  - landau-damping
  - p11
  - density
  - profile-norms
  - schur-preparation
  - ennreal
---

# The profile quantities and the time-decay exponent (P11 items 19, 21 — partial)

## Main definitions
- `Phisharp` — **`def:P11-profiles`**, `Φ^♯(τ,n) = sup_η 𝖡(τ;n,η)|â(τ,n,η)|`, in `ℝ≥0∞`.
- `varrho` — **`def:P11-profiles`**, `ϱ(τ,ℓ) = ⟨τ⟩^b·𝒜(τ;ℓ,ℓτ)·|ρ̂(τ,ℓ)|`.
- `gfun` — **`def:P11-profiles`**, the `ℓ²(kstar)` norm of `ϱ(τ,·)`.
- `Phiflat` — **`def:P11-profiles`**, the `ℓ²(ℤ^d)` norm of `Φ^♯(τ,·)`.
- `nuP` — **`eq:P11-q-nu`**'s decay exponent `ν = σ − 1 − (d+1)/2`.
- `cnu` — **`lem:P11-time-schur-kernels`**'s row constant `c_ν = ∫_0^∞⟨τ⟩^{−ν}dτ`.

- `Vsum` - **`lem:P11-lsum`**'s summed object `V(tau,k) = sum_{l != 0} <L>^{1-sigma} rho(tau,l) Phi^#(tau,k-l)`, over the punctured lattice.
- `Cstar` - **`eq:P11-Cstar`**, `C_* = 2^{sigma/2} 3^sigma 2 C_W`.
- `timeKernel1`, `timeKernel2` - **`lem:P11-time-schur-kernels`**'s `N_1`, `N_2`, with the indicators of the near branch `I'` and the far branch `II'`.
- `muw` - **`eq:P11-mu`**, `mu_w(t,tau) = <tau>^nu (N_1 + N_2)`; the `<tau>^nu` cancels the kernels' own `<tau>^{-nu}` and is what hands that decay to the Schur step instead.

## Main theorems
- `le_Phisharp` — each fiber value is below the supremum; the only way `Phisharp` is used.
- `one_lt_nuP` — **`ν > 1`**, from `σ > b+d+10` and `b > 6`. This is the whole use of the parameter
  hierarchy in Layer D and it is what makes `c_ν` finite.
- `jbr_rpow_neg_eq` — `⟨τ⟩^{−ν} = (1+τ²)^{−ν/2}`, the form `AnalysisBase`'s one-dimensional
  integral estimates are stated at.
- `cnu_le` — `c_ν ≤ 1 + 1/(ν−1)`, an explicit finite majorant.
- `cnu_nonneg`, `integrableOn_jbr_rpow_neg_nuP` — positivity and the integrability the row Schur
  bounds consume.
- `Cstar_nonneg`, `timeKernel1_nonneg`, `timeKernel2_nonneg` — the three positivity lemmas.
- `setIntegral_le_const_mul_cnu` — the generic row bound: a nonnegative kernel dominated by
  `C·⟨τ⟩^{-ν}` integrates to at most `C·c_ν` over any `Ioc 0 T`, **with no `T` on the right**. Both
  row bounds are this at different `C`. It needs **no measurability of the kernel**:
  `integral_mono_of_nonneg` bounds a possibly-non-integrable nonnegative left side by an integrable
  majorant, which is exactly why the row half lands and the column half does not.
- `rowBound_timeKernel1` — **`lem:P11-time-schur-kernels`, row bound for `N₁`**:
  `∫_0^T N₁(t,τ)dτ ≤ 5^{b/2}c_ν`, every `t`, every `T`.
- `rowBound_timeKernel2` — **row bound for `N₂`**: `∫_0^T N₂(w,t,τ)dτ ≤ C_gap⟨w⟩^{sα}c_ν`.
- `setIntegral_le_const_mul_length` — the generic **column** bound: a nonnegative function bounded by `C` on `[a,b]` and by `0` off it integrates to at most `C·(b−a)` over any `Ioc 0 T`. Like the row helper, it needs no measurability of the integrand.
- `max_two_mul_le` — the slice-length estimate `max(2τ,2) ≤ τ + 2⟨τ⟩` for `τ ≥ 0`.
- `colBound_timeKernel1` — **column bound for `N₁`**: `∫_0^T N₁(t,τ)dt ≤ 2·5^{b/2}`, `T`-free. The slice-length half; **this is where `ν ≥ 1` is spent**, as against `ν > 1` for the rows. At `τ < 0` the kernel vanishes identically and the bound is trivial.
- `setIntegral_jbr_rpow_neg_two_le` — `∫_0^T ⟨t⟩^{-2}dt = arctan T < π/2`, by the fundamental theorem of calculus on `Ioc 0 T`.
- `colBound_timeKernel2` — **column bound for `N₂`**: `∫_0^T N₂(w,t,τ)dt ≤ (π/2)C_gap⟨w⟩^{sα}`, `T`-free. No slice needed — `⟨t⟩^{-2}` is integrable in `t` on its own and `⟨τ⟩^{-ν} ≤ 1` is discarded; the exact mirror of the row bound.

## Mathematical role
Opens Layer D. The four profile quantities are the objects every Layer-D estimate is stated in, and
`c_ν < ∞` is what both **row** Schur bounds of `lem:P11-time-schur-kernels` amount to.

**`ℝ≥0∞` is the point, not a convenience.** `\formal` N1: P11 contains no cancellation, so `Φ^♯`
can be an honest `⨆` with **no `BddAbove` obligation** — the `ℝ≥0∞`-valued `iSup` has no junk value,
so the `Real.sSup`-returns-`0` trap that `MATH-P09-closure` records, and that item 12 had to carry an
explicit hypothesis for, does not arise here at all. The single exception in the packet is item 30's
absorption step, which subtracts; out of scope.

**`c_ν` is `T`-free by construction** — the integral is over `(0,∞)`. `rem:P11-parameter-ledger`
records that `T < ∞` is used nowhere in `thm:P11-easy` and that it holds at `T = ∞` with the same
constant; a `T`-dependent constant here would be worthless to the bootstrap.

## Compatibility notes
The `page status` is **`partial`**, and honestly so: this file carries item 19's *definitions* and
item 21's *constant*, not their theorems. Item 19's bound `Phiflat_le_Ener` needs `lem:P11-sup`
(items 11a-11b); item 21's four suprema need the two time kernels `N_1`, `N_2` and, for the column
pair, the slice-length computation `{t : (t,τ) ∈ I'} ⊆ [τ, max(2τ,2)]`. Neither is landed.

`ν > 1` is needed twice for *different* reasons and the docstring records both: the row bounds need
it for `c_ν < ∞`, and the column bounds need `ν ≥ 1` for `2·5^{b/2}⟨τ⟩^{1−ν} ≤ 2·5^{b/2}`. That is
why `eq:P11-q-nu` must supply the inequality and not merely finiteness.

## Downstream users
`lem:P11-lsum` (item 20), `lem:P11-time-schur-kernels` (item 21), `lem:P11-majorant` (item 22) and
`thm:P11-easy` (item 23) — none landed; see `MATH-P11-slice2`.

## Deferred tasks
`MATH-P11-slice2`: **item 21 is complete** — all four Schur suprema. What remains is item 19's bound
`Phiflat_le_Ener`, item 20's estimate, and items 22 and 23. Item 22's `hsplit` is **pinned** in the
blueprint (read off `eq:P11-THL`); what remains there is the `T_nl` carrier, whose `i(ξ−kτ)·E(τ,ℓ)`
pairing is a dot product of two `EuclideanSpace ℂ (Fin d)` values. Item 19's bound and item 23 wait
on `lem:P11-sup` (items 11a–11b), for which every input is now in the tree.
