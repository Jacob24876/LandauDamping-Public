---
module_path: LandauDamping/Volterra/Resolvent/Bound.lean
import_path: LandauDamping.Volterra.Resolvent.Bound
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: p10-density-volterra-reduction
alignment:
  - label: eq:P10-Cres
    declaration: Cres
    status: proved
    divergence: `C_res = 8 C_0 / gamma` is an upper bound for the kernel's `L^1(0,infinity)` mass
      `8 C_0 / (gamma |k|^2)`, uniform in the nonzero mode; the exact mass is
      `Volterra.Resolvent.integral_resKernelMaj`.
  - label: thm:P10-resolvent-bound
    declaration: Nb_resConv_le
    status: proved
    divergence: clause (ii) only, the `N_b` bound `eq:P10-thm-bound`. Two hypotheses of the source
      are retained but unused, and the module docstring says so — the majorization is pointwise
      and the norms are monotone in a dominating function, so neither positivity of `T` nor
      measurability of the resolvent is consumed.
  - label: thm:P10-resolvent-bound
    declaration: integrableOn_resolvent_mul
    status: proved
    divergence: clause (i) only, absolute convergence of the inner integral (`it:thm-int`). It is
      proved at **every** time in the interval, not merely almost every time; the source's a.e.
      form is the one stated. Measurability of the resolvent and of the datum are carried as
      hypotheses, which the source leaves implicit and without which the Lean statement is false.
  - label: lem:P10-schur
    status: not-formalized
    divergence: deliberately not written. The transported kernel is majorized by a genuine
      convolution kernel (`lem:P10-kernel-major`), so the estimate goes through
      `Volterra.volterra_absorption_Lp` at `p = 2` — the base's Young layer, already load-bearing
      — as `rem:P10-young` allows. Nothing in P10 needs the abstract Schur test, and writing it
      would add a new abstract lemma with a joint-measurability hypothesis for the same constant.
tags:
  - landau-damping
  - volterra
  - resolvent
  - young-inequality
  - harmonic-analysis
---

# The weighted resolvent bound `thm:P10-resolvent-bound` (P10 Layer C.1)

## Main definitions
- `resConv` -- the per-mode resolvent operator `(R * H)(t,k) = integral over (0,t] of R(t-tau,k) H(tau,k)`.
- `resKernelMaj` -- **`eq:P10-major`'s majorizing kernel** `m_k(u) = C_0 |k|^{-1} e^{-(gamma/8)|k|u}`, a function of the time separation alone.
- `Cres` -- **`eq:P10-Cres`**: `C_res = 8 C_0 / gamma`, `T`-free by construction.
- `resMaj` -- the majorizing causal convolution `m_k * G`, written out as a named function because `cor:P10-reduction` needs an a.e.-strongly-measurable majorant for `R * H`.

## Main theorems
- `resConv_def`, `resKernelMaj_def`, `Cres_def`, `resMaj_def` -- the four unfolding lemmas.
- `resConv_eq_causalConv` -- the bridge to the scalar causal convolution of `CausalAlgebra.lean`.
- `resKernelMaj_nonneg`, `Cres_nonneg`, `resMaj_nonneg` -- the three positivity lemmas.
- `continuous_resKernelMaj` -- continuity of the majorizing kernel.
- `integrableOn_resKernelMaj` -- it is `L^1((0,infinity))` for `gamma > 0` and `k` nonzero.
- `integral_resKernelMaj` -- **the closed-form kernel mass** `8 C_0 / (gamma |k|^2)`.
- `eLpNorm_resKernelMaj_le` -- the mass is at most `C_res`, uniformly in the nonzero mode, because `|k| >= 1`.
- `memLp_resMaj`, `eLpNorm_resMaj_le` -- membership and the Young absorption bound for the majorizing convolution.
- `norm_resolvent_le` -- a `T`-uniform sup bound on each mode slice of the resolvent over `[0,T]`, with no sign hypothesis on `gamma`.
- `wAbsTrunc_resConv_le` -- **the pointwise heart**: the truncated weighted modulus of the resolvent output is dominated by `m_k * (truncated weighted modulus of the datum)`.
- `NbSqMode_resConv_le` -- clause (ii) per mode.
- `Nb_resConv_le` -- **`thm:P10-resolvent-bound`(ii) / `eq:P10-thm-bound`**: `N_b[R * H] <= C_res N_b[H]`, uniformly in `T`.
- `integrableOn_slice` -- the datum is `L^1` on every causal slice, from `eq:P10-dominated` and `L^2` on a finite-measure set.
- `integrableOn_resolvent_mul` -- **`thm:P10-resolvent-bound`(i)**: the inner integral converges absolutely.

## Mathematical role
Layer C's estimate. Per mode: bound the weighted output by the transported kernel against the
weighted datum, replace the transported kernel by `m_k(t-tau)` using `lem:P10-kernel-major`, and
apply Young. The mode sum is then `Nb_le_of_mode_le`, not a Minkowski inequality, because `C_res`
is `k`-free.

Clause (i) is the `[0,infinity]`-to-`L^1` seam (`it:ennreal`): clause (ii) carries **no**
integrability hypothesis, because finiteness of `N_b[H]` implies the inner integral converges.
That implication is exactly clause (i), which is why the source states them as one theorem in two
parts and why the Lean statement is silent where the source would be vacuous rather than
asserting something about a junk `0`.

## Downstream users
`Volterra.Resolvent.reduction` and `reduction_Rho_eps` (`Reduction.lean`).

## Compatibility notes
**Young, not Schur** (`rem:P10-young`, `it:schur-vs-young`; blueprint finding F-Schur reverses the
source's own preference). Two consequences: no new abstract lemma is introduced, and no joint
`(t,tau,k,l)` measurability hypothesis is needed. The repository *does* carry a Schur test
(`LandauDamping/Base/SchurTest.lean`, `schur_test_l2`), contrary to the blueprint's claim that it
is absent from both repositories -- but it is stated for a **two-mode** kernel on `[0,infinity)`
against the product measure `mu_t (x) count`, so instantiating it here would require encoding the
diagonal and its joint measurability, which is strictly more work than the Young route for the
same constant.

`Volterra.eLpNorm_A_volterraOp_le` does not subsume `thm:P10-resolvent-bound`: its kernel
hypothesis `ModelKernelBound` cannot be satisfied by a resolvent (it forces `K 0 k = 0`), its
weight is at a frozen `lambda`, it carries no time weight, and it works on `(0,infinity)` where
P10 works on `(0,T]` with `T`-free constants.

## Deferred tasks
None. Items 15-16 of the blueprint (`def:P10-Kern` and the reduction instantiated at it) are an
optional second slice and are tracked on `Reduction.lean`'s page as `not-formalized`.
