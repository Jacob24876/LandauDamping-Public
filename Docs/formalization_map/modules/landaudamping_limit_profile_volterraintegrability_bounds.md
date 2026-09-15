---
module_path: LandauDamping/Limit/Profile/VolterraIntegrability/Bounds.lean
import_path: LandauDamping.Limit.Profile.VolterraIntegrability.Bounds
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
tags:
  - landau-damping
  - p22
  - volterra
  - envelope
  - pointwise-bounds
---

# `LandauDamping/Limit/Profile/VolterraIntegrability/Bounds.lean`

P22 **Layer E item E3, part 1**: the two uniform pointwise bounds on the two terms of
`eq:reg-profile`, from the pointwise barrier envelope `Limit.EnvBound`.

## Main definitions

- `volterraBgBound` — `d * C_W * S * S_f0`, the uniform bound on the background term. `eps`-free,
  `s`-free, `k`-free, `xi`-free.
- `volterraNlBound` — `#supp Pi_eps * d * C_W * S^2 * (1 + |s|) * eps^{-1}`, the uniform bound on
  the quadratic term at time `s`. `k`-free and `xi`-free, linear in `|s|`.

## Main theorems

- `volterraBgBound_nonneg`, `volterraNlBound_nonneg` — the two positivity lemmas.
- `volterraBgBound_le`, `volterraNlBound_le` — monotonicity in the envelope budget (and, for the
  quadratic bound, in `|s|`), which is what lets one **window** constant replace the barrier's
  horizon-graded budget.
- `norm_gradVCoeff_zero_le` — the one power of `eta` that `grad_v f0` costs is paid by the
  equilibrium's envelope at order `q0 + 1`.
- `regBg_zero_apply` — the homogeneous collapse of the background term at `alpha = 0`, in the
  single-lattice-term form both the bound and the continuity argument consume.
- `norm_regBg_le_envBound` — `‖Bg(s)(k,xi)‖ <= volterraBgBound d C_W S S_f0`.
- `regQuad_eq_finsum` — `Pi_eps`'s finite support turns the quadratic term's lattice `tsum` into a
  `Finset` sum over `Limit.regModes`, with no summability hypothesis.
- `sepsSymbol_mul_norm_shift_le` — the Gaussian gain against the streaming symbol,
  `sigma_eps(k,xi)*‖xi - s.k‖ <= (1 + |s|)*eps^{-1}`.
- `norm_regQuad_le_envBound` — `‖Q(s)(k,xi)‖ <= volterraNlBound d heps C_W S s`.

## Mathematical role

`Limit.volterra_hprofile_of_solution` carries eight named integrability hypotheses, and every one
of them integrates a Gaussian in `xi` against one of these two terms. Reducing the whole block to
two *uniform* pointwise bounds is what makes the eight clauses one-liners downstream.

The two mechanisms are the two that are unavailable at `eps = 0`: `Pi_eps`'s finite mode support
(so the quadratic term's lattice sum is finite and needs no decay) and the Gaussian symbol
`sigma_eps` (which pays for exactly the one power of the bracket that the streaming multiplier
`i(xi - s.k)` spends, with the explicit constant `eps^{-1}`).

## Downstream users

`LandauDamping/Limit/Profile/VolterraIntegrability/Continuity.lean` (the collapse and the finite
sum), and `LandauDamping/Limit/Profile/VolterraIntegrability.lean` (the bounds).

## Compatibility notes

- The equilibrium's envelope is consumed at order `q0 + 1`, not `q0`. That is exactly the order
  `Limit.MomentData.hf0env` is stated at, and the reason is here: `grad_v f0` costs one power of
  the velocity frequency, and `|v_j| <= ‖v‖ <= <0,v> <= <0,v>^{q0+1}`.
- Only `f0 0` is needed, never `f0 (0 - e_j)`: at `alpha = 0` the Leibniz remainder's coefficient
  is the cast of the natural number `0`. That collapse is the **landed**
  `Limit.gradVCoeff_zero_apply` (`Limit/Existence/Continuity.lean`), which this module imports
  rather than re-proving — an earlier draft declared a second copy of it and
  `formalization_index.py check` caught the duplicate.
- `volterraNlBound` is stated with **no sign condition on `s`** — the `(1 + |s|)` is two-sided —
  because `Limit.volterra_hprofile_of_solution`'s `hbgxi`/`hnlxi` quantify over every real time,
  not only over the window.

## Deferred tasks

None.
