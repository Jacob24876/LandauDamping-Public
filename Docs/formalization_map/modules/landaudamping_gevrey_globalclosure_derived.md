---
module_path: LandauDamping/Gevrey/GlobalClosure/Derived.lean
import_path: LandauDamping.Gevrey.GlobalClosure.Derived
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p14-global-bootstrap-closure
tags:
  - bootstrap-quantities
  - continuity
  - finiteness
  - gevrey-radius
  - landau-damping
---

# What `GlobalData` derives rather than assumes

Every fact P14's closure needs about the two bootstrap quantities, obtained from the standing
regularity of `GlobalData` and nothing else. The point of the module is negative: each item here
was a candidate hypothesis field and is a theorem instead.

**No `alignment:` row.** Each P14 label whose mathematics appears here is claimed where that
mathematics lives — `cor:P14-Ener-cont`, `cor:P14-g-cont` and `def:P14-quantities` on
`landaudamping_gevrey_bootstrapcontinuity_energy`, `cor:P14-Rho-cont` and
`lem:P14-integral-cont` on `landaudamping_gevrey_bootstrapcontinuity_density`, and P09's (Λ) on
`landaudamping_gevrey_radius`. The declarations below are *instantiations* of those results at
the bundle, plus two seam lemmas that formalize nothing in the source. Claiming a label twice
would put two independent fidelity verdicts on one statement.

## Main theorems

- `lam_nonneg` — `0 ≤ λ(t)` at every real `t`, from `lamInf_pos` and `lamInf_lt_lam`.
- `neg_deriv_lam_ge_on_Icc` — P09's (Λ) with `c_λ = a·δ`, restricted to a window `[0,T]`.
- `a_mul_delta_pos` — `0 < a·δ`, the positivity of that constant.
- `measurable_rhoIntegrand` — the `Rho_ε` time-density is measurable, from per-mode
  measurability of `ρ̂_ε`.
- `lintegral_rhoIntegrand_eq_tsum_NbSqMode` — Tonelli: the lower integral of that density over
  `(0,T]` is the punctured mode sum of P10's `NbSqMode`.
- `Nb_ne_top_of_lintegral_rhoIntegrand_ne_top` — P13's H25 from that finiteness.
- `GlobalData.continuousOn_enerFun`, `GlobalData.bddAbove_enerFun` — `𝖤` is continuous on
  `[0,∞)`, hence bounded on each window; the second is `EnergyScalars.bddE` and P13's H37.
- `GlobalData.continuousOn_Ener_eps`, `GlobalData.monotoneOn_Ener_eps` — the two facts the
  clopen closure needs of the energy quantity.
- `GlobalData.measurable_rhoIntegrand`, `GlobalData.continuousOn_Rho_eps`, `GlobalData.monotoneOn_Rho_eps` — the same three on the density side.
- `GlobalData.Nb_ne_top`, `GlobalData.Rho_eps_eq_Nb_toReal` — P13's finiteness hypothesis and
  the `N_b ↔ Rho_ε` bridge, both on the bundle.

## Mathematical role

### The two seam lemmas

`lintegral_rhoIntegrand_eq_tsum_NbSqMode` is the one place P14 crosses from the `Rho_ε` spelling
of the density quantity to P10's `N_b` spelling at the level of *finiteness* rather than value.
Both sides run over the **punctured** lattice — that is the packet's repair R2 — so no zero-mode
correction appears and no `hzero` hypothesis is needed; before the repair the two objects were
indexed differently and the bridge ran the wrong way. `Nb_ne_top_of_lintegral_rhoIntegrand_ne_top`
then turns one finiteness field into P13's H25, which is why `GlobalData` carries a single
`hfinRho` for three consumers.

### Why (Λ) is a theorem here

`EnergyBootstrap.absorption_of_bootstrap` takes (Λ) as a hypothesis with a free `c_λ`, and until
the `DEC-10` Slice B packet landed it had **no Lean consumer at all**. The packet's gate G-E is
exactly the discovery that, at P01's closed-form Gevrey radius, (Λ) reads `c_λ ≤ 0` at `t = 0`
while the absorption's own smallness forces `c_λ > 0` — so any bundle carrying it as a field was
not known to be inhabited. Slice B's tail-integral radius `λ†` has `deriv (lam P) 0 < 0`, and
`neg_deriv_lam_ge` is (Λ) with `c_λ = a·δ`. `neg_deriv_lam_ge_on_Icc` is that bound in the
window shape the absorption asks for.

`lam_nonneg` is stated at **every real `t`**, not on the half-line, because the absorption's
`hlamnn` is unrestricted — it evaluates `λ` at `0` as well as on the window. That is available
only because `λ† ≥ λ_∞ > 0` everywhere after the redefinition.

## Regime

The forward half-line `Set.Ici 0` throughout, or a window `Set.Icc 0 T` / `Set.Ioc 0 T` with
`0 ≤ T`. The one exception is `lam_nonneg`, which holds at every real argument.

## Downstream users

`GlobalClosure/Improvement.lean` and `GlobalClosure/Main.lean`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The page is `partial` because every statement is conditioned on a `GlobalData`, whose
  `hmod` field is register entry `DEC-P19-ener-modulus` and which nothing in this repository
  constructs (register entry `MATH-P14-improvement-plumbing`).
