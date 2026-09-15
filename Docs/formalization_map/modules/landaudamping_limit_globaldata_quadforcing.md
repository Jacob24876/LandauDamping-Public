---
module_path: LandauDamping/Limit/GlobalData/QuadForcing.lean
import_path: LandauDamping.Limit.GlobalData.QuadForcing
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - p22
  - global-data
  - licence
  - decomposition
---

# `LandauDamping/Limit/GlobalData/QuadForcing.lean`

P22 **Layer E part 5** — `Limit.RegQuadLicence` discharged at a Gevrey-bounded moment family.

## Main theorems

- `regQuadLicence_of_gevBound` — all five fields of `Limit.RegQuadLicence`.

## Mathematical role

`Limit.re_coeffPairing_regQuadMoment_decomp` — `eq:P08-decomp` on the coefficient carrier, the
declaration that closed `MATH-P22-moment-cancellation` by exit (a) — is proved under the five-field
bundle `Limit.RegQuadLicence`, whose only inhabitant was a **vanishing field coefficient**. This
module inhabits it at a genuinely nonzero field, from **three** inputs and no more:

1. a **polynomial order-`0`** envelope on the whole data family, which is what gives every
   `Limit.sepsMoment ε a β` a Gevrey envelope at *every* radius;
2. fibrewise measurability of the data family;
3. `ass:P08-R`'s square-summability of the weighted density off the zero mode, and
   `MATH-P08-Wreal`'s conjugate symmetry of the field row.

⚠ **There is no Gevrey hypothesis on the raw family.** There used to be (`hgev`, on the truncated
multi-index range), and it was the last hypothesis on this path that reached the pinned
`Limit.exists_sobolevGevreyWeight_gevBound_exp_le` — the lemma that is false once the two Gevrey
exponents agree (`MATH-MAIN-same-exponent`). It was removed outright, not retyped: see the
compatibility note below.

The five fields split three ways: `hLeib` is `Π_ε`'s finite mode support alone; `hSplitO` is
`Limit.pairingSplit_gevreyMul_of_everyRadius`, charging all of the decay to the regularized slot;
`hSplitI` and `hSplitV` are `Limit.pairingSplit_gevreyMul_of_gevBound` at the envelopes of
`Limit/GlobalData/QuadGevrey.lean`, both of whose slots are already `S_ε`-regularized; `hCancel` is
`Limit.shearCancelLicence_of_gevBound`, i.e. P21's Bβ5 made usable.

## Downstream users

`Limit/GlobalData/QuadSolution.lean`, which reads the four inputs off a genuine
`Limit.RegProfileSolution`.

## Compatibility notes

- **The radius bookkeeping, stated once.** Everything derived from the data family is taken at
  Gevrey radius `1`, and the objects carrying `Nonlinear.dtSymbol` at radius `1` from an input at
  radius `2`. No radius is optimized and none needs to be: `Limit.PairingSplit` is qualitative and
  `Limit.gevBound_sepsMoment` makes every radius free. The first slot `a α` keeps whatever radius
  its own envelope has, which is why `Limit.pairingSplit_gevreyMul_of_gevBound` takes the two radii
  separately.
- **Items 2 and 3 are standing hypotheses of the whole `Limit/Forcing/` chain, not new debt.**
  `hρ` is already a hypothesis of `Limit.forcingPre_of_solution` and `Limit.forcingPreQ_of_solution`;
  `hconj` is `MATH-P08-Wreal` / `MATH-P08-conjsym-open`, discharged by `Limit.fieldCoeff_conj`.
- **No sign condition on `t`**, the shear horizon being `T := |t|`.
- **`hCancel` no longer takes a radius.** R2 Stage B retyped
  `Limit.shearCancelLicence_of_gevBound`'s datum hypothesis to `Limit.GevBoundEveryRadius P.s`, so
  the call site discharges it by `Limit.gevBoundEveryRadius_sepsMoment` from input 1 alone — input
  2's Gevrey envelope is not read by this field at all. The reason is that the workhorse behind
  `hCancel` used to be `Limit.exists_sobolevGevreyWeight_gevBound_exp_le`, which is **false** at
  `P.sstar = P.s` (`MATH-MAIN-same-exponent`); the replacement is
  `Limit/GlobalData/ModulusSameExponent.lean`.
- **`hgev` is gone (R2 Stage C, 2026-09-04).** It used to be read by `hSplitO` alone, and that was
  the last route from this module to the pinned workhorse — through
  `Limit.pairingSplit_gevreyMul_of_gevBound` → `Limit.exists_prod_norm_gevreyMul_exp_le` →
  `Limit.exists_norm_gevreyMul_exp_le`, which spends the *first* (raw) factor's decay. The swap:
  `hSplitO`'s second slot is `Limit.sepsMomentTerm ε α γ (shearDot …)`, which
  `Limit.gevBoundEveryRadius_sepsMomentTerm` gives an envelope at every radius at `P.s` from a bare
  sup bound, and `‖gevreyMul r x‖·‖gevreyMul r' y‖ = (Ψ_{r+r',2λ(t),P.s}‖y‖)·‖x‖`
  (`Limit.sobolevGevreyWeight_mul_add`), so charging all the decay to the regularized slot leaves
  the raw one needing only `‖x‖ ≤ Sb α` — which input 1 already supplies. The public signature
  change propagated to `Limit.regQuadLicence_of_solution`,
  `Limit.regQuadLicence_of_solution_of_conj` and `Limit/GlobalData/Assembly.lean`.
- **`hSplitI`/`hSplitV` still go through the pinned workhorse, and that is not a gap on the
  `MATH-MAIN-same-exponent` path.** Both of their slots are `S_ε`-regularized, so the `P.sstar`
  envelopes they use come from `Limit.gevBound_sepsMoment_of_envZero` — free at any exponent — and
  not from the datum. Nothing in the datum's exponent budget reaches them.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **No `alignment:` rows.** `eq:P08-decomp`'s row sits on
  `landaudamping_limit_forcing_quaddecomp.md`; this module discharges its licence bundle and
  formalizes no displayed statement of its own.
- **`HYG-axioms-audit-hard-cap`** — not added to `Meta/AxiomsAudit.lean`.
