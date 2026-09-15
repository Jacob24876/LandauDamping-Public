---
module_path: LandauDamping/Limit/GlobalData/ModulusSameExponent.lean
import_path: LandauDamping.Limit.GlobalData.ModulusSameExponent
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - p22
  - global-data
  - gevrey
  - envelope
  - sobolev
  - same-exponent
---

# `LandauDamping/Limit/GlobalData/ModulusSameExponent.lean`

The Gevrey-envelope workhorse of `Limit/GlobalData/Modulus.lean` and
`Limit/GlobalData/Envelope.lean`, restated and reproved **at a single Gevrey exponent `P.s`**, for
the class of coefficient fields that carry an envelope at *every* radius. This is Stage B of
`_formalization/r2_real_blueprint.blueprint.md`, against register entry
`MATH-MAIN-same-exponent`.

## Main theorems

- `GevBoundEveryRadius` — the hypothesis: `∀ λ ≥ 0, ∃ G, GevBound λ s G c`. The constant may (and
  must) depend on the radius.
- `gevBoundEveryRadius_sepsMoment` — `Limit.sepsMoment ε a α` has one at `P.s`, from a polynomial
  order-`0` envelope on the data family alone. This is the landed `Limit.gevBound_sepsMoment` read
  at `s := P.s`; that lemma is already generic over any `0 < p < 2`.
- `gevBoundEveryRadius_sepsMomentTerm` — so does a single Leibniz summand of it, from a bare
  `EnvBound 0` on its datum.
- `gevBoundEveryRadius_of_pos` — an envelope at every *positive* radius is one at every radius.
- `gevBoundEveryRadius_of_gevBound_sstar` — a *single* envelope at the larger exponent `P.sstar`
  also gives one, so the hypothesis here is strictly weaker than the pinned lemma's.
- `gevSameExponentConst` — the explicit constant of the trade,
  `max(G,0)·(p/(sδ))^{p/s}e^{−p/s}` at `p = max r 0` and `δ = (λ₀−μ)/2`; `gevSameExponentConst_nonneg`.
- `sobolevGevreyWeight_mul_norm_le_sameExponent` — the pointwise workhorse **at that named
  constant**, from a **single** envelope, bought with the **radius gap** `μ < λ₀` rather than an
  exponent gap: `Ψ_{r,μ,P.s}(k,η)·‖c(k,η)‖ ≤ K·e^{−((λ₀−μ)/2)⟨k,η⟩^{P.s}}`. No sign condition on
  `μ`. Naming the constant is what lets it be quantified **before** the field, which
  `Limit/GlobalData/ModulusSameExponentClass.lean` does.
- `exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le` — its existential form, now a
  three-line corollary.
- `exists_sobolevGevreyWeight_everyRadius_exp_le` — its every-radius corollary, read at
  `λ₀ := μ + 2λ'`: at every real Sobolev order `r`, every weight radius `μ ≥ 0` and every margin
  `λ' > 0`, `Ψ_{r,μ,s}(k,η)·‖c(k,η)‖ ≤ K·e^{−λ'⟨k,η⟩^{P.s}}`.
- `exists_sq_sobolevGevreyWeight_everyRadius_exp_le` — its squared form.
- `weightedCoeffSq_ne_top_of_everyRadius` — item C1's conclusion, at a free order and one exponent.
- `weightedCoeffSq_ne_top_of_gevBound_sameExponent` — the same conclusion from a **single** envelope
  at `P.s` with `μ < λ₀`, which is the shape a *raw*, un-regularized family can meet.
- `exists_norm_gevreyMul_everyRadius_exp_le` — the same for the Gevrey-weighted carrier
  `Limit.gevreyMul`.

## Mathematical role

`Limit.exists_sobolevGevreyWeight_gevBound_exp_le` (Layer C's workhorse) beats
`Ψ_{r,μ,s}`, whose Gevrey factor is `e^{+μ⟨k,η⟩^{P.s}}`, against an envelope
`e^{−λ'⟨k,η⟩^{P.sstar}}` at **every** `μ ≥ 0`, with no relation whatever between `μ` and `λ'`. The
only thing that can pay for an unbounded `μ` against a fixed `λ'` is the **exponent gap**
`P.s < P.sstar` (`LDParameters.hs`): `⟨k,η⟩^{P.s} = (⟨k,η⟩^{P.sstar})^{ρ}` at `ρ < 1` is
`≤ δ⟨k,η⟩^{P.sstar} + C_δ` at arbitrarily small `δ`.

**At `P.sstar = P.s` that statement is false** — the counterexample is recorded in the register
entry `MATH-MAIN-same-exponent` — and it is false by design, not by an accident of the proof: the
lemma is built to absorb an arbitrary weight radius against an arbitrary envelope. No retype
repairs it.

What this module observes is that **the consumers never needed it**. Every object
`Limit/GlobalData/Forcing.lean` and `Limit/GlobalData/QuadCancel.lean` feed to that workhorse is
`S_ε`-regularized (`Limit.sepsMoment ε a α`), and such an object carries an envelope at *every*
radius — the outer Gaussian `e^{−ε²⟨k,η⟩²/2}` present in every Leibniz summand pays for any
`e^{+λ⟨k,η⟩^{P.s}}` whatsoever, because `P.s < 2`. Given that, the workhorse is a bookkeeping trade
with no exponent gap anywhere:

| slice of the surplus `λ₀ − μ` | what it pays for |
|---|---|
| `μ` (before the surplus) | the weight's Gevrey factor `e^{μ⟨k,η⟩^{P.s}}` |
| `(λ₀−μ)/2` | the weight's polynomial factor `⟨k,η⟩^{r}`, via `Analysis.rpow_mul_exp_neg_rpow_le` at `p = max r 0` |
| `(λ₀−μ)/2` | the conclusion's margin |

The every-radius form reads the envelope at `λ₀ := μ + 2λ'` and is exactly that table with the two
halves equal to `λ'`.

`LDParameters.hs` is used nowhere in this file except inside
`gevBoundEveryRadius_of_gevBound_sstar`, whose only purpose is to show the hypothesis is the weaker
one.

## Compatibility notes

- **The constant depends on `c` in the every-radius form, and not in the single-envelope one.**
  In `exists_sobolevGevreyWeight_everyRadius_exp_le` the envelope constant `G` is produced *from*
  `c` at the radius `μ + 2λ'`, so `K` cannot be hoisted outside `c`; the consumers of that form all
  instantiate at a single datum. The single-envelope form is different: `G` is a hypothesis there,
  `gevSameExponentConst` is explicit in it, and a class-uniform reading **is** available —
  `Limit/GlobalData/ModulusSameExponentClass.lean`, which is what the dominated-convergence
  majorants of `Limit/GlobalData/{Integrability,EnergyDeriv,ModulusSolution}.lean` need.
- **The margin is the full `λ'`, not `λ'/2` or `λ'/4`.** `λ'` is a free parameter of the statement
  rather than a radius read off the datum, so there is nothing to divide: a caller who wants margin
  `g` instantiates at `λ' := g`. Callers in `Limit/GlobalData/Forcing.lean` and
  `Limit/GlobalData/QuadCancel.lean` were retyped accordingly.
- **This module does not supersede `Limit/GlobalData/Envelope.lean`.** The order-free `_order`
  forms there remain the right statement for a consumer that genuinely holds only a single-radius
  `P.sstar` envelope. `Limit.regQuadLicence_of_gevBound` is no longer one — R2 Stage C removed its
  Gevrey hypothesis outright (`Limit/GlobalData/QuadPairingSameExponent.lean`) — but
  `Limit/GlobalData/Background.lean` (the exempt equilibrium path) and
  `Limit/GlobalData/QuadPairing.lean` as read by `Limit/GlobalData/QuadForcing.lean`'s
  `S_eps`-regularized slots still are. `Limit/GlobalData/EnergyDeriv.lean` and
  `Limit/GlobalData/Transcribe.lean` are **not** any more: the final stage of
  `MATH-MAIN-same-exponent` moved both onto the same-exponent estimates.
- **The radius gap is not a new parameter budget.** `weightedCoeffSq_ne_top_of_gevBound_sameExponent`
  needs `μ < λ₀`, and every caller has it for free: the weight radius is `lam P t`, which
  `LandauDamping.lam_lt_lam1` puts strictly below `P.lam1`, and the solution carrier of
  `Limit/Existence/Gevrey/` carries an envelope at **every** radius below `P.lam1`. No
  `LDParameters` field changed, and none needs to.
- **`max r 0`, no sign hypothesis on `r`.** Same device as `Limit/GlobalData/Envelope.lean`: the
  bracket is `≥ 1`, so `⟨k,η⟩^{r} ≤ ⟨k,η⟩^{max r 0}` with no case split.

## Downstream users

- `LandauDamping/Limit/GlobalData/Forcing.lean` — `norm_commCoeff_symbolB_le_outer`,
  `exists_norm_gevreyMul_mul_commCoeff_exp_le`, `summable_norm_integral_comm_pairing`,
  `habs_of_solution`, `hfinD_of_solution`, all retyped to `GevBoundEveryRadius P.s`.
- `LandauDamping/Limit/GlobalData/QuadCancel.lean` — `exists_norm_shearPairingIntegrand_exp_le`
  and `shearCancelLicence_of_gevBound`, likewise.
- `LandauDamping/Limit/GlobalData/QuadPairingSameExponent.lean` — the pairing splits that let the
  raw slot of a `Limit.PairingSplit` drop its Gevrey hypothesis altogether.
- `LandauDamping/Limit/GlobalData/QuadForcing.lean`, `LandauDamping/Limit/GlobalData/QuadEst.lean`
  — the call sites, which supply the hypothesis by `gevBoundEveryRadius_sepsMoment` and, for
  `QuadEst`'s two finiteness fields, use `weightedCoeffSq_ne_top_of_gevBound_sameExponent`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **No `alignment:` rows.** These are same-exponent forms of `Limit/GlobalData/Modulus.lean`'s and
  `Limit/GlobalData/Envelope.lean`'s own helpers, which carry no source label either; the labelled
  statements they serve carry their rows on the pages of the modules that state them.
- **`MATH-MAIN-same-exponent` is CLOSED (2026-09-04).** Stages B and C, which this module is,
  removed the exponent gap from the commutator/shear-cancellation chain, from the two licence
  discharges and from the public initial-datum class; the final stage moved
  `Limit.GevData.hingev` and the whole `Limit/Existence/Gevrey/` carrier chain it seeds to `P.s`
  (`_formalization/r2_hingev_migration.blueprint.md`). Nothing on the public datum path is at
  `P.sstar` any more.
- These declarations **are** in the axiom audit, in `Meta/AxiomsAudit/GlobalData.lean`'s R2 section
  — they are what the two licence discharges now run on, so their axiom sets are not inherited from
  the probes of the pinned chain. `HYG-axioms-audit-hard-cap` is unaffected: that file is 371 lines,
  well under the cap.
