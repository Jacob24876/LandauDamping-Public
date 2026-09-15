---
module_path: LandauDamping/Limit/GlobalData/Envelope.lean
import_path: LandauDamping.Limit.GlobalData.Envelope
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p09-energy-bootstrap-improvement
tags:
  - landau-damping
  - p22
  - global-data
  - gevrey
  - envelope
  - sobolev
---

# `LandauDamping/Limit/GlobalData/Envelope.lean`

P22 **Layer D** infrastructure: `Limit/GlobalData/Modulus.lean`'s Gevrey-envelope workhorse with
the Sobolev order freed.

## Main theorems

- `exists_sobolevGevreyWeight_gevBound_exp_le_order` — the pointwise workhorse at an **arbitrary
  real** Sobolev order `r`: a Gevrey envelope at any radius `λ' > 0` beats `Ψ_{r,μ,s}` at any
  weight radius `μ ≥ 0`, with margin `e^{−(λ'/4)⟨k,η⟩^{s_*}}`.
- `exists_sq_sobolevGevreyWeight_gevBound_exp_le_order` — its squared form, at margin `λ'/2`.
- `weightedCoeffSq_ne_top_of_gevBound_order` — Layer C item C1 at a free Sobolev order.
- `lintegral_ofReal_exp_neg_jbr_rpow_ne_top` — the fibre-only companion of
  `Limit.tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top`.

## Mathematical role

Layer C proved that a Gevrey envelope at **any** positive radius beats the Sobolev–Gevrey weight at
**every** weight radius, because `LDParameters.hs` makes the weight's Gevrey exponent `P.s` strictly
smaller than the envelope's `P.sstar`. That statement is pinned at the **energy** Sobolev order
`P.sigma + 1`, which is the only order Layer C consumes. Layer D consumes three others:

| consumer | order | radius |
|---|---|---|
| `Limit.hfinD_of_solution` (`GlobalData09.forcingPre`'s dissipation slot) | `σ + s/2 + 1` | `lam P t` |
| `Limit.summable_norm_integral_comm_pairing` (the commutator pairing's `𝖡·𝖡` term) | `2σ + 3` | `2·lam P t` |
| `Limit.summable_norm_integral_comm_pairing` (its streaming term) and `Limit.thetaZeroSq_equilibriumFibre_ne_top` | `σ + 2` | `lam P t`, `P.lam1` |

**The blueprint priced `hfinD` as "free from C1, because C1's order is a parameter". It is not a
parameter** — C1 is written at `P.sigma + 1` — and this module is the repair. The repair is a
*reduction*, not a re-derivation: writing
`Ψ_{r,μ,s} = ⟨k,η⟩^{r−σ−1}·Ψ_{σ+1,μ,s}` (an unfolding of the definition, one `Real.rpow_add`) and
`p := max (r − σ − 1) 0 ≥ 0`, the surplus obeys `⟨k,η⟩^{r−σ−1} ≤ ⟨k,η⟩^{p}` because the mixed
bracket is `≥ 1`, and `Analysis.rpow_mul_exp_neg_rpow_le` absorbs `⟨k,η⟩^{p}` into a **quarter** of
the envelope's radius. That quarter is the whole cost: the margin drops from Layer C's
`e^{−(λ'/2)⟨k,η⟩^{s_*}}` to `e^{−(λ'/4)⟨k,η⟩^{s_*}}`, which no Layer D consumer notices, since all
four consume the majorant only through
`Limit.tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top`'s free rate.

**No sign hypothesis on `r`.** The `max … 0` handles both `r ≤ σ + 1` (where the surplus is
`≤ 1` outright) and `r > σ + 1` in one line, so there is no case split anywhere in the file, and
consumers at `r = P.sigma + P.s/2 + 1` — an order whose sign relative to `σ + 1` depends on `P.s`
— need not argue about it.

## Compatibility notes

- **This module does not supersede `Limit.weightedCoeffSq_ne_top_of_gevBound`.** At
  `r = P.sigma + 1` the order-free form gives the same conclusion with a weaker margin, so Layer C's
  consumers are better served by Layer C's own statement; nothing here is a wrapper of a wrapper.
- **The order shift is proved inline rather than through
  `Limit.sobolevGevreyWeight_order_shift`.** That lemma lives in `Limit/Forcing/Lattice.lean`, which
  this file deliberately does not import — the whole point of the module is to sit *below* the
  `Limit/Forcing/` chain so that both `Limit/GlobalData/Forcing.lean` and
  `Limit/GlobalData/Background.lean` can read it. The inline proof is three lines.
- **`lintegral_ofReal_exp_neg_jbr_rpow_ne_top` is not the `k = 0` slice of its lattice sibling.**
  It integrates over the velocity fibre alone against `Limit.jbr`, which is what
  `Background.thetaZeroSq` reads; the lattice version's summand is indexed by the mode and its
  bracket is `CylinderFourier.mixedBracket`.

## Downstream users

- `LandauDamping/Limit/GlobalData/Forcing.lean` — P22 item D1's `habs` and `hfinD`.
- `LandauDamping/Limit/GlobalData/Background.lean` — P22 item D1's `hbg`, through the `Θ⁰` budget.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **No `alignment:` rows.** The four declarations are order-parametric forms of
  `Limit/GlobalData/Modulus.lean`'s own helpers, which carry no source label either; the labelled
  statements they serve (`eq:P09-pointwise`'s hypothesis slots, `eq:P07-Theta0`, `eq:P09-Ibounds`)
  carry their rows on the pages of the modules that state them.
- **`HYG-axioms-audit-hard-cap`** — these declarations are not added to `Meta/AxiomsAudit.lean`,
  for the same reason P22 Layers A and C did not add theirs: that file is already over
  `check_file_sizes.py`'s hard cap and the entry's priced route is the split.
