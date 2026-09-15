---
module_path: LandauDamping/Gevrey/Density/Initial.lean
import_path: LandauDamping.Gevrey.Density.Initial
namespace: LandauDamping
dependency_layer: Kinetic
status: partial
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-weight-domination
    declaration: jbr_rpow_mul_streamSymbolA_le_sharp
    status: partial
    divergence: the source's regime `t >= 0` is carried as an explicit hypothesis, and the
      statement says nothing outside it; this page previously recorded the hypothesis as dropped
      (the comparisons were sign-free under P01's radius), but P09 Slice B's derivative-first
      `lam` decreases on all of the real line, so `lam(t) < lam1` and with it this bound now hold
      only for `t >= 0`. Retyped 2026-09-04 from `P.sstar` to `P.s` (`MATH-MAIN-same-exponent`):
      the `s` form is strictly stronger, since the step this bound spends is `lam(t) <= lam1` and
      not the exponent widening `<K>^s <= <K>^{s_star}` the old statement also carried.
  - label: lem:P11-weight-domination
    declaration: jbr_rpow_mul_streamSymbolA_le_sharp_time
    status: partial
    divergence: the time-bracket reading of the same bound, the form `thm:P11-initial`
      integrates; it inherits the bracket form's `t >= 0` regime, which since P09 Slice B is a real
      hypothesis rather than a dropped one.
  - label: lem:P11-Jsup
    declaration: sup_conv_le_of_symbol_le
    status: partial
    divergence: two signature changes, both disclosed. (a) The lemma is **generalized** from the
      source's regularizer to an arbitrary symbol `m` with `|m| <= 1`, so that `m = sigma_eps` and
      `m = Pi_eps(k)` are both one-line corollaries and no declaration here mentions the
      regularizer; this is the source's own `\formal` request for slice 1, carried further.
      (b) A boundedness hypothesis `hbdd` on the weighted fiber supremum is **added**, because the
      right-hand side is a real `iSup` whose Mathlib junk value on an unbounded range is `0` —
      without it the statement is false, not merely unprovable. An integrability hypothesis
      `hint` for the smeared modulus is also carried explicitly.
tags:
  - landau-damping
  - p11
  - density
  - regularizer
  - gevrey
  - supremum
---

# The regularizer passes the weighted supremum (P11 items 12, 13)

## Main theorems
- `jbr_rpow_mul_streamSymbolA_le_sharp` — **`lem:P11-weight-domination`
  (`eq:P11-weight-domination`), bracket form**: `⟨t⟩^b 𝒜(t,k,kt) ≤ 𝖣(k,kt)·⟨k,kt⟩^{-5}` for every
  nonzero mode `k`, where `𝖣 = W_{σ+b+5,λ₁,s}` is the weight of `SmallData`. Three comparisons:
  `⟨t⟩^b ≤ ⟨K⟩^b` (item 3, the only use of `k ≠ 0`), `e^{λ(t)⟨K⟩^s} ≤ e^{λ₁⟨K⟩^{s}}`, and the
  exponent bookkeeping `σ+b = (σ+b+5)−5`.
- `jbr_rpow_mul_streamSymbolA_le_sharp_time` — **the time form**:
  `⟨t⟩^b 𝒜(t,k,kt) ≤ 𝖣(k,kt)·⟨t⟩^{-5}`, the form `thm:P11-initial` integrates against
  `∫₀^∞⟨t⟩^{-10} = 35π/256`. Follows from the bracket form because `-5 < 0`, so the larger base
  gives the smaller power.
- `sup_conv_le_of_symbol_le` — **`lem:P11-Jsup` (`eq:P11-Jsup`), at an arbitrary bounded symbol**:
  `Ψ(k,η)·|∫ Θ_ε(η−ξ) m(k,ξ) â(k,ξ) dξ| ≤ 2^{r/2}Γ_*(r,μ,p)·sup_ξ(Ψ(k,ξ)|â(k,ξ)|)`. Four steps:
  `|∫f| ≤ ∫|f|` with `|m| ≤ 1`; the weight moved from `η` to `ξ` by `lem:P11-symbol-split` at the
  split `(k,η) = (k,ξ)+(0,η−ξ)`, costing `2^{r/2}e^{μ⟨η−ξ⟩^p}⟨η−ξ⟩^r`; the field pulled out at
  the supremum; and `lem:P11-heat` on what remains, after reflection-and-translation invariance.

## Mathematical role
The two pointwise facts `thm:P11-initial` composes. Item 13 says the bootstrap weight is dominated
by the data weight on the kinetic line with five orders of decay to spare — which is why the sharp
norm carries `σ+b+5` and not `σ+b`. Item 12 says the smearing costs the constant
`2^{r/2}Γ_*(r,μ,p)` in the weighted supremum norm, and `C5` of the source is explicit that a
formalizer who writes `1` there cannot close the step.

## Compatibility notes
**Item 12 is stated at an arbitrary bounded symbol `m`, deliberately.** No declaration in this file
mentions `Jeps`, `Seps`, `Π_ε` or `σ_ε`, so the file — and with it the whole of P11 Layer B — is
independent of the P11 repair by construction. `m = σ_ε` recovers the source's `J_ε` statement and
`m = Π_ε(k)` the repaired `J^♭_ε` one, each in one line (`lem:P11-repair-inert`).

**The added `hbdd` is a correction, not a shortcut.** The blueprint's signature for item 12 omitted
it; its probe certifies elaboration, not truth. `⨆ ξ, (Ψ(k,ξ)|â(k,ξ)|)` is `Real.sSup` of a range,
which is `0` when the range is unbounded above, so the statement without `hbdd` has a positive left
side against a zero right side. This is exactly the trap the blueprint's own §Risks 4 names, and
the hypothesis follows the pattern `MATH-P09-closure`'s `bddE` field prescribes. In the source the
supremum is the quantity being estimated and is finite by construction.

**The Gevrey exponent moved to `P.s` on 2026-09-04** (`MATH-MAIN-same-exponent`, R2 Stage A),
tracking the same retype of `SmallData`/`gevreyNormSharp` in `Gevrey/InitialBounds.lean`. Item 13's
old `s_*` statement chained two steps — `lam(t) <= lam1` *and* `<K>^s <= <K>^{s_*}` — where only the
first does any work; dropping the second gives a smaller right-hand side at the same cost, so the
`P.s` form supersedes the `s_*` form outright and its single consumer
(`Density.Nb_Hin_le`) is strictly better off. Item 12 is untouched: it was already generic over any
exponent in `(0,1]`.

## Downstream users
`thm:P11-initial` (blueprint item 14) and `thm:P11-easy` (item 23), neither yet landed;
`lem:P11-repair-inert` (item 29) in the P11 repair slice.

## Deferred tasks
Blueprint item 14 (`thm:P11-initial`, with its constant `C_in`) is **not landed**: it needs
`lem:P11-sup` (items 11a-11b), which needs the symbol-derivative bounds of items 9-10. Those three
are the P11 blueprint's own §Risks 1-2 and are the cost centre two earlier packets (P08, P09) also
declined. The two inputs item 14 does not share with them are complete here.

## R11 Part A -- the weight domination at a parameter radius (2026-09-11)

`jbr_rpow_mul_streamSymbolA_le_sharp` and `jbr_rpow_mul_streamSymbolA_le_sharp_time` gained
`{mu : R} (hmu : lam P t <= mu)` and state their right-hand side at `mu` rather than at
`lambda_1`. Taking `mu := P.lam1` with `(lam_lt_lam1 P ht).le` recovers the landed statements
verbatim, so this is a pure generalization; the single real edit is the exponential comparison,
which only ever spent `lam P t <= lambda_1` in the first place. The datum's density estimates now
run at the reduced radius `Limit.datumRadius P`, which is what `Limit.initialClass_of_momentGev`
needs.
