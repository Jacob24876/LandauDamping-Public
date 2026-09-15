---
module_path: LandauDamping/Limit/Existence/Barrier/OrderSup.lean
import_path: LandauDamping.Limit.Existence.Barrier.OrderSup
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p20
  - barrier
  - graded
  - promotion-candidate
---

# `LandauDamping/Limit/Existence/Barrier/OrderSup.lean`

P20 graded barrier, blueprint §10 items 12 and 13: **the envelope of a whole velocity-moment order,
as a number**, and **the monotone hull of an `N`-indexed real sequence**. No estimate content; both
exist so that the graded Grönwall of `Barrier/GradedGrowth.lean` can be stated at all.

## Main definitions

- `envSupOrder` — the order-indexed twin of `Limit.envSup`:
  `envSupOrder q0 n b = sup { <k,eta>^{q0} ||b beta k eta|| : sum beta = n, k, eta }`, a supremum
  over an index set carrying the subtype slot `{beta // sum_j beta j = n}` on top of `envSup`'s
  `(k, eta)`. This is the unknown of the graded Grönwall.
- `monoHull` — `monoHull S n = 1 + sum_{j <= n} |S j|`: the monotone, nonnegative, `>= 1` hull of an
  arbitrary real sequence. GATE P20-C branch (C-i') hands the graded barrier an a-priori local
  envelope `S : N -> R` with none of those three properties, and every graded closure estimate needs
  all three.

## Main theorems

- `sSup_le_of_nonneg` — `sSup s <= S` from an upper bound, **with the empty set handled**: on `R`,
  `sSup empty = 0`, so the empty case needs and only needs `0 <= S`. The one place the emptiness
  split is made.
- `envSupOrder_eq_zero_of_isEmpty` — the degenerate dimension, named: when no multi-index has total
  order `n`, the range is empty and the supremum is its junk value `0`.
- `bddAbove_envSupOrder_range` — the defining range is bounded above by any envelope constant valid
  across the order.
- `envBound_envSupOrder` — `envSupOrder` is itself an envelope constant, at every multi-index of the
  order.
- `envSupOrder_le` — and it is the least one, **given `0 <= S`**.
- `envSupOrder_nonneg` — nonnegativity, with no hypothesis on `S`.
- `envSupOrder_le_add_of_sub` — `envSupOrder` moves by at most the envelope of the difference,
  uniformly over the order. This is the modulus of continuity that turns a time-Lipschitz graded
  family into a continuous `envSupOrder`.
- `monoHull_monotone`, `one_le_monoHull`, `monoHull_nonneg`, `le_monoHull` — the hull's four free
  properties, none of them hypothesising anything about `S`.

## Mathematical role

The graded barrier controls `momentOf w t beta` for **every** multi-index of a given total order by
a single real, so the per-order Grönwall of blueprint item 21 needs that real as a function of time.
`Limit.envSup` is the order-`0` version and does exactly this at `beta = 0`; `envSupOrder` is it
with the order's index set enlarged by the subtype slot, and every lemma is `envSup`'s proof with
that slot threaded through.

`monoHull` exists for a narrower reason and is worth stating plainly, because it is easy to mistake
for decoration. `Limit.rhsMomentEnvConst_le_of_order` — the collapse the whole graded estimate runs
on — carries `hmono : Monotone Sh`, `hnn : forall n, 0 <= Sh n` and `hone : 1 <= Sh 0`. The
a-priori local envelope that GATE P20-C branch (C-i') put on `hbarrierHi` is an existentially bound
`S : N -> R` with **none** of those. The hull supplies all three and dominates `S`, which is all any
consumer wants of it.

## Compatibility notes

- **The `d = 0` trap, measured rather than argued** (`run_acceleration.md` §3.8, blueprint risk
  R-H2). `{beta : Fin 0 -> N // sum_j beta j = n}` is **empty for every `n >= 1`** — `Fin 0 -> N` is
  a singleton whose sum is `0` — so at `d = 0` the whole index set is empty,
  `envSupOrder q0 n b = sSup empty = 0`, and the hypothesis
  `forall beta, sum_j beta j = n -> EnvBound q0 S (b beta)` is **vacuous**. Checked explicitly at
  `d = 0` (`n = 0` singleton, `n >= 1` empty), `d = 1` and `d = 2` before the lemmas were trusted.
  Three consequences, all in the signatures:
  - `envSupOrder_le` carries `0 <= S`, and is genuinely **false** without it (`S := -1`);
  - `envSupOrder_le_add_of_sub` carries `0 <= D`. **This is a correction to the blueprint's printed
    signature**, which flagged the trap for the first two `<=` lemmas and missed it here: at
    `d = 0`, `n >= 1` all three of its hypotheses are vacuous and both suprema are `0`, so the
    conclusion reads `0 <= D` and nothing else supplies it. Free at every call site.
  - `envSupOrder_nonneg` needs **no** hypothesis on `S`, and the blueprint's `0 <= S` is dropped:
    `sSup empty = 0` is already nonnegative. Dropping an unused hypothesis strengthens the
    statement.
- At `d >= 1` the index set is never empty (`Pi.single 0 n` has total order `n`), so nothing in the
  graded chain at a positive dimension ever meets the degenerate branch.
- **`monoHull` carries no Landau-damping content** — it is the monotone hull of a real sequence —
  and belongs in `AnalysisBase`. Landed here, in the packet that needs it, with a promotion entry
  (`PROM-P20-barrier-atoms`, extended in the same commit), exactly as
  `Limit.gronwallBound_le_mul_exp` was. **`envSupOrder` is *not* a promotion candidate**, for
  `Limit.envSup`'s own recorded reason: it is the least constant of this repository's
  `Limit.EnvBound`, a `Limit/` notion.
- No `alignment:` rows: neither item carries a source label. `source:` is set because the module
  exists for `prop:P00-continuation`'s graded estimate.

## Downstream users

`Limit/Existence/Barrier/GradedBudget.lean` (items 14–15) and, through it, the still-unwritten
`GradedClosure.lean` (item 18 instantiates `envSupOrder` at order `n + 1`), `GradedLip.lean`
(item 19 uses `envSupOrder_le_add_of_sub` and `monoHull`) and `GradedGrowth.lean` (item 21 runs the
Grönwall on `envSupOrder`).

## Deferred tasks

- `PROM-P20-barrier-atoms` — extended in this commit to cover `monoHull` as its fifth atom.
