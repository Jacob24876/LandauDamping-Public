---
module_path: LandauDamping/Gevrey/InitialBounds.lean
import_path: LandauDamping.Gevrey.InitialBounds
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p01-bootstrap-norms
alignment:
  - label: ass:P01-small
    declaration: SmallData
    status: partial
    divergence: the paper's budget is a sum of L²_{z,v} multiplier norms, while the
      Lean reads it through the Option-A coefficient-side surrogate of
      BootstrapQuantities; the structure also carries an explicit `finite` field
      (𝓜(W^♯, fin α) ≠ ⊤) that the paper leaves implicit in writing a finite norm,
      and which is load-bearing because ENNReal.toReal is not monotone across ⊤.
  - label: lem:P01-initial
    declaration: initial_bounds
    status: proved
    divergence: the paper obtains Ener_ε(0) ≤ ε₀ by applying ass:P01-small to
      f_ε(0), treating f_ε(0) = f_{ε,in} as definitional; the Lean carries that
      identification as an explicit hypothesis `hinit` on admissible α (the
      Q-HUMAN-1 firewall), so the theorem is conditional on it. Both quantities are
      read through the Option-A surrogate.
  - label: lem:P01-initial
    declaration: Rho_eps_zero
    status: proved
    divergence: the density half in isolation; unconditional, needing neither the
      small-data assumption nor the initial-data identification.
  - label: lem:P01-initial
    declaration: Ener_eps_zero_le
    status: proved
    divergence: the energy half in isolation, carrying the same explicit `hinit`
      identification and Option-A reading as the bundled statement.
tags:
  - initial-bounds
  - bootstrap-quantities
  - gevrey
  - small-data
  - sharp-weight
  - option-a
  - enn-real
  - landau-damping
---

# Initial bounds for the bootstrap quantities (MR4, `lem:P01-initial`)

At the initial time both D3 bootstrap quantities sit under their budgets:
`Rho_ε 0 = 0` and `Ener_ε 0 ≤ ε₀`, bundled as `initial_bounds`. Between them sit the D7 sharp
comparison weight, the D4 small-data predicate, and a two-step bridge from a *pointwise* weight
domination to a bound between surrogate norms.

## The asymmetry between the two halves

The density half is **free**: `Rho_eps` integrates over the half-open `Set.Ioc 0 T`, empty at
`T = 0`, so `Rho_eps_zero` needs no hypothesis at all. Choosing `Ioc` over `Icc` in the
definition is what buys that.

The energy half is not free, and the reason is worth stating precisely: comparing
`gevreyNormB P 0 a` with `gevreyNormSharp P a` compares two `ENNReal.toReal` values, and
**`toReal` is not monotone across `⊤`** — it sends `⊤` to `0`. So without finiteness of the
larger quantity the inequality can be outright **false**, not merely unprovable. That is why
`SmallData` carries `finite` as a field rather than deriving it, and why
`gevreyNormB_zero_le_gevreyNormSharp` takes `hfin`.

## Main definitions

- `gevreyNormSharp` — the D7 comparison-weight surrogate norm `√(𝓜(W^♯, a))` against the
  **static** sharp weight `W^♯ = ⟨k,η⟩^{σ+b+5}·exp(λ₁⟨k,η⟩^{s∗})`. Unlike the time-dependent
  `gevreyNormA`/`gevreyNormB`, this is the fixed upper weight in which the D4 small-data
  normalization is expressed.
- `SmallData` — the D4 predicate that the abstract initial family `fin` is `ε₀`-small in the
  sharp norm: `eps_pos` (budget positive), `finite` (each admissible coefficient in the sharp
  Gevrey space), `budget` (total sharp-norm sum `≤ ε₀`). The identification
  `f_ε(0) = f_{ε,in}` is deliberately **not** a field — it is carried at the use site.

## Main theorems

- `Rho_eps_zero` — **MR4 density half**, unconditional: `Set.Ioc 0 0 = ∅`, so the inner
  `lintegral` is `0` and `√((0 : ℝ≥0∞).toReal) = 0`.
- `Ener_eps_zero_eq` — `Ener_ε` at `T = 0` collapses to the bare `t = 0` multi-index sum, via
  `Set.Icc_self`, `Set.image_singleton` and `csSup_singleton`. No hypothesis.
- `gevreyNormSharp_def` — the `rfl` display.
- `gevreyNormSharp_nonneg` — unconditional, a `Real.sqrt`.
- `gevreyWeightB_zero_le_gevreyWeightSharp` — **the pointwise weight half**: `W^B_0 ≤ W^♯` at
  every `(k, η)`. Both sides are `sobolevGevreyWeight`s (`⟨k,η⟩^· * exp(·)`) while `symbolB_eq`
  orders the factors the other way, so this is `symbolB_zero_le` modulo `mul_comm` on each side.
  No hypothesis — the parameter inequalities live inside `symbolB_zero_le`.
- `gevreyNormB_zero_le_gevreyNormSharp` — **the per-field norm half**: `Real.sqrt_le_sqrt`
  reduces to `ENNReal.toReal_mono hfin hQ`, with `hQ` the `𝓜`-level transfer of the pointwise
  bound. `hfin` is essential; see above.
- `Ener_eps_zero_le` — **MR4 energy half**: `Ener_eps_zero_eq`, then `Finset.sum_le_sum` with the
  norm half, then `hsmall.budget`.
- `initial_bounds` — **the MR4 deliverable** as one citable conjunction.

## One hypothesis disappeared, because the base lemma is stronger

The source routes the `𝓜`-level transfer through
`GevreyWeightedCarrier.gevreyWeightSharp_Q_comparison_transfer`, which takes six parameter
arguments **plus a side condition** discharged by `linarith [P.hb]`. The base's
`CylinderFourier.weightedCoeffSq_mono_weight` needs **only** the pointwise weight bound: no
parameter arguments, no nonnegativity of either weight, no side condition — negative weight values
are clamped by `ENNReal.ofReal`, so monotonicity survives regardless, and the base file documents
its version as "stronger than the source… needs no nonnegativity of the weight at all".

So `P.hb` is **not reproduced** here. It was an artifact of the carrier's formulation, not a
hypothesis of the mathematics. This is the concrete payoff of the Stage-4 finding that
`GevreyWeightedCarrier` is a re-point rather than a port, and the build confirms it rather than
merely permitting it.

## Mathematical role

Supplies the `T = 0` end of the bootstrap. `prop:P01-closure-target`'s abstract closure — already
in `AnalysisBase` as `Continuation.bootstrap_closure` — takes exactly `Rho 0 = 0` and
`Ener 0 ≤ ε₀` as its initial-data hypotheses `hRho0`/`hEner0`. This module is what will discharge
them.

## Downstream users

None yet in this repo. The intended consumer is the instantiation of
`Continuation.bootstrap_closure` at `Rho_ε`/`Ener_ε`, which also needs the continuity and
improvement hypotheses (`H0`, `H2`/`H3`) that no Stage-4 module supplies.

## Compatibility notes

- Imports `LandauDamping.Gevrey.BootstrapQuantities` only, hence transitively the Stage-2 Gevrey
  modules and the base's weight/coefficient-square layers.
- **Same three re-typings as `BootstrapQuantities`**: coefficient fields uncurried over
  `CoeffIndex d d`, carrier weights spelled `sobolevGevreyWeight` with explicit exponents rather
  than the source's `gevreyWeight*` aliases, and `X d` as `EuclideanSpace ℝ (Fin d)`.
- **Two declaration names kept from the source although their referents were not migrated.**
  `gevreyWeightB_zero_le_gevreyWeightSharp` and `gevreyNormB_zero_le_gevreyNormSharp` name the
  carrier aliases `gevreyWeightB`/`gevreyWeightSharp`, which this migration deliberately does not
  declare. The names are retained for traceability to the source and now read as *descriptions of
  the weights* rather than as references to identifiers. Flagged rather than silently renamed,
  since either choice has a cost.
- **`lem:P01-initial` is recorded across three rows** — the bundled conjunction plus its two
  halves, which are separately useful and have materially different hypotheses (the density half
  is unconditional). Same label, different declarations, so duplicate detection keying on
  `(source, label, declaration)` treats them as distinct.
- **`lem:P01-symbol-domination` carries no row here.** It is `Gevrey/Symbols.lean`'s
  `symbolB_zero_le`, consumed by `gevreyWeightB_zero_le_gevreyWeightSharp`; the label belongs on
  that Stage-2 page, which does not currently claim it. See the note on the
  `BootstrapQuantities` page.
- **Verbatim port** of `PDE/Asymptotics/LandauDamping/InitialBounds.lean` at TestProject tag
  `phase4-reference`. All 10 declarations carried over under their own names, in source order;
  statements verbatim modulo the re-typings and the dropped side condition.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **The Option-A `c_mix = 1` identification** underlies the `ass:P01-small` row's `partial`
  status, as on the `BootstrapQuantities` page.
- **`hinit` (`f_ε(0) = f_{ε,in}`) is an added hypothesis** where the paper treats the
  identification as definitional. Discharging it needs the `f_ε` function space that the
  `Q-HUMAN-1` firewall deliberately keeps out of this layer, so it is frontier work, not cleanup.
- **The bootstrap is not yet closed.** `Continuation.bootstrap_closure` also wants continuity of
  both quantities on `[0,∞)` and the improvement step; neither exists for `Ener_ε`/`Rho_ε`. The
  initial data half is what this module delivers.
