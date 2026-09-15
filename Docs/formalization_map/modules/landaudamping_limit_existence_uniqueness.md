---
module_path: LandauDamping/Limit/Existence/Uniqueness.lean
import_path: LandauDamping.Limit.Existence.Uniqueness
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-local
    declaration: duhamel_unique
    status: partial
    divergence: "The uniqueness half of the label only (existence is
      `Limit.exists_regProfileRhsZeroSolution`), at the single moment index `α = 0`, and in the
      pointwise envelope on the coefficient carrier rather than in `X_*`. Both solutions are
      required to satisfy the Duhamel form from `t0` on the bounded two-sided window of a
      `Limit.PicardSetup`, so this is uniqueness on ONE contraction window rather than the label's
      uniqueness up to the maximal time; `Limit.duhamel_unique_long` removes that restriction."
  - label: prop:P00-local
    declaration: duhamel_unique_window_of_base
    status: partial
    divergence: "One propagation step of the label's uniqueness, at `α = 0` and in the envelope:
      agreement at a base point of `[-ρ, ρ]` spreads to the whole window about it. Not a
      uniqueness statement on its own — the label's uniqueness up to the maximal time is not
      claimed."
  - label: prop:P00-local
    declaration: duhamel_unique_long
    status: partial
    divergence: "The uniqueness half of the label at `α = 0` in the envelope, on `[-ρ, ρ]` with
      `ρ` UNRESTRICTED (this is what removes the `theta = L(T).ρ <= 1/2` restriction that made the
      landed long-horizon uniqueness vacuous). Still on a bounded interval rather than up to a
      maximal time, still at one moment index, and still in the envelope rather than in `X_*`; and
      it consumes a base-point-uniform step family as a hypothesis rather than re-deriving it."
tags:
  - landau-damping
  - p20
  - reg-profile
  - existence-theory
  - uniqueness
---

# `LandauDamping/Limit/Existence/Uniqueness.lean`

Blueprint item 38, plus P20a Part B's chained form. Two fields satisfying the same Duhamel equation
from a base time `t0` on the window `[t0 − r, t0 + r]`, with a common envelope bound and measurable
velocity fibres, are **equal** — and, restarting the comparison at a moving base point, the same
holds on `[−ρ, ρ]` for **arbitrary** `ρ`.

## Why there is no Grönwall here

The blueprint's sketch for item 38 was "Grönwall off item 18". That route is unavailable, for a
reason that is structural rather than incidental:

* `Limit.sqXlow_le_gronwallBound`, the landed Grönwall harness, is stated in `Limit.xlowNorm`, and
  the constructed solution is not controlled in `xlowNorm` — that is
  `MATH-P20-envelope-not-xlow`, this packet's central divergence.
* `Limit.EnvBound` is a **`Prop`**, not a norm. There is no "envelope distance" function to run a
  differential inequality on, and manufacturing one with `⨆` would take Mathlib's junk value on any
  family that happens to be unbounded — precisely the case the hypothesis is supposed to exclude.

**The contraction is used directly instead, and it is strictly cleaner.** If the difference of the
two solutions admits *any* envelope bound `D`, then the Duhamel identity plus the landed Lipschitz
estimate improves that bound to `θ·D`, where `θ = L(T)·r` is the setup's own contraction ratio.
Iterating, the difference is bounded by `θⁿ·D` for **every** `n`; since `PicardSetup.hcontr` gives
`θ ≤ 1/2`, the difference is zero. No supremum is ever formed and every step is finite.

The starting bound `D` is not an extra hypothesis: `Limit.EnvBound.sub` supplies `D = S + S` from
the two solutions' own envelopes.

## Main theorems

- `envBound_diff_step` — one turn of the crank: an envelope bound `D` on the difference, holding on
  the whole interval, is improved to `θ·D`. The interval-wide quantification is what makes it
  iterable, since the improved bound is needed under the time integral at the next step.
- `duhamel_unique` — **the item**: the two solutions agree pointwise in `(k, η)` at every `t` in
  the window.
- `duhamel_unique_window_of_base` — **one window of the chain**: two Duhamel-from-`0` solutions on
  `[−ρ, ρ]` that agree at a base point `t0` of that interval agree on the whole window about `t0`,
  provided the window still fits inside `[−ρ, ρ]`. Two things happen that the base-`0` theory
  cannot do — the Duhamel identity is **re-based** (`∫_0^t = ∫_0^{t0} + ∫_{t0}^t`, so a solution
  from `0` is a solution from `t0` with datum `c(t0)`), and the setup is **re-centred** (a
  `Limit.PicardSetup` at `t0` with that datum, shrunk by `Limit.PicardSetup.mono_radius`).
- `duhamel_unique_long` — **chained uniqueness with `ρ` unrestricted.** `[−ρ, ρ]` is covered by
  `⌈ρ/r⌉₊` windows of the fixed step length `r` supplied by `Limit.exists_picardSetup` at a single
  absolute horizon, and agreement is propagated outward alternately to the right of `+j·r` and the
  left of `−j·r`. This is what makes `Limit.glue_coherent_of_unique` non-vacuous: the one-window
  form alone would restrict the comparison to `θ = L(T)·ρ <= 1/2`, which no `ρ` satisfies at large
  horizons.

## Mathematical role

This is what makes gluing well-defined, and hence what `Limit/Existence/Glue.lean` (Layer H)
consumes: `Limit.glue_coherent_of_unique` derives the coherence of an exhausting family of local
solutions from `duhamel_unique_long`, so the global assembly needs no coherence hypothesis of its
own. The **long** form is the load-bearing one: with only the one-window `duhamel_unique`, the
coherence derivation would inherit `θ <= 1/2` at every horizon, which is exactly the vacuity that
`Limit.picardSetup_all_horizons_degenerate` exhibits.

## Compatibility notes

- **Deviation from the blueprint's name.** Item 38 was scoped as
  `Limit.regProfileSolutionOn_unique`. The landed name is `Limit.duhamel_unique`, because what is
  actually proved is uniqueness for the `α = 0` **Duhamel** equation, not uniqueness of a
  `Limit.RegProfileSolutionOn` — the latter would need `heqn` on the full truncated `α`-range,
  which `DEC-P20-moment-construction` records as not delivered. The name states its true scope.
- The hypotheses are stated as `∀ t ∈ Set.Icc (t0 - r) (t0 + r)` rather than on `Set.Ioo`, matching
  the two-sided horizon convention the rest of the packet uses so that the base time is an interior
  point.
- **P20a Part A base-time generalization, disclosed** (GATE P20a-B branch (B-i)). Both landed
  declarations moved from base time `0` on `[-T, T]` to an arbitrary base time on
  `[t0 - r, t0 + r]`, with the Duhamel integral taken from `t0`; landed statements are recovered at
  `(t0, r, T) := (0, T, T)`. The bound variable `r` of `duhamel_unique`'s internal induction was
  renamed `u` so that the new parameter is not captured.

## Downstream users

`LandauDamping/Limit/Existence/Glue.lean`.

## Deferred tasks

`MATH-P20-envelope-not-xlow` (the envelope↔`xlowNorm` bridge, which would also give the label's
`X_*` uniqueness), `DEC-P20-moment-construction` (uniqueness at `α ≠ 0`).
