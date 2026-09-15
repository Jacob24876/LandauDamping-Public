---
module_path: LandauDamping/Gevrey/Density/Repair.lean
import_path: LandauDamping.Gevrey.Density.Repair
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: partial
source: p11-density-source-easy-terms
alignment:
  - label: def:P10-Kern
    declaration: Kern
    source: p10-density-volterra-reduction
    status: partial
    divergence: the `L^infty` bound on `f0hat` is the hypothesis `hf0 : forall zeta, ||f0hat zeta||
      <= M` rather than derived from `f0 in L^1` and `ass:P00-potential`, which is `not-formalized`
      in this repository. Two strengthenings over the blueprint's signature are recorded on the
      declarations themselves - `norm_Kern_le` drops the unused `hW'` and `hk : k <> 0`, and
      `integrableOn_Kern` adds the measurability hypothesis `hmeas : Measurable f0hat` that the
      blueprint omitted and that `hf0` does not imply.
  - label: eq:P10-Kern-bdd
    declaration: norm_Kern_le
    source: p10-density-volterra-reduction
    status: partial
    divergence: same as `def:P10-Kern` - the pointwise bound `M` on `f0hat` is a hypothesis, not a
      consequence of `ass:P00-potential`. The blueprint's `hW'` and `hk : k <> 0` are absent because
      the stated bound uses neither, a strengthening.
  - label: eq:P11-Kflat
    declaration: Kflat
    status: proved
  - label: prop:P11-volterra-flat
    declaration: volterra_flat
    status: partial
    divergence: `prop:P10-volterra-exact` is not available in Lean -
      `MATH-P10-regprofile` records that `eq:reg-profile` has no concrete Lean realization - so this
      item is stated as an implication from a named hypothesis bundle spelling out `eq:P10-eqn` at
      the trace, not derived from a formalized profile equation.
  - label: eq:P11-D-exact-flat
    declaration: volterra_flat
    status: partial
    divergence: same conditionality as `prop:P11-volterra-flat` - the Volterra identity is derived
      from the named hypothesis `hprofile`, the mild formulation written at the symbol level, rather
      than from a formalized regularized profile equation.
tags:
  - landau-damping
  - p11
  - gevrey
  - density-source
  - volterra
  - measure-theory
---

# `def:P10-Kern`, `eq:P11-Kflat`, `prop:P11-volterra-flat` — the repaired Volterra kernel (P11 items 26a, 26)

## Main definitions
- `Kern` — **`def:P10-Kern`**, the `ε`-independent kernel `K(u,k) = −u|k|²Ŵ(k)f̂⁰(ku)`.
- `Kflat` — **`eq:P11-Kflat`**, the repaired kernel
  `K^♭_ε(u,k) = −Π_ε(k)Ŵ(k)∫Θ_ε(w)(k·(ku−w))f̂⁰(ku−w) dw`.
- `bgTrace` — the trace at `η = kt` of `J^♭_ε` applied to the background-response term, written by
  its symbol; the object `volterra_flat`'s hypothesis names.

## Main theorems
- `real_inner_eq_sum` — `⟪x,y⟫_ℝ = ∑_j x_j y_j` on `EuclideanSpace ℝ (Fin d)`.
- `Kern_def`, `Kflat_def` — the two definitional unfoldings.
- `norm_Kern_le` — **`eq:P10-Kern-bdd`**, `|K(u,k)| ≤ T|k|²|Ŵ(k)|M` on `[0,T]`.
- `measurable_Kern` — the kernel slice is measurable, given `Measurable f0hat`.
- `integrableOn_Kern` — **`K(·,k) ∈ L¹(0,T)`**, the form `Volterra.Resolvent.volterra_solve`
  consumes as its `hK`.
- `Kflat_eq_zero_of_lt` — **`eq:P11-Kflat-diff-vanish`**, `K^♭_ε ≡ 0` above the cutoff.
- `Kflat_depends_only_on_sub` — `K^♭_ε(t−τ,k)` depends on `(t,τ)` only through `t−τ`.
- `cdot_fieldSymbol_smul_I` — **P10 `eq:P10-two-i`**, the two `i`'s cancel and leave the real
  coordinate pairing.
- `bgTrace_eq_neg_Kflat_mul` — **the collapse**, `prop:P11-volterra-flat` Step 3.
- `volterra_flat` — **`prop:P11-volterra-flat` / `eq:P11-D-exact-flat`, the deliverable.**

## Mathematical role
This is the mathematical heart of the repair. `def:P11-Pi` replaces `S_ε` by the `k`-only cutoff
`Π_ε` inside the regularizer that defines the density; the consequence, and the only reason the
repair is worth anything, is that the background-response term collapses to a **convolution** in
`t−τ`. After the substitution `ξ = kt−w` the variable `t` survives nowhere — `Θ_ε(w)` does not see
it and `Π_ε(k)` is a `k`-only factor — which is exactly the step at which the unrepaired
computation fails, its integrand carrying `σ_ε(k,ξ) = σ_ε(k,kt−w)`.

With that, P10's Layers A–C apply **unchanged** at the `ε`-independent kernel `Kern`, which is what
`Gevrey/Density/Assembly.lean` uses.

`def:P10-Kern` is P10's own item 15, which **P10 never landed** — `f0hat` occurs nowhere under
`LandauDamping/Volterra/` — so it is built here, where its first three consumers live.

## Compatibility notes

**The sign is derived, not transcribed.** P10's blueprint math-check re-derived
`K(u,k) = −u|k|²Ŵ(k)f̂⁰(ku)` and the `+` of `ρ̂ = H + K∗ρ̂` independently and found the first-pass
`+` of `eq:P10-volterra-verbatim` **false**. `Kflat`'s and `Kern`'s leading `−` above is that
re-derivation; the `+` in front of the convolution in `eq:P11-D-exact-flat` comes from the Duhamel
minus of `hprofile`, after the two `i`'s of `eq:P10-two-i` have already cancelled.

**`cdot`, not `inner`.** The pairing of the field symbol against `i(ξ−kτ)` is
`Gevrey/Density/Pairing.lean`'s bilinear `cdot`, deliberately not `EuclideanSpace ℂ`'s inner
product, which conjugates its first argument. Writing `inner` there would silently conjugate and
flip a sign — the kind of drift no elaboration check would catch. The *real* pairing of `k` with a
velocity frequency, on the other hand, is `inner ℝ`, and `real_inner_eq_sum` is the one-line bridge
between the two spellings.

**The change of variables costs nothing.** `integral_sub_left_eq_self` is negation-and-translation
invariance of Lebesgue measure, so no integrability hypothesis is needed anywhere in
`bgTrace_eq_neg_Kflat_mul`: on the divergent branch both sides are the junk value `0` together.

**Why this page is `status: partial`.** Two undischarged inputs, both recorded on the `alignment:`
rows. `MATH-P10-regprofile` is open and unowned: nothing in this repository glues
`RegularizedVP.RegularizedOperators` to the concrete `FieldTrace` operators, so `prop:P10-volterra-exact`
cannot be instantiated at `J^♭_ε`, and `volterra_flat` carries the mild formulation as the named
hypothesis `hprofile` instead. `ass:P00-potential` is `not-formalized`, so `f̂⁰`'s boundedness is
the hypothesis `hf0`. **`volterra_flat` is the first consumer whose statement would become
unconditional if `MATH-P10-regprofile` closed.**

## Downstream users
`lem:P11-Kflat-diff` (item 27, `Gevrey/Density/RepairKernel.lean`),
`thm:P11-defect-repaired` (item 28, `Gevrey/Density/RepairDefect.lean`),
`thm:P11-assembly-flat` (item 30, `Gevrey/Density/Assembly.lean`), which also uses
`integrableOn_Kern` to discharge `volterra_solve`'s `hK`.

## Deferred tasks
`MATH-P10-regprofile` — not P11's to close; `volterra_flat` is the bridge that keeps the packet
moving without it, and the register entry records that this is its first unconditional-if-closed
consumer.
