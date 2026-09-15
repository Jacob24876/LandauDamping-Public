---
module_path: LandauDamping/RegularizedVP/Concrete/ContinuityQuadratic.lean
import_path: LandauDamping.RegularizedVP.Concrete.ContinuityQuadratic
namespace: RegularizedVP
dependency_layer: Kinetic
status: production
source: p00b-xast-continuation
alignment:
  - label: prop:P00B-local-lipschitz
    declaration: continuous_prodLowConcrete_FepsTotal_varying
    status: partial
    divergence: >
      The proposition's "Moreover `(t,f) ↦ NL_ε(t,f)` is continuous from `[0,T] × X_*`
      to `X_*`" clause, for the tame product with **both** slots moving — which is what
      the quadratic term `L₂ = −S_ε(𝓕_ε·𝒟ₜ S_ε f)` needs and what
      `Concrete/Continuity.lean`'s fixed-slot version does not cover. Still only the
      product factor and not `NL_ε` itself: the outer `S_ε` and the sum with `L₁` are
      composed where the bundle is built. The second slot is an arbitrary jointly
      continuous family rather than `𝒟ₜ S_ε` specifically, so the statement is more
      general than the source's in that respect and says nothing about `𝒟ₜ`. Like the
      fixed-slot version it is about the repaired regularizer
      `J^flat_ε = Π_ε ∘ M_θ` of `MATH-P11-repair-intake` rather than P00's `J_ε`, and
      it is stated on all of `ℝ × X_*` rather than `[0,T] × X_*`, which is *stronger*.
tags:
  - regularized-vp
  - joint-continuity
  - tame-product
  - bilinear
  - quadratic-term
  - landau-damping
---

# Joint continuity when both slots of the tame product move

`Concrete/Continuity.lean` proves `B3′` for the shape the **linearized** instance needs:
`(t,x) ↦ 𝓕_ε[x](t)·g` with a fixed second slot, which for `L₁` is the equilibrium datum `∇_v f⁰`.
The **quadratic** instance needs the same statement for `L₂`, where the second slot is
`𝒟ₜ S_ε x = ∇_v S_ε x − t ∇_z S_ε x` and moves with both variables. This module is that one step.

## Main theorems

- `norm_prodLowConcrete_sub_right_le` — `A4` applied to a displacement in the second slot:
  `‖𝓕·b − 𝓕·b₀‖ ≤ d·‖𝓕‖·‖b − b₀‖`. A named step because `prodLowConcrete` is a `Finset.sum` of
  `Lp` classes and the subtraction has to be pushed through it once, via the bilinear
  `prodLowConcreteL`.
- `continuous_prodLowConcrete_of_estimates_varying` — the abstract statement: given the fixed-slot
  hypotheses of `continuous_prodLowConcrete_of_estimates` (`A1`, `A2`, pointwise `t`-continuity of
  the field along the section), plus `0 ≤ C₁`, plus joint continuity of the second slot `G`, the
  map `(t,x) ↦ 𝓕(x,t)·G(t,x)` is jointly continuous.
- `continuous_prodLowConcrete_FepsTotal_varying` — the same at the concrete field functional, with
  the three hypotheses discharged by the landed `FepsTotal_norm_le`, `FepsTotal_diff_norm_le` and
  `continuous_fieldAlongSection_FepsTotal`.

## Mathematical role: what is added, and what is not

The asymmetry recorded on the `Concrete/Continuity` page is the whole mathematics of the fixed-`g`
case — in `x`, `A2` gives a Lipschitz bound **uniform in `t`**; in `t`, there is no bound uniform
in `x`, so one runs dominated convergence in `L²` at a *fixed* datum. **None of that changes
here.** What is added is bilinear bookkeeping only, bought with the operator bound `A4`:

    𝓕(x,t)·G(t,x) − 𝓕(x₀,t₀)·G(t₀,x₀)
      = 𝓕(x,t)·(G(t,x) − G(t₀,x₀))  +  (𝓕(x,t)·G(t₀,x₀) − 𝓕(x₀,t₀)·G(t₀,x₀)).

The second bracket **is** the fixed-`g` statement at `g := G(t₀,x₀)`. The first is dominated by
`d·C₁·‖L‖·‖x‖·‖G(t,x) − G(t₀,x₀)‖`, which tends to `0` at `(t₀,x₀)` because `‖x‖` is continuous
(hence locally bounded) and `G` is continuous. So `A1` is used only through a bound uniform in `t`
at a *bounded* datum — never through a bound uniform in `x`, which does not exist.

`0 ≤ C₁` has to be hypothesized here where the fixed-slot version could leave it free: that
version consumes `A1` only at the single point `x₀`, whereas the displacement bound multiplies by
it. Both concrete suppliers produce `∃ C ≥ 0`, so nothing is lost.

## What is deliberately not assumed about the second slot

`G` is an arbitrary jointly continuous family, **not** assumed affine in `t`, even though the only
intended instance `G t x = ∇_v S_ε x − t ∇_z S_ε x` is. The affineness is what makes that instance
continuous, and it is discharged where the instance is built (`Dt_Seps_affine` on the bundle side)
rather than carried here. That keeps this lemma reusable for any later `𝒟ₜ`-like second slot, and
it keeps the one genuinely `S_ε`-specific fact out of a module that has no `S_ε` in it.

## Downstream users

The quadratic instantiation's `NL_jointContinuous` field.

## Compatibility notes

- Imports only `Concrete/Continuity`, and reuses `continuous_prodLowConcrete_of_estimates`
  verbatim rather than re-deriving it — the fixed-slot theorem is a *hypothesis* of the varying
  one, not a special case of it.
- Split out of `Concrete/Continuity.lean` rather than appended: that file is already 527 lines and
  the seam ("the second slot moves") is a clean one.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The statement is about the product factor, not about `NL_ε`. Composing it with the outer `S_ε`
  and with `L₁` is the bundle's job, and the bundle is where the `𝒟ₜ S_ε` instance of `G` is
  supplied.
