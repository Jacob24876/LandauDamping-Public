---
module_path: LandauDamping/Limit/EpsilonLimit/PhysicalPDE/Equation.lean
import_path: LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Equation
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - epsilon-limit
  - vlasov-equation
  - main-result
---

# The everywhere physical Vlasov equation

## Main definitions

- `euclideanToXL`, `posProj` — the renorming chart `ℝ^d → 𝕋^d` and the position projection, as continuous linear maps.
- `freeTransportMap`, `freeTransportFDeriv` — the change of variables `(t,x,v) ↦ (t, x − t·v, v)` and its derivative `(τ,w,u) ↦ (τ, w − τ·v − t·u, u)`.
- `EpsilonLimitEquationSetup.classicalSolution` — **`F(t,x,v) = (2π)^{d/2}·( f⁰(v) + g(t, x − t·v, v) )`**, `cleanLD.tex`'s `F`. The rescaling is forced: the Vlasov equation is *not* invariant under `f ↦ λf` (the field is linear in `f`, the nonlinear term quadratic), and `(2π)^{d/2}` is the unique scaling at which `Limit.physicalField` — the field the equation is proved with — is the solution's **own** field, i.e. at which `∫F dv = physicalDensity` (`Density.integral_normalized_pullbackReconstruction`). The *equation* is unconditional; that reading of the field is conditional on `MATH-R8-velocity-integrability`.
- `EpsilonLimitEquationSetup.classicalSolutionFDeriv` — its joint `(t,x,v)`-derivative.

## Main theorems

- `profileReconstruction_neg`, `profileReconstruction_add` — linearity of the inversion, in the two forms the equation needs.
- `fourierMode_zero`, `latticeProfile_homogeneous`, `profileReconstruction_homogeneous` — **a spatially homogeneous coefficient field inverts to a function of the velocity alone**, which is what makes the equilibrium's contribution independent of `x`.
- `euclideanToXL_apply`, `posProj_apply`, `hasFDerivAt_freeTransportMap` — the chain rule for the free-transport change of variables.
- `freeTransportFDeriv_apply_transport` — **the transport direction `(1, v, 0)` pulls back to `(1, 0, 0)`**: the transport terms cancel exactly, which is the whole point of profile variables.
- `freeTransportFDeriv_apply_velocity` — the physical velocity direction `(0,0,e_j)` pulls back to `(0, −t·e_j, e_j)`, whose symbol is `i(η − tk)_j`.
- `EpsilonLimitEquationSetup.C_f0_nonneg`, `EpsilonLimitEquationSetup.jointConst_nonneg`, `bgGevreyRate_pos` — positivity bookkeeping.
- `EpsilonLimitEquationSetup.hasMixedGevreyDecay_shearGradV`, `EpsilonLimitEquationSetup.hasMixedGevreyDecay_shearDtMul`, `EpsilonLimitEquationSetup.hasMixedGevreyDecay_f0` — the three Gevrey memberships the assembly consumes, all discharged from the setup's own fields.
- `EpsilonLimitEquationSetup.profileReconstruction_rhsFamily` — **the profile equation's right-hand side, in physical space**: the sheared convolution becomes a pointwise product with the field's free-transport pullback.
- `EpsilonLimitEquationSetup.hasFDerivAt_classicalSolution` — `F` is Fréchet differentiable in `(t,x,v)` jointly at every interior horizon point.
- `EpsilonLimitEquationSetup.vlasov_everywhere` — **the capstone**: `∂_t F + v·∇_x F + E·∇_v F = 0` at every point of `(0,T) × 𝕋^d × ℝ^d`, with no hypothesis beyond `EpsilonLimitEquationSetup`.

## Mathematical role

Blueprint item 10 of `_formalization/r8_classical_reconstruction.blueprint.md`, and the packet's
capstone. Four ingredients meet: the coefficient equation transported through the double inversion
(`Directional.reconstructionProdFDeriv_apply_time`); the free-transport chain rule, under which the
physical transport direction pulls back to the pure time direction and the physical velocity
direction pulls back to `𝒟_t`; the shear inversion, which turns the nonlinearity into a pointwise
product whose bracket is exactly `E(t,x)` at `z = x − t·v`; and the equilibrium's velocity
gradient, which is the `w = 0` case of the same directional symbol. Everything then cancels
termwise.

`vlasov_everywhere` is stated for an arbitrary `L` with `HasFDerivAt`, so it does not depend on how
the derivative is spelled; existence is `hasFDerivAt_classicalSolution`, and the derivative is
unique. `L(1, v, 0)` **is** `∂_t F + v·∇_x F` by linearity of the derivative, and
`L(0,0,e_j)` is `∂_{v_j}F`.

## Downstream users

None yet; this is the head of the R8 packet.

## Compatibility notes

**Two conventions and one divergence, all recorded.**

- *`2π`*: the field in the statement is `Limit.physicalField`, the unnormalized series
  `∑_k Ê(t,k)_j e^{ik·x}`, which is `(2π)^{d/2}·Limit.bareField` (`Density.physicalField_eq`).
  That is forced by the shear inversion, which diagonalizes a plain lattice convolution and
  therefore produces the multiplicative character. The **same** factor sits on
  `classicalSolution`, and there it is not bookkeeping but the unique scaling at which the field
  in the equation is the solution's own field — see that definition's bullet.
- *Sign*: `Ê = −i k Ŵ ρ̂` is P00's `eq:P00-field-fourier` and this repository's convention, i.e.
  `E = −∇(W ∗ ρ)`. `cleanLD.tex` writes `E_f = ∇W ∗ (ρ − n₀)`, which is the same object at the
  kernel `−W` (`Density.texFieldCoeff_neg`); the admissible class `‖Ŵ(k)‖ ≤ C_W|k|^{-(1+γ)}` is
  invariant under `W ↦ −W`, so the two readings of `thm:MV` are equivalent.
- *Codomain*: `MixedCoeffField` is `ℂ`-valued and no Hermitian symmetry is landed for
  `limitCoeffRep`, so `F` is complex-valued and the equation proved is the complex one, whereas
  `cleanLD.tex`'s definition is about a real `f`. Recorded as
  `MATH-R8-reconstruction-real-valued`, whose trigger this module fires.

**Vacuity, and where it stands (updated 2026-09-05).** Every statement here is a theorem *about* a
term of `Limit.EpsilonLimitEquationSetup P`. `#print axioms` cannot see whether that type has
inhabitants, exactly as it could not see the P23 audit's A1/A2. Two things are now known and they
must not be conflated:

- **The type is not empty.** `Limit.nonempty_epsilonLimitEquationSetup`
  (`Limit/EpsilonLimit/Nonvacuous.lean`) exhibits a term at every parameter set with `d < 2⌊m⌋`.
  So nothing here is vacuous in the logical sense. That witness is the *vanishing* profile at the
  vanishing potential — degenerate by design, `Limit.scatteringData_zero`'s role — and it is not
  evidence about damping.
- **The bundle at a constructed solution is still conditional.**
  `Limit.exists_epsilonLimitEquationSetup_of_classes` (`Limit/EpsilonLimit/Instance.lean`) builds
  it from the admissible classes at the family `eq:reg-profile` is actually solved on, discharging
  six of the ten fields including `hdata`, but its `RegClass` field travels in as the
  epsilon-uniform hypothesis `hres`. That residual is
  `MATH-R8-epsilonlimitsetup-uniform-regclass`, and **until it is discharged no headline may report
  the results of this layer as unconditional.**

`MATH-R8-epsilonlimitsetup-inhabitation` is closed on its own terms; the live entry is the
successor. Both are properties of the layer, not of this module.

**Interval**: the *open* horizon `(0,T)`, inherited from
`EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep` — `limitCoeffRep` is totalized by zero off
`[0,T]`, so a two-sided time derivative at the endpoints is not a statement about the limit.
`EpsilonLimitSetup` carries only `hT0 : 0 ≤ T`, so a setup with `T = 0` makes `Set.Ioo 0 T` empty
and every statement here vacuous for that setup; the horizon is positive at the intended
instantiation, but nothing in this module requires it.

## Deferred tasks

- `MATH-R8-reconstruction-real-valued` — the codomain divergence above; restated, not discharged.
- `MATH-R8-velocity-integrability` — `ρ = ∫F dv` needs velocity integrability that the `α = 0`
  scope of the `ε`-limit does not supply; see `PhysicalPDE/Inversion.lean`.
- The initial trace `F(0,x,v) = f⁰(v) + h_in(x,v)` (blueprint item 9) is **not** here: the
  `ε`-regularized family's `t = 0` datum is not pinned to any admissible initial-data class, which
  is `MATH-R5-regularized-initial-datum`. Nothing in this module weakens or works around that.
- `MATH-R8-epsilonlimitsetup-uniform-regclass` — the layer's hypothesis bundle is now constructed
  from the admissible classes (`Limit.exists_epsilonLimitEquationSetup_of_classes`) and is known to
  be inhabited (`Limit.nonempty_epsilonLimitEquationSetup`), but its `RegClass` field is still an
  epsilon-uniform assumption. The predecessor `MATH-R8-epsilonlimitsetup-inhabitation` is closed.
- The blueprint expected item 10 to close R4's `α ≠ 0` residue
  (`MATH-P15E-nonlinear-graph-identification`) as a byproduct. It does not; the reason is recorded
  in that entry.
