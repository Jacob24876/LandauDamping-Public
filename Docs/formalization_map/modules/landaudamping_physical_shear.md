---
module_path: LandauDamping/Physical/Shear.lean
import_path: LandauDamping.Physical.Shear
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - function-spaces
  - free-transport
  - physical-side
  - uniqueness
  - velocity-moments
---

# The free-transport shear preserves the physical moment-Sobolev class

## Main definitions

- `physShear` — the shear `(z, v) ↦ (z + t·v, v)` of `Q_d × ℝ^d`, as a **continuous linear map**.
  Building it as a CLM rather than as a bare function is what turns the whole derivative estimate
  into one application of `ContinuousLinearMap.iteratedFDeriv_comp_right`, with no induction on
  the order.

## Main theorems

- `physShear_apply`, `norm_euclideanToX_le`, `norm_physShear_le` — the defining identity, the fact
  that the re-norming chart `ℝ^d → X d` is norm-nonincreasing (a sup norm is at most an `ℓ²`
  norm), and the operator-norm bound `‖physShear t‖ ≤ 1 + |t|` that produces all the `(1+|t|)^j`
  growth.
- `periodicX2pi_physMoment` — a velocity moment of a position-periodic profile is
  position-periodic (`v^α` does not involve the position variable).
- `periodicX2pi_iteratedFDeriv` — **every iterated derivative of a position-periodic function is
  position-periodic.** A `2π` lattice shift is a translation of the product, and
  `iteratedFDeriv_comp_add_right` says the iterated derivative commutes with a translation.
- `physMoment_comp_physShear` — the shear fixes `v`, so it commutes with taking a velocity moment.
- `lintegral_boxMeasure_ofReal_add_shift`, `lintegral_ofReal_comp_physShear` — translation
  invariance of the box integral for a continuous nonnegative periodic integrand, in `ℝ≥0∞` form,
  and its product-measure consequence.
- `eLpNorm_comp_physShear`, `memLp_comp_physShear` — the `L²` norm on `Q_d × ℝ^d` is **exactly**
  shear-invariant on position-periodic integrands, and `L²` membership transports across the shear.
- `norm_iteratedFDeriv_comp_physShear_le` — the derivative estimate, in one step and with no
  induction.
- `eLpNorm_iteratedFDeriv_physMoment_shear_le` — the single-summand form of item 19.16.
- `memPhysHkEll_shear`, `physHkEllNorm_shear_le` — **blueprint item 19.16**, split as `AGENTS.md`
  requires: membership and the constant bound are separate statements.
- `exists_physHkEllNorm_shear_bound` — the horizon-uniform form, with the constant `C = (1 + T)^K`
  bound **before** the profile and before `t`.

## Mathematical role

R10's competitor is handed to the coefficient machinery through its free-transport profile
`g'(t, z, v) = F'(t, z + t·v, v) − f⁰(v)`, so every class field downstream of Layer C is proved for
the *sheared* function. This module is the single place where that shear is analysed, and it
factors the analysis into exactly two facts: the box integral is translation invariant on periodic
functions (so the `L²` norm is shear-**invariant**), and `‖physShear t‖ ≤ 1 + |t|` (so the
derivatives grow by `(1+|t|)^j` and no worse).

## The periodicity hypothesis is an addition to blueprint item 19.16, and it is necessary

Item 19.16's sketch calls the shear "a measure-preserving linear automorphism of `X d × E`". That
is true for Lebesgue measure on the **cover**, but the class's reference measure is
`physProdMeasure d = boxMeasure d ⊗ volume`, whose first factor is Lebesgue measure *restricted to*
the box `Q_d = (0, 2π]^d`. The shear does not preserve `Q_d` as a set — it carries it onto a
sheared region — so it does not preserve `physProdMeasure d` either. What it does preserve is the
box *integral* of a `2π`-periodic function, and only that.

Every statement whose proof touches the measure therefore carries
`hper : ∀ v, PeriodicX2pi (fun z : X d => u z v)`, the repo's standing periodicity notion, and the
invariance is spent through `Limit.setIntegral_sourceBox_sub_shift_eq_of_periodic`
(`LandauDamping/Physical/Field.lean`), which wraps `AnalysisBase`'s `PeriodicBoxIntegral`
translation lemmas. **The hypothesis is free at the call site**: the competitor is a function on
the torus, so its lift to the cover is periodic by construction
(`Limit.PhysicalCompetitor.hper`).

## Interval and regime

Every dimension `d`, every pair of orders `K, L : ℕ`, every shear time `t : ℝ`; the horizon-uniform
statement is on `Set.Icc 0 T` for `0 ≤ T`. The domain is the box `Q_d = (0, 2π]^d` times the full
velocity space `ℝ^d`. No admissibility floor is imposed here, and nothing in this module mentions
the Vlasov equation, a field, or Landau damping.

## Downstream users

The competitor-class layer of `_formalization/r10_physical_uniqueness.blueprint.md` (items
19.16-19.23): every class field of `Limit.UnregClassOn` is proved for the profile `g'(t)`, whose
membership and norm bound come from `memPhysHkEll_shear` and `exists_physHkEllNorm_shear_bound`.

## Compatibility notes

- **Two `set_option maxHeartbeats` bumps, with a measured cause.** Extracting a scalar from an
  `eLpNorm` or a `MemLp` whose target type is `ContinuousMultilinearMap ℝ (fun _ : Fin j => X d × ℝ^d) ℂ`
  — the codomain of `iteratedFDeriv` — is pathologically expensive: a single
  `eLpNorm_const_smul_le` at that type exhausted **four million** heartbeats. The fix used here is
  to route the bound through a **real-valued** dominating function (`eLpNorm_mono_ae_real`, then
  extract the scalar over `ℝ`, then `eLpNorm_norm`), after which the estimate is instant; the two
  surviving bumps cover the remaining instance traffic. Anyone extending this file should look for
  an instance search at a large target type before raising the budget further.
- The `maxHeartbeats` style linter still warns on both bumps despite the explanatory comments; that
  is accepted house state, matching `LandauDamping/Limit/RegularizerError/HeatDiff.lean`.
- `eLpNorm_comp_physShear` takes **continuity** rather than measurability, because the fibrewise box
  integral is moved by a *Bochner* translation lemma, which needs the integrand bounded on the box;
  continuity plus periodicity is what supplies that. Every consumer applies it to an iterated
  derivative of a `C^K` function, so it costs nothing.
- `lintegral_boxMeasure_ofReal_add_shift` reaches the real-valued case through the landed
  `ℂ`-valued translation lemma via `Complex.ofRealCLM.integral_comp_comm`; there is no second
  translation argument in the repo.

## Deferred tasks

- `HYG-R10-physical-consolidation` — the `Physical/` layer's known duplications and its one
  oversized file. This module is not itself implicated, but it depends on `Physical/Field.lean`,
  which is.
- `PROM-R10-phys-hkell` — this module is Landau-damping-free and travels with the physical-class
  promotion batch; it is deliberately not promoted in this packet, for the reason that entry
  records.
