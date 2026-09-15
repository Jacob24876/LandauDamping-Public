---
module_path: LandauDamping/Limit/GlobalData/PtwiseDefect.lean
import_path: LandauDamping.Limit.GlobalData.PtwiseDefect
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: production
tags:
  - density
  - pointwise-estimate
  - regularization
  - landau-damping
  - r6r7
---

# The regularization-defect term, pointwise in time

## Main definitions

The first three names below are declared in the `LandauDamping.Density` namespace, the rest in
`LandauDamping.Limit`.

- `KdefPt` — `Lam0 * CdefFlat`, the constant of the defect kernel's `L^2(0,infinity)`
  mass, the pointwise counterpart of `CdefFlat`, which is its `L^1` mass.

## Main theorems

- `defAmp_le_eps_mul_Lam0` — the defect kernel's sup is at most `eps * Lam0`, in both
  branches of the `|k| <= 1/eps` cutoff.
- `integrableOn_defKernelMaj_sq`, `integral_defKernelMaj_sq_le` — the kernel's
  `L^2(0,infinity)` mass, bounded by `eps^2 * KdefPt`.
- `lintegral_ofReal_defKernelMaj_sq_le` — the same mass on the causal window `(0,t]`, in the
  `ENNReal` shape `Limit.ofReal_wAbs_sq_le_of_causal_major` consumes.
- `rhoPtSq_Hdef_le` — `thm:P11-defect-repaired` at a fixed time.
- `hdef_of_bounds` — its conclusion in `Limit.ptwise_density_bound`'s own `hdef` shape.

## Mathematical role

`Density.Nb_defect_le` (`thm:P11-defect-repaired`) is the `L^2`-in-time defect estimate
`N_b[H^def](T) <= CdefFlat * eps * N_b[rho](T)`. `Limit.ptwise_density_bound`'s `hdef` needs the
same term at one fixed time, and this module proves it:
`norm(A H^def(t))^2 <= eps^2 * KdefPt * N_b[rho](T)^2` for `t in (0,T]`.

**No `<t>` loss at all.** The defect kernel is a genuine causal convolution against a function of
the time separation alone, so the fixed-time estimate is a plain Cauchy-Schwarz in `tau`, exactly
as for the linear/background term `Limit.rhoPtSq_resConv_le`. The polynomial factor that costs the
reaction term a `<t>` (BMM `lem:ptwiseTimeResponse`) has no counterpart here.

**The one new quantity.** The `L^2`-in-time proof runs the causal domination into
`Volterra.volterra_absorption_Lp` at `p = 2`, which consumes the kernel's `L^1` mass. The
fixed-time proof runs the SAME domination into `Limit.ofReal_wAbs_sq_le_of_causal_major`, which
consumes its `L^2` mass instead. That mass is bounded without a new computation, by interpolating
against the landed `L^1` one:

    int_0^infinity m_k(u)^2 du <= (sup_u m_k(u)) * int_0^infinity m_k(u) du <= (eps Lam0)(eps CdefFlat) ,

the first factor being `Density.defKernelMaj_le_defAmp` sharpened to `defAmp <= eps * Lam0`. That
sharpening is `rem:P11-two-branches` once more: below the cutoff the branch factor IS `eps` and
`|k|^{-1} <= 1`; above it the branch factor is `1` but the cutoff itself gives `|k|^{-1} < eps`.

## Source correspondence (prose, not an `alignment:` block)

The defect term is this repository's own fifth slot in the density decomposition and has no BMM
counterpart — BMM regularizes differently and `lem:Ptwise` has four terms plus the initial datum.
Its `L^2`-in-time original, `thm:P11-defect-repaired`, is recorded on
`Docs/formalization_map/modules/landaudamping_gevrey_density_repairdefect.md`; this module states
the same theorem at a fixed time, squared, with the same `eps^2` gain and the same constants.

## Downstream users

`Limit.ptwise_density_bound`'s `hdef` hypothesis, which `Limit.hdef_of_bounds` now discharges from
landed material.

## Compatibility notes

`Density.Nb_defect_le` is unchanged in statement and in every proof step. Its local `hdom` was
**extracted** into the standalone `Density.wAbsTrunc_Hdef_le` in
`LandauDamping/Gevrey/Density/RepairDefect.lean`, so that the fixed-time consumer can have the
same causal domination; `Nb_defect_le` now calls that lemma instead of inlining it. That is the
only edit to a landed file in this packet.

`Density.KdefPt` sits in the `Density` namespace beside `CdefFlat`, which it is the `L^2`
counterpart of, rather than in `Limit` with its consumer.

## Deferred tasks

None for this term. The transport/remainder term `htr` of `Limit.ptwise_density_bound` is still a
hypothesis; see `_formalization/deferrals.yaml#MATH-R6R7-ptwise-column`.
