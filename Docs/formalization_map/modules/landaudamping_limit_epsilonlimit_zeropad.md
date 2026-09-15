---
module_path: LandauDamping/Limit/EpsilonLimit/ZeroPad.lean
import_path: LandauDamping.Limit.EpsilonLimit.ZeroPad
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - inhabitation
  - r10
  - reg-class
---

# `LandauDamping/Limit/EpsilonLimit/ZeroPad.lean`

## Main theorems

- `gevWindow_zero` -- the horizon-uniform Gevrey envelope of `eq:reg-profile` and of its right-hand side is trivial at a vanishing solution, at radius `lam P 0 + 1` and constant `0`.
- `regClass_zeroProfile` -- `Limit.RegClass` holds at the vanishing profile with a prescribed equilibrium, at the *same* constant `M` as a template class carrying that equilibrium.
- `intervalIntegrable_regProfileRhs_zero` -- the regularized right-hand side is interval-integrable along a vanishing solution, being the zero function on the forward half-line.
- `tendsto_xlowNorm_initial_diff_of_common_datum_on` -- `Limit.EpsilonLimitSetup.hdata` from a datum pinned on a punctured scale window only.

## Mathematical role

`Limit.EpsilonLimitSetup` demands the analytic licences at *every* positive regularization
scale; the construction supplies them only on the window `(0, epsMax]`, because the
epsilon-uniform constant is bought against the smallness threshold `eq:P13-eps0`. This module
fills the unused slots with the vanishing profile at the family's own equilibrium, which carries
every field of the class at the same constant and has a trivial Gevrey window -- so the pair
licences of `Limit.regDiffLicense_of_class` and `Limit.regEnergyInput_of_gevWindowRhs` remain
available at **mixed** pairs, one in-window member and one padded one.

Nothing analytic is proved here. The only thing padding does not preserve is the initial datum,
which is why the windowed `hdata` lemma exists and why the consumers of the initial pinning are
stated on a window.

## Downstream users

`Limit/EpsilonLimit/LocalScaleSetup.lean` (the interface correction), hence the whole R10 global
assembly.

## Compatibility notes

The padded family agrees with the given one on `(0, epsMax]`, and every consumer of
`EpsilonLimitSetup` is a statement on the filter `nhdsWithin 0 (Ioi 0)`, so no conclusion and no
representative of the landed bundle changes. In particular the sites that read the class at a
fixed scale for its scale-free scalar fields keep working.

## Deferred tasks

None. The padding is a formal device; the analytic content stays on the window.
