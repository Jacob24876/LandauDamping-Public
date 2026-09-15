---
module_path: LandauDamping/Limit/GlobalData/Vsum.lean
import_path: LandauDamping.Limit.GlobalData.Vsum
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p13-density-bootstrap-improvement
tags:
  - landau-damping
  - p23
  - global-data
  - density
  - measurability
---

# `LandauDamping/Limit/GlobalData/Vsum.lean`

P23 **Layer I**, item I7: the `R>=0-infinity`-valued lattice sum `Density.Vsum` of `lem:P11-lsum`
is measurable in time — `GlobalData13.hV` (P13 H38).

## Main theorems

- `measurable_Phisharp_of_cont` — the **uncountable** fibre supremum `Density.Phisharp` is
  measurable in time, at every mode, as soon as the fibre is jointly continuous in `(tau, eta)`.
- `measurable_varrho_of_solution` — the weighted density coefficient `Density.varrho` is continuous
  in time at the regularized density, hence measurable.
- `measurable_Vsum_of_solution` — **item I7**, `GlobalData13.hV`.

## Mathematical role

**`Density.Phisharp` is a supremum over a continuum.**
`Phi^sharp(tau,n) = sup_{eta in R^d} B(tau;n,eta) |ahat(tau,n,eta)|` is an `iSup` over an
uncountable index set, and such a supremum is not measurable in general — `Measurable.iSup` asks
for `[Countable iota]` and there is no way around that hypothesis. What rescues the statement is
joint continuity of the fibre in `(tau, eta)` (P23 item H1): a continuous function attains the same
supremum over a dense sequence as over the whole space, because `{eta | f eta <= S}` is closed and
contains a dense set. `EuclideanSpace R (Fin d)` is separable, so `TopologicalSpace.denseSeq`
supplies the sequence and the supremum becomes countable.

This is the only place in Layer I where H1's *joint* statement is used for something other than
feeding a landed engine, and it is exactly the step that separate continuity in `tau` and in `eta`
would not support.

The other two factors are soft: `Density.varrho` is `<tau>^b * A(tau;l,l*tau) * |rhohat(tau,l)|`
pushed into `R>=0-infinity`, all three real factors continuous in `tau` (the last by P23 item H2),
and the weight `<l, tau*l>^{1-sigma}` is continuous by `CylinderFourier.continuous_mixedBracket` at
a positive base. `Measurable.ennreal_tsum` over the countable punctured lattice closes it.

## Downstream users

Item **I8** (`Limit.globalData13_of_solution`), where `measurable_Vsum_of_solution` is the `hV`
field.

## Compatibility notes

Measurability holds at **every** real `tau`, where `GlobalData13.hV` asks for it on all of `R`; no
positivity of `tau` is used.

⚠ The two continuity legs of `Density.Phisharp`'s integrand are proved separately at the *fibre*
level rather than by restricting a joint statement with `Continuous.comp` against an ascribed type:
that restriction does not terminate on this integrand. The dense sequence is likewise kept opaque
(obtained by `obtain` from an existential) so that nothing tries to unfold
`TopologicalSpace.denseSeq` through the `EuclideanSpace` instances.

## Deferred tasks

`MATH-P23-phisharp-uncountable-sup` records why `GlobalData13.hV` is not the routine
`Measurable.ennreal_tsum` the blueprint's item I7 sketch describes: `Density.Phisharp` is an `iSup`
over a continuum, `Measurable.iSup` requires a countable index, and the dense-sequence argument —
which is what makes item H1's joint statement load-bearing here — is the item's real content.
