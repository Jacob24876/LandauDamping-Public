---
module_path: LandauDamping/Book/Independent/FiniteSynthesisLp.lean
import_path: LandauDamping.Book.Independent.FiniteSynthesisLp
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - source-data
  - synthesis
  - lp
---

# Finite Gevrey synthesis in physical L²

## Main theorems

- `bracket_eq_mixedBracket_lp` — private identification used in the Gevrey integrability estimate.
- `FiniteGevreyCoeff.memLp`, `FiniteGevreyCoeff.integrable` — unweighted coefficient consequences of positive-radius Gevrey control.
- `finiteSynthesisL2Const`, `finiteSynthesisL2Const_pos`, `finiteSynthesisL2Const_ne_top` — the positive finite dimensional normalization constant in the synthesis estimate.
- `FiniteGevreyCoeff.memLp_and_eLpNorm_le_of_isMixedSynthesis` — quantitative physical `L²` control by the lattice `L¹` sum of coefficient-fibre `L²` norms.
- `FiniteGevreyCoeff.memLp_of_isMixedSynthesis` — the membership projection of the quantitative bound.
- `tendsto_toReal_eLpNorm_synthesis_of_tendsto_gevrey` — weighted mixed coefficient `L²` convergence implies physical synthesis `L²` convergence, including for coefficient differences.

## Mathematical role

This factors the normalization-sensitive Plancherel argument away from `SourceDatum`: coefficient
finiteness and the synthesis identity are its only source-side hypotheses.

## Downstream users

Retained source moments and the constructed physical uniqueness-class membership proof.

## Deferred tasks

None.
