---
module_path: LandauDamping/RegularizedVP/Concrete/Carrier.lean
import_path: LandauDamping.RegularizedVP.Concrete.Carrier
namespace: RegularizedVP
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:P00-parseval
    declaration: mixedL2Norm_coeffOfXast
    status: proved
    divergence: >
      The source writes Parseval with a named normalization constant `c_d > 0` and
      deliberately leaves it unevaluated ("so that P00 does not depend on
      normalization arithmetic", P00A's remark after `eq:P00A-mixed-plancherel`,
      which identifies it as `(2π)^{d-n}` in the framework it is adapting). This
      repository's mixed-cylinder Plancherel has constant exactly `1`, so the
      identity is proved at `c_d = 1`; the statement is an equality, not a
      domination, and nothing downstream carries a Parseval constant.
  - label: eq:P00B-base-domination
    declaration: opNorm_AalphaCLM_le_one
    source: p00b-xast-continuation
    status: proved
    divergence: >
      Only the second inequality `‖A_α h‖ ≤ ‖h‖_{X_*}`, in bundled form: the
      operator norm of `A_α` is at most `1`. The first inequality of
      `eq:P00B-base-domination` mentions the physical norm and is on the
      `Concrete/Recovery` page. Stated for every `α ∈ 𝒜`, where the source states
      it only at `α = 0`.
tags:
  - regularized-vp
  - xast-carrier
  - plancherel
  - coefficient-field
  - torus-instance
  - landau-damping
---

# The carrier ↔ coefficient bridge, hypothesis-free

Layer A of `P16a` (blueprint items 4–8b): the graph operators bundled as continuous linear
maps, the coefficient field of a carrier element, and the **exact** Plancherel identity
between the coefficient norm the field-trace layer bounds against and the carrier's own `L²`
norm.

## Main definitions

- `AalphaCLM` — the graph operator `A_α` bundled as `Xast d M →L[ℂ] CylinderL2 d d`, for
  `α ∈ 𝒜`. Built by `LinearMap.mkContinuous` off `Aalpha_add` / `Aalpha_smul` with bound `1`.
  Bundling is what lets the physical recovery of Layer C be a `ContinuousLinearMap` composite
  rather than a bare function.
- `coeffOfXast` — the **coefficient field** of a carrier element: the mixed Fourier
  coefficients of its `α = 0` graph image, `FieldTrace.coeffFieldOf (Aalpha d M 0 x)`. Since
  `A₀` is multiplication by `v^0 = 1`, this is the carrier element read as an unweighted `L²`
  function and then transformed.

## Main theorems

- `AalphaCLM_apply` — the bundled operator applies as `Aalpha` (`simp`).
- `opNorm_AalphaCLM_le_one` — `‖AalphaCLM d M hα‖ ≤ 1`: the bundled form of `norm_Aalpha_le`,
  i.e. the second inequality of `eq:P00B-base-domination` as an operator-norm statement.
- `coeffOfXast_def` — the defining equation, for rewriting.
- `mixedL2Norm_coeffOfXast` — **the whole of the carrier ↔ coefficient bridge**:
  `FieldTrace.mixedL2Norm (coeffOfXast d M x) = ‖Aalpha d M 0 x‖`. An identity with constant
  `1`, not a domination. This is `FieldTrace.mixedL2Norm_coeffFieldOf` applied directly, which
  became possible only once item 1 made the two types agree.
- `mixedCoeffL2_coeffOfXast` — the coefficient field of a carrier element is `L²`.
- `aestronglyMeasurable_coeffOfXast` — each velocity-frequency fibre is
  a.e.-strongly-measurable. Together with the previous item these are exactly the two side
  hypotheses `FieldTrace.pullbackField_WNinf_bound` takes, so Layer E can apply it with no
  further conditions on the datum.
- `Aalpha_zero_sub` — `A₀` is additive, read off `AalphaCLM`'s linearity.
- `mixedL2Norm_coeffOfXast_sub` — the difference form:
  `mixedL2Norm (coeffOfXast x - coeffOfXast y) = ‖Aalpha d M 0 (x - y)‖`. The shape
  `FieldTrace.pullbackField_lipschitz_diff` consumes. **Stated on the norms, not pointwise** —
  see *Compatibility notes*.
- `hF_of_coeffOfXast` — **item 8b**: the instance-diamond hypothesis
  `hF : ∀ α ∈ 𝒜, ‖A_α x‖ = ‖F α‖` is `fun _ _ => rfl` at `F := fun α => Aalpha d M α x`.
  In namespace `LandauDamping`, next to its consumers.

## Mathematical role

The field-trace layer bounds a field against `FieldTrace.mixedL2Norm (coeffFieldOf F)` for
`F : CylinderL2 d d`; the `X_*` carrier is a weighted `L²` on `ZV d`. This module is the
seam, and after `P16a` item 1 it is three lines of mathematics: the two spaces are the same
type, so the bridge is Plancherel applied once.

## Why this was frontier work before `P16a`, and is not now

`ZV d` and `CylinderFourier.Cylinder d d` are the same `abbrev`, but the position factor
carried **two** competing `MeasureSpace UnitAddCircle` paths — Mathlib's
`AddCircle.measureSpace 1`, which a bare `volume` resolves to, and `CylinderFourier`'s
deliberate scoped `⟨haarAddCircle⟩`. So `Lp ℂ 2 (volume : Measure (ZV d))` and
`CylinderL2 d d` differed by an instance argument, no term-level bridge typechecked, and
every statement needing one carried an unprovable real-number hypothesis
`hF : ‖A_α x‖ = ‖F α‖` in its place. That is register entry `MATH-torus-instance`, closed by
item 1, which pinned the carrier's base measure to the instance-free `cylinderMeasure d d`.

The payoff is concentrated and was predicted: `mixedL2Norm_coeffOfXast` is one lemma
application, `hF` becomes `rfl` at all three consumer sites, and Layer C's `physicalOf`
composes with `AalphaCLM` with no transport.

## Downstream users

- `LandauDamping/RegularizedVP/Concrete/Recovery.lean` — `AalphaCLM` is the right factor of
  the physical recovery.
- `LandauDamping/Gevrey/CarrierDomination.lean` and
  `LandauDamping/Gevrey/XastBridge/Domination.lean` — `hF_of_coeffOfXast` is the idiom their
  new hypothesis-free specializations use (`xast_normSq_le_Ener_eps_sq_of_carrier`,
  `xast_normSq_le_sum_gevreyNormB_sq_of_carrier`, `gevreyNormB_le_xastNorm_of_carrier`).
- The remaining `P16a` layers: `coeffOfXast` plus the two side conditions are what the
  concrete field functional is built from.

## Compatibility notes

- **The blueprint's item 8 as literally stated is false, and this is the one deviation in
  Layer A.** It asked for
  `coeffOfXast d M (x - y) = coeffOfXast d M x - coeffOfXast d M y`. That is **not** provable:
  `coeffFieldOf` reads the `Lp` *representative* of `Fcyl`, and an `Lp` coercion is additive
  only a.e., so the two sides differ on a null set in general. The usable statement is the
  norm identity `mixedL2Norm_coeffOfXast_sub`, which is what A2 actually consumes, and it goes
  through two new lemmas added to `Base/FieldTrace/FiberSobolev/Plancherel.lean`
  (`mixedL2Norm_congr_ae`, `mixedL2Norm_coeffFieldOf_sub`). Nothing downstream wanted the
  pointwise form.
- Two namespaces in one file: the items 4–8 declarations are `RegularizedVP`, and
  `hF_of_coeffOfXast` is `LandauDamping`, matching the namespace of the two `Gevrey` modules
  that consume it.
- Imports `LandauDamping.RegularizedVP.CarrierBridge` and
  `LandauDamping.Base.FieldTrace.FiberSobolev.Plancherel` — the first time the carrier chain
  and the field-trace chain are joined in one module, which is the point.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `eq:P00B-Aalpha` itself (the definition of `A_α`) is claimed on the `Carrier/Graph.lean`
  page, not here; this module only bundles it.
