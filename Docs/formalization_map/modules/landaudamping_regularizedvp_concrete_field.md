---
module_path: LandauDamping/RegularizedVP/Concrete/Field.lean
import_path: LandauDamping.RegularizedVP.Concrete.Field
namespace: RegularizedVP
dependency_layer: Kinetic
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:P00-field-functional
    declaration: FepsConcrete
    status: partial
    divergence: >
      Two differences, both recorded rather than repaired. (1) The regularizer inside
      `densityTrace` is the **repaired** `J^flat_ε = Π_ε ∘ M_θ` of
      `MATH-P11-repair-intake` rather than P00's `J_ε = M_{θ_ε}S_ε` of
      `eq:P00-regularizers`, so this realizes the repaired model's field functional and
      not the one `eq:P00-field-functional` displays. This is the third site where the
      repaired model is the one formalized. (2) The construction takes `T` and
      `ht : t ∈ Set.Icc 0 T` as arguments and is therefore **not a total function of
      `t`**: both landed inputs (`field_contDiff`, `pullbackField_WNinf_bound`) are
      stated on a bounded time interval, because the `t`-dependence enters through the
      trace `ρ̂_ε(t,k) = Ĵ_ε f_ε,k(t·k)`. The source poses `eq:reg-profile` only on
      `[0,T]`, so nothing is lost mathematically, but an estimate bundle whose `Feps`
      field is total in `t` needs an extension, which this module deliberately does not
      choose.
  - label: eq:P00-field-bound
    declaration: FepsConcrete_norm_le
    status: proved
    divergence: >
      A1 exactly, including the source's quantifier order — the constant is bound
      **outside** the quantifier over `(x,t)`. The right-hand side is `‖physRep x‖` with
      no constant, because this framework's mixed Plancherel identity
      `mixedL2Norm_coeffFieldOf` has constant `1` where the source carries a named `c_d`.
      Inherits `FepsConcrete`'s two divergences above (repaired regularizer, `t` confined
      to `Icc 0 T` — the latter is exactly the `sup_{t ∈ [0,T]}` the source's display
      takes).
  - label: lem:P00-field-bound
    declaration: FepsConcrete_diff_norm_le
    status: proved
    divergence: >
      A2, the field **difference** bound, which `lem:P00-field-bound` does not display
      but which `ass:P00B-imported-estimates`(2) states and which the Lipschitz half of
      L5 consumes; same constant and same quantifier order as A1. The right-hand side is
      `‖physRep (x − y)‖` exactly, via the difference form of the Plancherel identity
      (`mixedL2Norm_coeffFieldOf_sub`) and linearity of `physRep`. Inherits
      `FepsConcrete`'s two divergences.
tags:
  - regularized-vp
  - field-functional
  - pullback-field
  - plancherel
  - a1-a2
  - landau-damping
---

# The concrete regularized field functional, and A1/A2

Layer E of `P16a` (blueprint items 22–24).

## Main definitions

- `FepsConcrete` — **the field functional** `𝓕_ε[f](t,z,v) = E_ε(t, z+tv)` as an element of the
  field space `PhaseSupW d N`, built from the coefficient field of the *physical*
  representative `physRep x`.

## Main theorems

- `mixedCoeffL2_coeffFieldOf_physRep`, `aestronglyMeasurable_coeffFieldOf_physRep` — the two side
  conditions `pullbackField_WNinf_bound` takes, discharged for a physical representative.
- `contDiff_charShift` — the characteristic shift `(z,v) ↦ z + t•v` is `C^∞`, being linear.
- `contDiff_uncurry_pullbackField` — **the pullback field is jointly `C^∞` in `(z,v)`.** There is
  no landed regularity lemma for `pullbackField`; this supplies it, from `field_contDiff` for the
  torus field composed with the shift.
- `FepsConcrete_toFun` — the underlying function (`simp`).
- `FepsConcrete_norm_le` — **A1**, the field bound.
- `FepsConcrete_sub_toFun` — the underlying function of a difference is the pointwise difference.
- `FepsConcrete_diff_norm_le` — **A2**, the field difference bound.

## Mathematical role

A1 and A2 are two of the four estimates `ass:P00B-imported-estimates` assumes. They are the ones
this repository already had the analytic content for — `pullbackField_WNinf_bound` and
`pullbackField_lipschitz_diff`, landed in Stage 5 — and what this module adds is the bridge that
turns their right-hand side `mixedL2Norm a` into the bundle's `‖physRep x‖`. That bridge is an
**identity**, not a domination: `FieldTrace.mixedL2Norm_coeffFieldOf` has Plancherel constant `1`.

## The obstruction this module found: B3 is unsatisfiable in this norm

`ImportedRegularizedEstimates` carries `Feps_continuous` and `Feps_jointContinuous` as part of
its B3 enrichment. **No non-constant concrete field satisfies either**, and the reason is the
supremum over `v`, not any defect of this construction. With
`𝓕_ε[f](t)(z,v) = E(z+tv)`, fixing `t` and taking `h ≠ 0`, the change of variables
`(z,v) ↦ (z+tv, hv)` is a **bijection** of `ℝ^d × ℝ^d`, so already at `N = 0`

    ‖𝓕_ε[f](t+h) − 𝓕_ε[f](t)‖ = sup_{w,u} |E(w) − E(w+u)| = osc(E),

independently of `h`. The difference is bounded **below** by the field's oscillation, so
`t ↦ Feps f t` is *nowhere* continuous unless the field is constant in `x`.

This is a defect of the same kind as the two `P16a` repaired, and it is **stronger than the
source claims**: P00B's `prop:P00B-local-lipschitz` asserts continuity of `(t,f) ↦ NL_ε(t,f)`
into `X_*`, an *integral* norm where dominated convergence applies, and never continuity of
`𝓕_ε` in `W^{N,∞}`. Register entry `MATH-P16-feps-continuity` carries the proof, the numerical
check, and three priced repairs. **Nothing on this page depends on it** — A1 and A2 are uniform
bounds on `Icc 0 T`, not continuity statements — but blueprint items 25–27 do, and they are
therefore not landed.

## Downstream users

Blocked pending `MATH-P16-feps-continuity`: the bundle's `Feps` / `field_bound` /
`field_diff_bound` fields (`P16a` item 25).

## Compatibility notes

- **The blueprint's item 22 signature omitted the hypotheses both structure fields need.** It
  listed `(ε) (hε) (W) (physRep) (x) (t)`; the landed signature adds `C_W`, `γW`, `hC_W`, `hγW`,
  `hW`, `q`, `hq`, `T`, `ht`, because `field_contDiff` and `pullbackField_WNinf_bound` require
  all of them. `hγW` is used only by the second.
- The blueprint's planned sub-items `contDiff_field_of_finite_support` and
  `phaseSupSobolevNorm_pullbackField_ne_top` are **not** separate declarations: the first is
  already landed as `FieldTrace.field_contDiff` (via the `hW` decay route, not the finite-support
  route the blueprint sketched — `field_coeff_coordSummable` supplies the summability), and the
  second is one line inside `FepsConcrete.finite`.
- No `variable` block: `d`, `M`, `N` are bound per declaration, so no declaration silently
  carries an unused section variable.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `MATH-P16-feps-continuity` — the B3 obstruction above. Items 25–27 of the blueprint wait on it.
- `MATH-P11-repair-intake` — this is the third site at which the repaired regularizer, rather
  than P00's `J_ε`, is the object formalized.
