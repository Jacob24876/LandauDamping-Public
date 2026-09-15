---
module_path: LandauDamping/RegularizedVP/Concrete/Continuity.lean
import_path: LandauDamping.RegularizedVP.Concrete.Continuity
namespace: RegularizedVP
dependency_layer: Kinetic
status: production
source: p00b-xast-continuation
alignment:
  - label: prop:P00B-local-lipschitz
    declaration: continuous_prodLowConcrete_FepsTotal
    status: partial
    divergence: >
      The proposition's "Moreover `(t,f) ↦ NL_ε(t,f)` is continuous from `[0,T] × X_*`
      to `X_*`" clause, for the **linearized** vector field: this proves joint
      continuity of the field-times-carrier factor `(t,x) ↦ 𝓕_ε[x](t)·g`, which *is*
      `−NL_ε` once `Seps = 0` (see `Concrete/Assemble.lean`), but says nothing about
      the quadratic term. It is also about the repaired regularizer
      `J^flat_ε = Π_ε ∘ M_θ` of `MATH-P11-repair-intake` rather than P00's `J_ε`, and
      it is stated on all of `ℝ × X_*` rather than `[0,T] × X_*` — the latter is
      *stronger*, and is available because the construction clamps `t` into `[0,T]`.
      The Lipschitz and growth clauses of the same proposition are proved elsewhere,
      over an arbitrary bundle, in `RegularizedVP/LocalLipschitz.lean`.
tags:
  - regularized-vp
  - joint-continuity
  - dominated-convergence
  - field-functional
  - finite-mode-sum
  - landau-damping
---

# Joint continuity of the linearized vector field

Supplies the `NL_jointContinuous` field of `ImportedRegularizedEstimates` for the `P16a`
instantiation. Written because the *field*-level continuity the bundle used to demand is **false**
— see `MATH-P16-feps-continuity` and `Concrete/Field.lean` — so the continuity has to be taken
after multiplying by the carrier element and integrating, in the `X_*` norm.

## Main definitions

- `FepsTotal` — the field functional made **total in `t`** by precomposing `FepsConcrete` with
  `Set.projIcc 0 T`, which is continuous and the identity on `[0,T]`. The bundle's `Feps` field is
  total in `t` while `FepsConcrete` needs `t ∈ Icc 0 T`; `[0,T]` is the only interval on which
  `eq:reg-profile` is posed, so nothing is lost.

## Main theorems

- `FepsTotal_toFun`, `FepsTotal_of_mem` — the underlying function, and agreement with
  `FepsConcrete` on `[0,T]`.
- `FepsTotal_norm_le`, `FepsTotal_diff_norm_le` — A1 and A2 for the total field, **for every
  `t : ℝ`**. Stronger than A1/A2 themselves, because `projIcc` always lands in `[0,T]`; this is
  what the dominating function of the convergence argument needs.
- `fieldCoeff_eq_zero_of_Pieps_eq_zero`, `field_eq_finsum` — **the mode sum is finite.**
  `fieldCoeff` carries `Pieps ε k` as a factor through `densityTrace`/`Jeps`, so it vanishes off
  the finite set `finite_support_Pieps`, and the `tsum` of `inverseFourierSeries` collapses to a
  `Finset.sum`. This is what removes *all* uniform-convergence machinery from the argument.
- `continuous_fieldCoeff_time`, `continuous_field_uncurry`, `continuous_pullbackField_time` —
  pointwise continuity, jointly in `(t,x)` and then in `t` alone along the characteristic shift.
  The only analytic input is the landed `FieldTrace.continuous_densityTrace_fiber`.
- `continuous_fieldAlongSection_FepsTotal` — the same, read along the measurable section.
- `tendsto_eLpNorm_two_of_dominated` — **`L²`-dominated convergence along `𝓝 t₀`**, for
  `ℂ`-valued functions on an arbitrary measure space. **A promotion candidate**: see
  *Compatibility notes*.
- `norm_prodLowTerm_sub_eq_eLpNorm` — the `Lp`-norm of a one-term difference as an `eLpNorm`,
  which is the bridge into the convergence lemma.
- `tendsto_prodLowTerm_of_pointwise`, `tendsto_prodLowConcrete_of_pointwise` — the `t`-direction,
  one term and then summed, stated abstractly in the family `F : ℝ → PhaseSupW d N` with a uniform
  bound plus pointwise continuity.
- `prodLowConcrete_sub_left` — the `sub` form of left-linearity, for the `f`-direction.
- `continuous_prodLowConcrete_of_estimates` — the assembly, abstract in the field family: an A1
  bound, an A2 bound and pointwise continuity give joint continuity.
- `continuous_prodLowConcrete_FepsTotal` — **the term the bundle consumes.**

## Mathematical role

The `f`-direction and the `t`-direction are genuinely different arguments and must be taken in
different norms, which is the whole content of this module:

* **`f` at fixed `t`.** A2 plus bilinearity of the tame product gives a Lipschitz bound
  `d · C · ‖g‖ · ‖x − x₀‖`, **uniform in `t`**. This part *does* go through the `PhaseSupW` norm,
  and legitimately so — A2 is a uniform bound, not a continuity statement.
* **`t` at fixed `f`.** Here the `PhaseSupW` norm is useless: the difference of two times has sup
  norm equal to the field's oscillation however small the step. So the difference is taken after
  multiplication by `g` and integration, where dominated convergence applies: pointwise
  convergence from the finite mode sum, and a dominating function `2K·|g_j|` from A1 with `K`
  uniform in `t`.

Adding the two with an `ε/2 + ε/2` at each point gives joint continuity.

## Compatibility notes

- **`tendsto_eLpNorm_two_of_dominated` is general-purpose and belongs in `AnalysisBase`** —
  register entry `PROM-P16-l2domconv`. It mentions no Landau-damping and no cylinder object. It is
  stated here only because it was found mid-slice. Mathlib's own `Lp` dominated-convergence lemmas
  were checked first and none applies: `tendsto_Lp_finite_of_tendsto_ae` and
  `tendsto_Lp_finite_of_tendsto_ae_of_meas` require `[IsFiniteMeasure μ]` and
  `tendsto_Lp_of_tendsto_ae` requires `UnifIntegrable` **and** `UnifTight`, while `muXast d M` is
  σ-finite but infinite in the velocity directions.
- `field_eq_finsum`, `fieldCoeff_eq_zero_of_Pieps_eq_zero`, `continuous_field_uncurry` and
  `continuous_pullbackField_time` are statements about `Base/FieldTrace` objects that sit in
  namespace `RegularizedVP` because that is where they were needed. They would read better under
  `FieldTrace`; relocating them is cosmetic and is not done here.
- **Two measured tactic traps in this subtree.** `rw [add_zero]` matches the `M + 0` inside
  `muXast d (M + 0)` *first* and reports "motive is not type correct" — pin the equation with a
  `have` instead of rewriting by the general lemma. And `abel` on `PhaseSupW` times out at `whnf`,
  because `PhaseSupW.instAddCommGroup` leaves `nsmul := nsmulRec` / `zsmul := zsmulRec`, which is
  exactly what `abel` normalization has to unfold; `sub_add_cancel` closes the same goal at once.
  Both are recorded on `MATH-P16-feps-continuity`.

## Downstream users

`LandauDamping/RegularizedVP/Concrete/Assemble.lean` — `linearizedOperators_NL_jointContinuous`
is this module's headline instantiated at the linearized operator record, and it is the bundle's
`NL_jointContinuous` field.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `PROM-P16-l2domconv` — promote the dominated-convergence lemma.
- `MATH-P11-repair-intake` — this is a fourth site where the repaired regularizer is the object
  formalized.
