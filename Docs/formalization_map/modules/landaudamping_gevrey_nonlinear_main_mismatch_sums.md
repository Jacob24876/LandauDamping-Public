---
module_path: LandauDamping/Gevrey/Nonlinear/Main/Mismatch/Sums.lean
import_path: LandauDamping.Gevrey.Nonlinear.Main.Mismatch.Sums
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-Sout
    declaration: abs_Sout_le
    status: partial
    divergence: three narrowings, none of them a change to the inequality. **(a) The `(2pi)^d`
      normalization.** The bound reads `(2pi)^d |S^out_alpha| <= ...`, because the repository's
      pairing is the mass-one-torus inner product while the source measures in `L^2(Q_d x R^d)`;
      item 66 carries the same factor and Audit 6's caveat travels with it -- the exponent is the
      velocity dimension `n`, equal to `d` only at `n = d`, which is where this is stated.
      **(b) `streamNormA` is the full-lattice sum** where `eq:P08-Arho` writes a sum punctured at
      the zero mode (`LBL-P07-F4`), inherited unchanged from `eq:P08-T0`; in the safe direction, and
      a P01 convention rather than a defect here. **(c) Conditional on a datum bundle nothing
      exhibits.** The statement quantifies over any elements satisfying the naming equations, the
      `IsMultCoeff`/`IsWeightCoeff` coefficient relations and `ProfileSliceRegular`, exactly as
      items 66, 69 and 72 do; no declaration instantiates it at `f_eps(t)`
      (`MATH-P08-decomp-nonvacuity`). `eq:P08-vaLg` enters as its **conclusion**, once per `beta`,
      which is the `decomposition`/`hstep4` precedent -- item 74 discharges it from
      `B_velocityMul_Lg_eq`, so the composition is compiler-checked and not prose.
  - label: eq:P08-Sin
    declaration: abs_Sin_le
    status: partial
    divergence: the mirror of the `eq:P08-Sout` row and narrowed in exactly the same three ways --
      the `(2pi)^d` normalization with Audit 6's `n = d` caveat, the full-lattice `streamNormA`
      (`LBL-P07-F4`), and conditionality on a datum bundle nothing exhibits
      (`MATH-P08-decomp-nonvacuity`). One difference of substance, and it is the source's own: the
      weight here is `(1 + |alpha|)` rather than `(1 + |alpha - beta|)`, because `eq:P08-vaLg` is
      spent on the **second** slot at `gamma = alpha`, so its data is shared across `beta` and only
      `u_{alpha-beta}`, its weighting and the symbol image are `beta`-indexed. Added termwise the
      two weights give `2 + |alpha| + |alpha - beta|`, which is the bracket `eq:P08-Omega`
      maximizes.
tags:
  - landau-damping
  - gevrey
  - trilinear
  - gaussian-regularizer
  - multi-index
  - energy-estimate
  - asymptotics
---

# P08 slice 11c -- `lem:P08-S` (`eq:P08-Sout`, `eq:P08-Sin`)

The two symbol-mismatch terms of `prop:P08-decomp` are sums over the punctured multi-index set
`{0 /= beta <= alpha}`, and this module is the summation.

`Main/Mismatch/Summands.lean` bounds one `beta`-summand of each; the work left here is the triangle
inequality over the punctured `Finset.Iic alpha`, the fact that the binomial coefficient is the
whole modulus of each scalar, and the `N` -> `R` cast bridge.

## Main theorems

- `norm_multiChoose_mul_I_pow`, `norm_multiChoose_mul_conj_I_pow` -- the two scalars have modulus
  `C(alpha,beta)`, since `|i^{|beta|}| = |conj(i^{|beta|})| = 1`.
- `abs_Sout_le` -- `eq:P08-Sout`.
- `abs_Sin_le` -- `eq:P08-Sin`.

## Mathematical role

### The two weights are genuinely different, and that is the source's asymmetry

`S^out` carries the symbol on `B(v^{alpha-beta} L g)`, so `eq:P08-vaLg` is spent at
`gamma = alpha-beta` and its Leibniz coefficients sum to `|alpha-beta|`. `S^in` carries the symbol
on the *other* slot and splits `B(v^alpha L g)`, whose coefficients sum to `|alpha|`. Added
termwise the two give `2 + |alpha| + |alpha-beta|` -- exactly the bracket `eq:P08-Omega` maximizes,
which is why `Main/Assembly.lean`'s `sum_Sin_add_sum_Sout_eq` can compare against `OmegaConst`
without either half being adjusted.

### `|alpha - beta|` is a real difference of casts, and that is where `beta <= alpha` is spent

`OmegaConst` -- and therefore `abs_T_le_of_terms`, which compares against it -- spells the weight
`(sum_j (alpha j - beta j) : R)`, i.e. **real** subtraction of the casts. The Leibniz coefficients
that actually appear are `(alpha - beta) j` in truncated `N` subtraction. On the punctured
`Finset.Iic alpha` the two agree, because `mem_erase_Iic_iff` gives `beta <= alpha` pointwise and
`Nat.cast_sub` then applies. That step is the **only** place either theorem needs `beta <= alpha`
beyond `beta /= 0`, and it is the one step in this module that was flagged as unverified when the
run that wrote `Assembly.lean` handed over -- `Assembly.lean` was already shaped around this
spelling, so a different one would have cost both theorems.

## Downstream users

`Gevrey/Nonlinear/Main/Assembly.lean`'s `abs_T_le_of_terms` consumes both as its `hSin`/`hSout`
hypotheses, and item 74 (`thm:P08-main`) will supply them there. Nothing else consumes them.

## Compatibility notes

Both statements carry `Gamma_m^2` where the proof spends only one factor (see
`Main/Mismatch/Summands.lean`); `1 <= Gamma_m` makes that a weakening in the safe direction and it
matches the source's display.

## Deferred tasks

- No `sorry`/`admit`/`axiom`. Probed directly in `Meta/AxiomsAudit.lean` -- one line each, since the
  two fix different slots and a single probe would not distinguish them.
- **`thm:P08-main` is not stated** (`MATH-P08-slices4to11`), so neither of these is a headline, and
  neither bounds any energy functional: they bound two of the four terms of a decomposition that no
  declaration instantiates at the packet's profile. Nothing here may be cited as the nonlinear
  energy estimate.
