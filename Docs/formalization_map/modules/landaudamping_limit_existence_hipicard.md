---
module_path: LandauDamping/Limit/Existence/HiPicard.lean
import_path: LandauDamping.Limit.Existence.HiPicard
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p10-density-volterra-reduction
alignment:
  - label: eq:P10-D-duhamel
    declaration: momentOf_duhamelMapZero
    status: proved
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - picard
  - moment-hierarchy
---

# `LandauDamping/Limit/Existence/HiPicard.lean`

P20b **Layer I5, part 1** — the graded Duhamel map and its iterates. Blueprint items 26–29: the
graded counterpart of `Limit/Existence/Picard.lean` and of `Limit/Existence/Local.lean`'s item 25.

## Main theorems

- `momentOf_const_of_isVelocityMomentFamily` — the moments of a constant-in-time field are the naming
  family itself. What makes item 29's base case three one-liners: the Picard seed is the constant
  family `fun _ => f^in_0`, whose moments are literally `f^in_beta`.
- `momentOf_duhamelMapZero` — **item 26, and the identity the whole of Part A exists to prove.**

      momentOf (duhamelMapZero eps W f0 t0 f^in_0 c) t beta (k, eta)
        = f^in_beta (k, eta) + int_{t0}^{t} R_eps[f0](s, momentOf c s)_beta (k, eta) ds .

  Three landed pieces and nothing else: `d_eta^beta` is additive on the two `C^inf` summands
  (`Limit.iteratedCoordDerivX_add_fun`); `d_eta^beta` of the datum is `i^{|beta|} f^in_beta` by
  `MomentData.hinvel`, which is the naming predicate and needs no proof; and `d_eta^beta` passes the
  interval integral by blueprint item 5
  (`CoordSobolev.iteratedCoordDerivX_intervalIntegral`) at item 23's package, after which item 12
  identifies the differentiated integrand. Dividing by `i^{|beta|}` is `Complex.I_ne_zero`. **Every
  later item of Part A is a consequence of this one.**
- `contDiff_duhamelMapZero_fibre` — item 27. `ContDiff.add` of the datum's fibre and blueprint item
  3 at item 23's package.
- `regIterHi_duhamelMapZero` — **item 28.** `Limit.duhamelMapZero` maps the graded class into
  itself. `henv` is item 26 plus the triangle inequality, `MomentData.hinenv` on the datum and
  `Limit.envBound_intervalIntegral` on the integral (the weight is constant in `s`, so this is the
  pointwise substitute for Minkowski), closed by `Limit.PicardSetupHi.budget_ball` — whose
  right-hand side is *literally* `Limit.PicardSetupHi.rhsBound n`, so no arithmetic bridges the two.
  `hlip` is `Limit.envBound_intervalIntegral_sub` at the same integrand bound.
- `picardIterZero_mem_classHi` — item 29. Induction off item 28.

## Mathematical role

The output class's Lipschitz budget is `Limit.PicardSetupHi.rhsBound`, the Duhamel integrand's own
envelope read at the total order — it does **not** depend on the input's, exactly as at order `0`
(`Limit.regIterZero_duhamelMapZero`'s `hLip`). That is why one `L` serves the whole iteration rather
than a sequence of them, and it is what lets item 29 be a plain induction.

## Compatibility notes

- ⚠ **`Limit.envBound_intervalIntegral_sub` is asymmetric**: its `hbound` is over `Set.uIoc t' t`
  while its two integrability slots are over `t0..t` and `t0..t'`. The window membership for the
  first is `Limit.uIoc_sub_subset_window`, named in `Class.lean` for exactly this and spent at every
  order.
- **Role check (blueprint §2, risk R-A0), done by hand.** The only elapsed factor in this file is
  `Limit.envBound_intervalIntegral`'s `|t - t0|`, bounded by `r` through
  `Limit.abs_sub_base_le_of_mem_window` — one lemma, no arithmetic — and that `r` is exactly the one
  `budget_ball` expects. Every constant inside `rhsBound` sits at the absolute horizon `T`; none is
  ever multiplied by `T`.
- Item 26's `label:` is `eq:P10-D-duhamel` and its faithfulness is `exact`: the Duhamel formula, at
  every velocity moment rather than only at the zeroth.

## Downstream users

`Limit/Existence/HiContract.lean` (item 30), `HiLimit.lean` (Layer I6) and `MomentEqn.lean`
(Layer I7).

## Deferred tasks

None of its own.
