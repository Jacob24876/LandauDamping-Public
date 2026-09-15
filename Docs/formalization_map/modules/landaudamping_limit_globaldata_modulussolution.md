---
module_path: LandauDamping/Limit/GlobalData/ModulusSolution.lean
import_path: LandauDamping.Limit.GlobalData.ModulusSolution
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p14-global-bootstrap-closure
alignment:
  - label: lem:P14-pointwise-cont
    declaration: enerModulus_of_solution
    status: partial
    divergence: "The source lemma's term `I(t) -> 0` -- which is exactly the Lean predicate
      `LandauDamping.EnerModulus` -- PROVED at a constructed `Limit.RegProfileSolution`, where
      `DEC-P19-ener-modulus` recorded two sufficient conditions and no instance. Narrower than
      the label in three recorded ways. (a) It is the `I(t)` half only: the source lemma also
      carries the term `II(t)` (the weight frozen against a moving field) and the assembled
      continuity of `g_alpha`, and those are
      `LandauDamping.continuousOn_gevreyNormB_fixed`/`..._curve` on
      `landaudamping_gevrey_bootstrapcontinuity_energy.md`, not this declaration. (b) The
      multi-index range is the truncated `MultiIndex.multiIndexLeDeg d floor(P.m)` where the source
      fixes an arbitrary `|alpha| <= m`; that truncation is
      `Limit.RegProfileSolution.heqn`'s own (`GATE P20-B` branch (B-gamma),
      `DEC-P20-moment-construction`) and is inherited, not introduced here. (c) The source derives
      `I(t) -> 0` from `f_eps in C^1([0, infinity); X_*)` via `lem:P14-Xast-domination`; the
      constructed solution is a coefficient family with no `X_*` curve, so a Gevrey envelope on the
      solution is taken as an added hypothesis `hgev` instead, and the convergence is proved by the
      source's OWN `II(t)` technique (dominated convergence in `(k, eta)` against
      `CylinderFourier.coeffMeasure d d`) applied to `I(t)`. `hgev` is WINDOW-UNIFORM -- one radius
      and one constant per compact forward window `[0, T]`, both bound outside the time quantifier
      -- rather than the blueprint's single uniform `G`, because P22 Layer A's Gevrey conjunct is
      at the `tau`-graded `Limit.gevFamilyConst ... tau ...` and a `tau`-uniform constant is not
      attainable from the landed machinery (`DEC-P22-layerA-gevrey-constant-graded`,
      `MATH-P20-gevrey-upgrade`). Window-uniform is strictly WEAKER than uniform, so the theorem is
      strictly stronger than the blueprint's printed form; the adaptation is recorded because the
      alternative -- silently taking a uniform `G` -- would push the Gevrey conditionality back out
      of the constructed solution and into this layer's binders. (d) Since
      `MATH-MAIN-same-exponent` the envelope and the weight carry the SAME Gevrey exponent `P.s`,
      so the fixed dominating weight radius is `lam P 0` rather than `P.lam1`: at one exponent the
      weight radius must sit strictly below the envelope's, and the carrier's envelope lives
      strictly below `P.lam1`. `LandauDamping.lam_le_lam_zero` makes `lam P 0` dominate `lam P t`
      on the whole forward half-line, which is all the modulus route needs, and `hgev`'s hypothesis
      is correspondingly `lam P 0 < lam'` rather than `0 < lam'`. The conclusion --
      `LandauDamping.EnerModulus`, at the source's own moving norm `gevreyNormB P t` -- is
      unchanged."
tags:
  - landau-damping
  - p22
  - global-data
  - continuity
  - gevrey
  - energy
  - dominated-convergence
---

# `LandauDamping/Limit/GlobalData/ModulusSolution.lean`

P22 **Layer C**, item C2: `GlobalDataEner.hmod` **proved** at the solution Layer A constructs.

## Main theorem

- `enerModulus_of_solution` -- `LandauDamping.EnerModulus P (fun t alpha => B(S.a t alpha))`
  at a `Limit.RegProfileSolution`, from a window-uniform Gevrey envelope on the solution.

## Mathematical role

`Limit/GlobalData/Modulus.lean` holds Layer C's envelope workhorse and its finiteness corollary;
this module holds the one theorem that spends them at a solution, by dominated convergence in the
coefficient variable `(k, eta)` against `CylinderFourier.coeffMeasure d d`.

It is a separate module for an import reason that is also a mathematical one. The estimate C2 now
runs on is `Limit.exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class`
(`Limit/GlobalData/ModulusSameExponentClass.lean`), **not** the pinned
`Limit.exists_sq_sobolevGevreyWeight_gevBound_exp_le` next door, which is false once the envelope's
exponent and the weight's agree (`MATH-MAIN-same-exponent`). The same-exponent file sits downstream
of `Modulus.lean`, so C2 has to sit downstream of it too.

## The one substantive change the same exponent forces: the dominating radius

The fixed dominating weight radius used to be `P.lam1`, admissible because the exponent gap made
*every* weight radius admissible against an envelope at any positive radius. At a single exponent
the weight radius must sit strictly below the envelope's, and the solution carrier's envelope lives
strictly below `P.lam1` -- so `P.lam1` is exactly the one radius that is *not* available.

`lam P 0` is, and it dominates `lam P t` on the whole forward half-line
(`LandauDamping.lam_le_lam_zero`), which is all the modulus route needs.
`LandauDamping.enerModulus_of_gevrey_continuity_at` is
`LandauDamping.enerModulus_of_gevrey_continuity` with the dominating radius freed from `P.lam1` for
exactly this reason -- a strict generalization, the old statement being its `mu := P.lam1`
instance. `hgev`'s radius gap `lam P 0 < lam'` is what `Limit.gevWindow_of_solution` supplies, at
`Limit.gevWindowRadius P = (lam P 0 + P.lam1)/2`.

## Downstream users

- `LandauDamping/Limit/GlobalData/Assembly.lean` -- `GlobalDataEner.hmod` at the constructed
  solution.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The `alignment:` row is `lem:P14-pointwise-cont`, moved here verbatim from
  `landaudamping_limit_globaldata_modulus.md` when the declaration moved, with one clause added for
  the dominating-radius change.
