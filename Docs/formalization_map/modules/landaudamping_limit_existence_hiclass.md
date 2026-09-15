---
module_path: LandauDamping/Limit/Existence/HiClass.lean
import_path: LandauDamping.Limit.Existence.HiClass
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: ass:P00-potential
    declaration: MomentData
    status: partial
    divergence: "The equilibrium's and the initial datum's all-order pointwise velocity-moment
      envelopes are HYPOTHESES of this development. The source states the equilibrium's as the `L^2`
      Gevrey bound `eq:P00-equilibrium`, for every velocity-moment order `N`, and the datum's as
      membership in `X_*` (`def:P00-Xast`), which carries only the moments of order at most `M`; the
      pointwise all-order reading on the coefficient carrier is neither statement. Smoothness of the
      equilibrium's velocity fibre and monotonicity of the two budgets are likewise hypotheses. GATE
      P20b-B."
  - label: def:P00-Xast
    declaration: momentData_of_classes
    status: partial
    divergence: "Records exactly which facts the landed admissibility classes DO supply: of the eight
      fields of `Limit.MomentData`, `EquilibriumClass` and `InitialClass` give two outright and one
      after dividing out the Gevrey weight, and the remaining five — the two all-order pointwise
      envelopes, smoothness of the equilibrium's fibre, and the two monotonicities — are arguments.
      The source's `X_*` supports only finitely many velocity derivatives, so the all-order reading
      is a strengthening of the source's datum class rather than a transcription of it."
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - moment-hierarchy
  - smoothness
---

# `LandauDamping/Limit/Existence/HiClass.lean`

P20b **Layer I4, part 1** — the graded data and the graded iterate class. Blueprint items 18–22. The
graded twin of `Limit/Existence/Class.lean`: one order-indexed field per order-`0` field, plus the
one genuinely new field the hierarchy needs.

## Main definitions

- `MomentData` — **item 18**, the standing data of the graded construction. Eight fields: for each of
  the equilibrium and the initial datum, the naming predicate, smoothness of the `alpha = 0` velocity
  fibre, an all-order pointwise envelope indexed by the **total** order, and monotonicity of that
  envelope. The equilibrium's envelope sits at `q0 + 1`, one order above the solution's — the landed
  `Limit.envBound_gradVCoeff_zero` convention, kept, because `gradVCoeff` spends exactly one order on
  the factor `eta_j`.
- `RegIterHi` — **item 20**, the graded iterate class on the window `[t0 - r, t0 + r]`. The landed
  `RegIterZero`'s three window spellings character-for-character, with `S` and `L` graded and
  **`hsm` prepended**: `ContDiff R inf` of every velocity fibre at every window time. That is the
  input `DEC-P20-moment-construction` identified as missing — without it there is no `d_eta^beta` of
  the fibre to bound, and `CoordSobolev.iteratedCoordDerivX` silently returns its junk value. `hfib`
  is **not** a field: it is derived, so the graded class has one field *fewer* than the order-`0`
  one.

## Main theorems

- `continuous_of_continuous_chart`, `continuous_of_contDiff_chart` — a fibre continuous (resp.
  smooth) in the `X d` chart is continuous on the velocity frequency. One composition with
  `piLpCLE`; the chart is crossed by composition, never by `rw`.
- `contDiff_of_isVelocityMomentFamily` — **a naming family's fibres are smooth at EVERY multi-index
  as soon as they are at `0`.** `IsVelocityMomentFamily` says `d_eta^beta` of the `alpha = 0` fibre
  *is* `i^{|beta|}` times the `beta`-th fibre, `FieldTrace.contDiff_iteratedCoordDerivX` preserves
  `C^inf`, and the naming factor is a nonzero constant. Landed here because the graded background
  term at index `beta` reads `gradVCoeff f0 beta`, hence `f0 beta` and `f0 (beta - e_j)`, whereas the
  landed order-`0` continuity lemma `Limit.continuousOn_regBg_time` is specialized to
  `gradVCoeff f0 0` and has no general-`beta` counterpart (blueprint risk R-A3).
- `continuous_momentOf_fibre` — **the content of item 22.** Every moment fibre of a smooth field is
  continuous, via `Limit.euclidCoordDerivFamily_xToEuclidean` (`rfl`) and
  `FieldTrace.contDiff_iteratedCoordDerivX`.
- `sum_zero_multiIndex`, `hf0envZero`, `hinenvZero`, `sf0_nonneg`, `sin_nonneg`, `hf0cont`, `hincont`, `hf0smAll`, `hinsmAll`, `hf0contAll`, `hincontAll`
  — `MomentData`'s derived projections. The four `*All` ones are
  `contDiff_of_isVelocityMomentFamily` at the two families. Note the route taken by the two nonnegativity lemmas: the
  envelope fields give nonnegativity only at orders of the form `sum_j alpha j`, which at `d = 0` is
  *only* `0`, so monotonicity off the order-`0` value is what makes them hold at every `n` in every
  dimension (`run_acceleration.md` §8.4's degenerate-parameter check, at `d = 0`).
- `momentData_of_classes` — **item 19.** The landed admissibility classes plus GATE P20b-B's five
  hypotheses assemble `MomentData`. The only content is `hinsm`: `InitialClass.hregin` gives
  `ContDiff R inf` of the datum's fibre **multiplied by the Gevrey weight**, and the weight is smooth
  and strictly positive, so it divides out (`FieldTrace.contDiff_coeff_of_weightMul`).
- `hfib`, `aemeas` — **item 22** (`RegIterHi` namespace): continuity and a.e.-strong measurability of
  every moment fibre, derived from `hsm`.
- `norm_sub_le`, `continuousOn_comp` — the graded time-Lipschitz field read pointwise, and **the
  graded joint-continuity decomposition** (`Limit.RegIterZero.continuousOn_comp` at index `beta`,
  verbatim): `hlip` plus the derived `hfib` make `s |-> (momentOf c s beta)(k, phi(s))` continuous on
  the window for *any* continuous frequency path `phi`, which is exactly the shape the shear's
  shifted argument `eta - s.l` and the density trace's argument `s.l` present. This is why `hlip` is
  a field: it is the input to the per-order time-continuity of the Duhamel integrand (blueprint item
  23, risk R-A3), where the order-`0` development spends `RegIterZero.continuousOn_comp`.
- `toRegIterZero` — **item 21.** The graded class restricts to the landed order-`0` class. A
  projection, not a proof: at `beta = 0` the graded fields *are* the order-`0` fields after
  `Limit.momentOf_zero` and `sum_j (0 : Fin d → ℕ) j = 0`. This is what lets every landed order-`0`
  result apply to a graded iterate with no restatement.

## Mathematical role

`run_acceleration.md` §1.1's question — *what class of data is closed under every operation the
packet applies?* — answered before the estimates that consume it. `momentData_of_classes` doubles as
the record of what the landed classes do **not** supply; the module docstring itemizes all five.

## Downstream users

`Limit/Existence/HiSetup.lean` (the graded Picard setup), and Layers I5–I7 of blueprint Part A.

## Compatibility notes

- **GATE P20b-E branch (E-i).** Every window is `Set.Icc (t0 - r) (t0 + r)`, exactly as
  `Limit.RegIterZero q0 S L t0 r c`. No absolute horizon `T` appears in this file: `T` enters only
  inside the estimate constants, and consumers reach `|t| <= T` from window membership through
  `Limit.abs_le_of_mem_window` at the call site.
- Items 21 and 22 drop the blueprint's `(0 <= q0)` hypothesis: neither proof uses it
  (`Limit.momentOf_zero` is unconditional and `FieldTrace.contDiff_iteratedCoordDerivX` needs no
  order bound). Dropping an unused hypothesis strengthens the statement.
- Blueprint item 23 (`RegIterHi.paramPackage`, the hypothesis package items 3 and 5 consume) is **not
  in this file** — the blueprint targets it here, but it is landed in
  `Limit/Existence/HiParam.lean`, one import above, because this file is already at the
  one-idea-per-file size band and because the package is naturally stated at a
  `Limit.PicardSetupHi`, which lives in `HiSetup.lean`. Three of its inputs are landed here, each
  transcribed from its landed order-`0` counterpart: `contDiff_of_isVelocityMomentFamily` (with the
  four `MomentData.*All` projections it produces), `RegIterHi.norm_sub_le` and
  `RegIterHi.continuousOn_comp`. The last of these is the one the blueprint predicted would
  "generalize verbatim", and it did — see `HiParam.lean` for the measured outcome of risk R-A3.

## Deferred tasks

`DEC-P20b-hierarchy-basetime` (the record of GATE P20b-E's decided branch) stays open until Part A
lands.
