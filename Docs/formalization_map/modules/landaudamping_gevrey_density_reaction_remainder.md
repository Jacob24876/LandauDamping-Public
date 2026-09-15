---
module_path: LandauDamping/Gevrey/Density/Reaction/Remainder.lean
import_path: LandauDamping.Gevrey.Density.Reaction.Remainder
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: partial
source: p12-density-reaction-kernel
alignment:
  - label: thm:P12-rem
    declaration: exists_schurOperator_norm_RemK
    status: partial
    divergence: existential constant. The tex's dependency claim (`C_rem` depends only on
      `(d,s,a,b,δ,λ_∞)` and not on `T`, `ε`, `k`, `ℓ` or the data) is preserved structurally —
      `C` is bound outside every quantifier and `ε` does not appear — but is not itself a Lean
      statement.
  - label: lem:P12-profiles
    declaration: lintegral_varrhoT_sq
    status: proved
tags:
  - landau-damping
  - p12
  - gevrey
  - remainder-kernel
  - schur-test
---

# The remainder operator (`thm:P12-rem`) and the profile identity (`lem:P12-profiles`)

## Main theorems
- `exists_schurOperator_RemK` — `thm:P12-rem` in squared form:
  `∫⁻ (TKbarE Rem G)² dν ≤ ENNReal.ofReal C·∫⁻ G² dν` for every measurable `G`.
- `exists_schurOperator_norm_RemK` — **`thm:P12-rem` (`eq:P12-rem-operator`)**, P12 item 24: the
  mixed-norm bound `‖∑_ℓ ∫_0^t Rem·G dτ‖_{ℓ²_k L²_t} ≤ C_rem‖G‖_{ℓ²_ℓ L²_τ}`, read in `[0,∞]` as
  the `1/2`-power of the squared form.
- `measurable_varrhoT` — joint measurability of the zero-extended profile on the Schur carrier
  `SchurTest.X d`.
- `lintegral_varrhoT_sq` — **`lem:P12-profiles`, first claim**, P12 item 25:
  `(∫⁻ ϱ_T² dν)^{1/2} = N_b[ρ](T)`.

## Mathematical role
This is the headline of Layer D. `exists_rowBound_RemK` (`Reaction/Remainder/Row.lean`) and
`exists_colBound_RemK` (`Reaction/Remainder/Col.lean`) are fed to the abstract `ℝ≥0∞` Schur test,
and the `1/2`-power turns the squared bound into the operator norm the source states.

`lintegral_varrhoT_sq` is what makes that operator bound usable: it identifies the `L²(ν)` norm of
the density the two majorant operators are applied to (`Density.varrhoT`, the zero extension of
`def:P12-profiles`'s `ϱ`) with `Volterra.Resolvent.Nb`, the functional P10 and P11 state their
estimates in. P12 item 26 consumes the two together.

## Compatibility notes

**The Schur test is P06pre_a's, not P10's (blueprint risk R9(a)).** The source proves
`thm:P12-rem` from its `lem:P12-schur`, which cites P10's `lem:P10-schur`; that lemma is
**deliberately not formalized** in this repo (`generated/CORRESPONDENCE.md` carries the
`not-formalized` row and its rationale — P10 routes through `Volterra.volterra_absorption_Lp` at
`p = 2`). The Lean route is `SchurTest.lintegral_TKbarE_sq_le`
(`LandauDamping/Base/SchurTestENN.lean`), which is stated in exactly the shape `lem:P12-schur`
asks for.

**The `[0,∞)`-versus-`(0,∞)` seam is crossed explicitly (blueprint risk R10).** The source takes
its suprema over `(0,∞)`; `SchurTest.mu_t` is `volume.restrict (Set.Ici 0)` and
`Volterra.Resolvent.NbSqMode` integrates over `Set.Ioc 0 T`. `lintegral_varrhoT_sq` crosses the
seam without loss, because `ϱ_T` is already supported in `(0,T]`: restricting `[0,∞)` further gives
`(0,T] ∩ [0,∞) = (0,T]` on the nose, so no `a.e.` argument is needed. (`Density.restrict_Ici_eq_Ioi`
is P11's handle on the same seam, where the density is not supported in `(0,T]` to begin with.)

**No index-set seam.** `SchurTest.Lat d` is literally `{k : LatticeVec d // k ≠ 0}`, the source's
`k*` and the index set of `Volterra.Resolvent.Nb`, so the two sums agree with no coercion
(`LBL-P07-F4` does not arise here).

**Only `a < s` is used.** Nothing in this subtree uses echo geometry, amplitude comparability, the
resonant core, or `eq:P12-athreshold` beyond `a < s`; every statement carries `has : P.a < P.s`.

## Downstream users
P12 item 26 (`Density.Nb_THL_le`, `Gevrey/Density/Reaction/Main.lean`) — the reaction source estimate
`thm:P12-main`.
