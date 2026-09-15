---
module_path: LandauDamping/Echo/SchurAssembly.lean
import_path: LandauDamping.Echo.SchurAssembly
namespace: LandauDamping.Echo
dependency_layer: HarmonicAnalysis
status: production
source: p12-density-reaction-kernel
alignment:
  - label: prop:P12-P06
    declaration: exists_rowBound_SchC
    status: partial
    divergence: the constant is existential, as in the four landed masses it is assembled from;
      the tex's `C_P06(d,s,c,b,a,δ,λ_∞,λ_0,c_1)` dependency list is recorded in the docstring,
      not in the statement.
  - label: prop:P12-P06
    declaration: exists_colBound_SchC
    status: partial
    divergence: existential constant, exactly as in `exists_rowBound_SchC` — the source's closed
      form `C_P06` of `eq:P12-P06` is recorded in the docstring, not in the statement.
  - label: cor:P12-P06-operator
    declaration: exists_schurOperator_SchC
    status: partial
    divergence: the constant is existential rather than the source's `C^θ_P06` of `eq:P12-CP06`,
      and it is obtained from the abstract test `SchurTest.lintegral_TKbarE_sq_le` rather than from
      the source's `lem:P12-schur`, whose cited P10 antecedent is not formalized in this repo.
  - label: cor:P12-P06-operator
    declaration: exists_schurOperator_norm_SchC
    status: partial
    divergence: existential constant (`eq:P12-CP06`'s explicit parameter list is docstring-only).
tags:
  - landau-damping
  - p12
  - schur-test
  - echo-resonance
  - kernel-operator
  - lintegral
  - causality
  - mixed-l2
---

# `prop:P12-P06` / `cor:P12-P06-operator` — assembling the four windowed masses into a Schur operator bound

## Main definitions
- `SchC` — the causally truncated reaction kernel, `Sch P s c t τ k ℓ` for `0 ≤ τ` and `0` for
  `τ < 0`. Formalizes no source statement; see "Why `SchC` exists" below.

## Main theorems
- `SchC_eq_of_nonneg`, `SchC_eq_zero_of_neg`, `SchC_nonneg`, `measurable_SchC` — the truncated kernel's wiring, in the exact `SchurTest.lintegral_TKbarE_sq_le` `hK` shape.
- `rowSum_SchC`, `colSum_SchC_of_nonneg`, `colSum_SchC_of_neg`, `TKbarE_SchC` — `SchC` is indistinguishable from `Sch` inside every consumer, and its `τ < 0` column mass is `0`.
- `exists_rowBound_SchC` — **`prop:P12-P06`, row half**: a single `A ≥ 0` with `SchurTest.RowBound (SchC P s c) A`, uniformly over *every* real `t` and every mode `k`.
- `exists_colBound_SchC` — **`prop:P12-P06`, column half**: a single `B ≥ 0` with `SchurTest.ColBound (SchC P s c) B`, uniformly over *every* real `τ` and every mode `ℓ`.
- `exists_schurOperator_SchC` — **`cor:P12-P06-operator`, squared form**: `∫⁻ (TKbarE (SchC P s c) G)² dν ≤ ofReal C · ∫⁻ G² dν` for every measurable `G : X d → ℝ≥0∞`.
- `exists_schurOperator_norm_SchC` — **`cor:P12-P06-operator` (`eq:P12-P06-operator`)**: the same bound at the `1/2` power, i.e. the mixed-norm `ℓ²_k L²_t ← ℓ²_ℓ L²_τ` operator bound.

## Mathematical role
`LandauDamping/Echo/` already bounds the four *windowed* Schur masses of the reaction kernel —
`nonres_row_bound` and `echo_row_bound` for the row, `res_col_bound` and `echo_col_bound` for the
column — and proves the two window-additivity identities `rowSum_Sch_eq` (at `0 ≤ t`) and
`colSum_Sch_eq` (at `0 ≤ τ`). What was missing, and what this module supplies, is the assembly
into the predicates `SchurTest.RowBound`/`SchurTest.ColBound` that the abstract Schur test
consumes, plus the operator bound that comes out of it. No estimate is re-proved here.

## Compatibility notes

**Why `SchC` exists — a defect in the source's `rem:P12-P06-lean`.** That remark asserts that the
assembly's `t < 0` and `τ < 0` branches are both trivial "because `Sch` vanishes off `τ ≤ t` and
the integrals run over `Set.Ici 0`". Half of that is right. `SchurTest.rowSum` integrates
`τ ∈ Set.Ici 0`, so at `t < 0` every `τ` in the domain has `τ > t`, the kernel vanishes, and the
row mass really is `0`. But `SchurTest.colSum K τ ℓ` integrates `t ∈ Set.Ici 0` at a **fixed** `τ`,
and `SchurTest.ColBound` quantifies over all real `τ`. At `τ < 0` the causal guard `τ ≤ t` holds
for every `t ≥ 0`, so `Sch P s c t τ k ℓ ≠ 0` there — `lam P τ` is defined at negative `τ`, the
drift `t - τ` is positive — and no landed lemma bounds that mass uniformly, since `res_col_bound`
and `echo_col_bound` both assume `0 ≤ τ`. `ColBound (Sch P s c) B` is therefore **not** provable
from the four landed masses and is never stated in this repo. The blueprint's decision D1 (branch
A) carries the causally truncated `SchC` instead; it agrees with `Sch` on the whole support of
every consumer (`rowSum_SchC`, `colSum_SchC_of_nonneg`, `TKbarE_SchC`) and vanishes at `τ < 0` by
construction (`colSum_SchC_of_neg`). `SchC` therefore has no source label: it exists solely to
repair this defect.

**Provenance correction — which Schur test is used.** The source proves `cor:P12-P06-operator`
from its `lem:P12-schur`, which cites P10's `lem:P10-schur`. That label is recorded in
`Docs/formalization_map/generated/CORRESPONDENCE.md` as **deliberately not formalized** (P10 routes
through `Volterra.volterra_absorption_Lp` at `p = 2` instead). The Lean route here is
`SchurTest.lintegral_TKbarE_sq_le` in `LandauDamping/Base/SchurTestENN.lean`, P06pre_a's abstract
`ℝ≥0∞` test, which is stated in exactly the shape the source's `lem:P12-schur` asks for. The
`alignment:` rows for the two operator bounds record this.

**`hd : 0 < d` is carried, not derived.** All four landed masses require it, so items reaching them
require it too. `P.hd : 1 ≤ d` would supply it; keeping the explicit hypothesis matches the landed
signatures exactly and avoids a second convention.

**`hathr` is a hypothesis, not a field.** The threshold `P.a < (3*s-1)/2` is carried explicitly
(as `ha'`, matching the four landed bounds verbatim) rather than added to `LDParameters`. That is
the standing P11 decision, restated by P12's decision gate D2; `LandauDamping/Parameters.lean` is
untouched and the `LBL-P11-a-lt-s` register trigger does not fire.

**The operator bounds are stated at arbitrary `(P, s, c)`, not at the rescaled parameters.** The
source states `cor:P12-P06-operator` at `(λ^θ, c/θ)`; the Lean statements quantify over an
arbitrary parameter bundle and rate, so the source's instance is recovered by taking
`P := P.scaleRadius hθ0 hθ1` and rate `c/θ` (`LandauDamping/Echo/Rescale.lean`). That is a
generalization, not a weakening, and it is why `scaleRadius` leaves `a` untouched: the threshold
hypothesis `ha'` must still be available at the rescaled bundle.

**Every constant is existential.** `∃ C, 0 ≤ C ∧ …`, bound outside the density `G`, the times and
the modes — the repo convention and the property the downstream bootstrap consumes. The source's
closed forms (`eq:P12-P06`'s `C_P06` parameter list and `eq:P12-CP06`'s `C^θ_P06`) are recorded in
the docstrings only. This is the one systematic weakening, and it is recorded on every affected
row.

## Downstream users
P12's Layer C/D remainder and majorant items, which run this operator bound at the rescaled
parameters of `LandauDamping/Echo/Rescale.lean` (`P.scaleRadius`, rate `c/θ₀`).
