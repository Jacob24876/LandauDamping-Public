---
module_path: LandauDamping/RegularizedVP/Carrier/Weight.lean
import_path: LandauDamping.RegularizedVP.Carrier.Weight
namespace: RegularizedVP
dependency_layer: Measure
status: production
source: p00b-xast-continuation
tags:
  - regularized-vp
  - xast-carrier
  - velocity-weight
  - polynomial-weight
  - withDensity
  - multi-index
  - landau-damping
---

# The `X_*` carrier — velocity weight and base measure

The pure real-analysis / measure layer under the `X_*` carrier of the P00B
regularized-VP continuation argument: the velocity index set `𝒜`, the velocity
monomials `v^α`, the polynomial weight `P_M(v) = ∑_{|α|≤M} v^{2α}`, the mixed phase
space `ZV d`, the unweighted base measure `μ_phys`, and the weighted base measure
`μ_M = μ_phys.withDensity P_M(·.2)`.

Nothing here mentions a carrier type, an operator, or a hypothesis bundle — every
declaration is a statement about a polynomial or a measure. That is why the module
imports only `Mathlib` plus one combinatorial helper, and why it is the first slice
of Stage 7.

## Main definitions

- `Aindex` — the finite velocity index set `𝒜 = {α : Fin d → ℕ | ∑ i, α i ≤ M}`, the
  source's `𝒜` of `eq:P00B-Xast-norm`. **Re-pointed**, not re-defined: it is
  `MultiIndex.multiIndexLeDeg d M` under the packet's name (see *Compatibility notes*).
- `vMonomial` — the real velocity monomial `v^α = ∏ i, (v i)^(α i)`, on
  `EuclideanSpace ℝ (Fin d)`.
- `weightPM` — the **polynomial velocity weight** `P_M(v) = ∑_{α∈𝒜} (v^α)²`, i.e.
  `∑_{|α|≤M} v^{2α}`. This is the representation device of the whole stage: it is the
  density that turns `∑_α ‖v^α g‖²_{L²}` into a single weighted integral.
- `ZV` — the **binding** mixed phase space, `CylinderFourier.Cylinder d d`. Chosen to match
  the P00A `FieldTrace`/`FiberSobolev` convention already used throughout this repo, so that
  the `∇_v`, `∇_z`, `S_ε` and `𝕋^d`-periodicity of later slices connect without a second
  re-typing. **P16a item 1** re-points it onto the base repo's `Cylinder d d`, which is the
  *same* `abbrev` `UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)`; `ZV` survives as the
  packet-facing name.
- `muPhys` — the **unweighted** base measure `CylinderFourier.cylinderMeasure d d`: mass-`1`
  Haar on `𝕋^d` tensored with Lebesgue on `ℝ^d`. **P16a item 1.** An `abbrev`, so
  `Lp ℂ 2 (muPhys d)` *is* `CylinderFourier.CylinderL2 d d` — which is what makes the graph
  operators land in the field-trace layer's own `L²` with no transport, and what closed
  `MATH-torus-instance`. See *Compatibility notes*.
- `weightPMmix` — `P_M` lifted to `ZV d`, depending only on the velocity coordinate `p.2`.
- `muXast` — the weighted base measure `μ_M = μ_phys.withDensity (ENNReal.ofReal ∘ P_M(·.2))`,
  whose `L²` is the carrier `Xast` of `Carrier/Graph.lean`.

## Main theorems

- `mem_Aindex` — membership in `𝒜` is exactly the total-degree bound `∑ i, α i ≤ M`.
  A re-export of `MultiIndex.mem_multiIndexLeDeg`; consumers never unfold the `biUnion`.
- `zero_mem_Aindex` — `0 ∈ 𝒜`, since `M ≥ 0`. The source's "Since `M ≥ 0` we have
  `0 ∈ 𝒜`" (`lem:P00B-base-domination`), and the hypothesis every `A₀` fact needs.
- `vMonomial_zero` — `v^0 = 1` (`simp`).
- `continuous_vMonomial`, `continuous_weightPM`, `measurable_weightPM` — the weight is
  continuous, hence measurable: a finite sum of squares of finite products of continuous
  coordinate powers, read off `PiLp.continuous_apply`.
- `vMonomial_sq_le_weightPM` — **single-monomial domination** `(v^α)² ≤ P_M(v)` for
  `α ∈ 𝒜`: one nonnegative summand is at most the sum. This is the inequality that makes
  `A_α` well defined on the carrier and bounded by `1`.
- `one_le_weightPM` — `1 ≤ P_M(v)`, from the `α = 0` summand being `1` and the rest
  nonnegative. The analogue of the source's `m ≥ 1`, in the weight coordinates.
- `weightPM_pos`, `weightPM_nonneg` — strict positivity and nonnegativity of the weight.
- `weightPMmix_pos`, `weightPMmix_nonneg`, `measurable_weightPMmix` — the same three
  facts on the mixed space, by composition with the velocity projection.

## Mathematical role

Fixes the two representation choices the entire regularized-VP continuation layer is
stated in — the weight `P_M` and the base space `ZV d` — and proves the three facts
about `P_M` that everything downstream consumes: `1 ≤ P_M` (positive definiteness and
base domination), `(v^α)² ≤ P_M` (well-definedness and the operator bound `‖A_α‖ ≤ 1`),
and measurability (so `withDensity` is legitimate).

## Representation choice — the `g`-parametrization, and why `P_M` exists

The source realizes `X_*` as `⋂_{|α|≤M} 𝒟(A_α)` with the graph inner product
(`eq:P00B-Xast-carrier`, `eq:P00B-Xast-inner`), where
`A_α h = v^α e^{r_*⟨∇_{z,v}⟩^{s_*}} h` (`eq:P00B-Aalpha`) and the multiplier has symbol
`m(k,η) = e^{r_*⟨k,η⟩^{s_*}} ≥ 1` (`eq:P00B-symbol`). This development instead uses the
**weighted-`L²` `g`-parametrization**: writing `g := m(D)h = A₀h`,

    ‖h‖²_{X_*} = ∑_α ‖v^α m(D)h‖²_{L²} = ∑_α ∫ v^{2α}|g|² = ∫ P_M(v)|g|² = ‖g‖²_{L²(μ_M)},

so `h ↦ m(D)h` is an isometry of `X_*` onto `L²(μ_M)`, and `P_M` is exactly the density
that makes it one. The carrier is taken to *be* `L²(μ_M)`, with its element playing the
role of `g`. Consequences, all of them deliberate:

- **The Gevrey multiplier never appears.** `m(D)` is absorbed into carrier coordinates,
  so `A_α` becomes multiplication by the *real* monomial `v^α` and Stage 7 constructs no
  Fourier multiplier at all. That is why this module needs only `Mathlib`.
- **`s_*` and `r_*` are absent.** The source's `X_*` depends on `(M, s_*, r_*)`; the
  carrier here depends on `(d, M)`. The two Gevrey parameters live entirely inside the
  absorbed multiplier.
- **`lem:P00B-Aalpha-closed` is bypassed**, which is the point: the source needs it only
  to prove completeness by hand, and in an `Lp` space completeness is structural. Recorded
  on the `Carrier/Graph.lean` page.
- **The physical norm must be recovered, not read off.** Any statement mentioning
  `‖h‖_{L²_{z,v}}` needs `h = m(D)⁻¹x`. Stage 7 carries that as a bundled field
  `physRep` rather than building it (sign-off `Q1-C`), and building it for real is
  Stage 7.5, register entry `DEC-7`.

The full justification, the two alternatives the source's own Remark recommends and why
each was rejected, and the binding downstream contract are recorded in
`_formalization/phase4_stage7_regularizedvp.blueprint.md` §0(f) and §9.

## No `alignment:` rows are claimed here, and why

Every declaration in this module is part of that representation substitution, and none of
the four objects it introduces is a transcription of a labelled source statement:

- `weightPM` / `weightPMmix` — `P_M` appears **nowhere in the P00B tex**. It is the
  density the `g`-parametrization needs; the source's corresponding object is the symbol
  `m` of `eq:P00B-symbol`, which is a different function of different variables.
- `ZV` / `muXast` — the source works on `𝕋^d_z × ℝ^d_v` with Lebesgue measure and never
  forms a weighted measure.
- `Aindex` — the source's `𝒜` is introduced in prose after `eq:P00B-Xast-inner`
  ("the finite index set `𝒜 := {α ∈ ℕ^d : |α| ≤ M}`") and carries **no `\label`**, so
  there is no label to cite.

Claiming rows for them would be the mistake Stage 3 avoided with `K0maj`/`eps0`: recording
a representation device as if it transcribed a paper equation. The labelled statements
this slice does carry — `eq:P00B-Xast-norm`, `eq:P00B-Xast-inner`,
`prop:P00B-Xast-Hilbert` — are stated over the carrier and are recorded on the
`Carrier/Graph.lean` page.

## Downstream users

`LandauDamping/RegularizedVP/Carrier/Graph.lean` directly (all nineteen declarations);
the rest of the `RegularizedVP` layer transitively — every module in Stage 7 is stated
over `Xast d M`, hence over `muXast`, hence over `weightPM`.

## Compatibility notes

- Imports `Mathlib`, `LandauDamping.Base.MultiIndex` and — since **P16a item 1** —
  `AnalysisBase.HarmonicAnalysis.Cylinder.MixedL2`. The last is what makes the module no
  longer Mathlib-only; it buys the closure of `MATH-torus-instance` (below) and is the
  cheapest possible dependency for it, since `cylinderMeasure` is itself defined from
  Mathlib's `AddCircle.haarAddCircle` with no cylinder theory in between.
- **P16a item 1 — the base measure is `cylinderMeasure d d`, and this closed
  `MATH-torus-instance`.** The position factor `UnitAddTorus (Fin d)` carries **two**
  competing `MeasureSpace UnitAddCircle` paths: Mathlib's `AddCircle.measureSpace 1`, which
  a bare `volume` resolves to, and `CylinderFourier`'s deliberate
  `scoped instance : MeasureSpace UnitAddCircle := ⟨haarAddCircle⟩`. `ZV d` and `Cylinder d d`
  are the same `abbrev`, but `Lp ℂ 2 (volume : Measure (ZV d))` and `CylinderL2 d d` differed
  by an instance argument, so **no term-level bridge from the carrier to the
  `FieldTrace`/`FiberSobolev` layer typechecked** and every statement needing one carried an
  unprovable real-number hypothesis `hF : ‖A_α x‖ = ‖F α‖` in its place. The fix pins the base
  measure to `cylinderMeasure d d`, which is instance-free by construction
  (`cylinderMeasure_eq_pi_prod`), so nothing here depends on which instance is in scope and
  this module deliberately does **not** `open scoped CylinderFourier` — the register's other
  candidate resolution, rejected because it makes the meaning of `volume` depend on an `open`
  line in each of four files. Blueprint decision `D2`. Every proof in this module and in
  `Carrier/Graph.lean` is measure-generic and none inspects `volume`, so no proof changed.
- **`Aindex` is re-pointed onto `MultiIndex.multiIndexLeDeg`.** The source defines it
  locally and says why: "kept local to this pure layer so that the carrier module does
  not depend on the `FieldTrace` infrastructure" — the pattern it copies being
  `FieldTrace.multiIndexLeDeg`. In this repo that reason is already discharged: Stage 4
  moved exactly that declaration out from behind the field-trace name into
  `LandauDamping.Base.MultiIndex`, a `Mathlib`-only module recorded there as a D1
  promotion candidate. The two bodies are character-for-character identical
  (`(Finset.range (q+1)).biUnion (fun m => Finset.Nat.antidiagonalTuple d m)`), as are
  the two membership proofs. So the port re-points rather than carrying a second copy of
  a `Finset` this repo already has. `Aindex` survives as the packet-facing spelling of
  `𝒜`, which keeps every downstream statement verbatim. This is the one deviation from
  the blueprint's description of slice 1 as "Mathlib-only, zero re-pointing".
- **`autoImplicit := false`.** The source relies on auto-bound implicits for the
  dimension in `vMonomial`, `vMonomial_zero` and `continuous_vMonomial`; this repo
  disables that, so `{d : ℕ}` is written out. The elaborated signatures are unchanged —
  the source's auto-bound `d` was implicit too.
- **`positivity` does not see through the weight.** `weightPM` is a `Finset.sum` of
  squares over an index set built by `biUnion`, so it is an opaque nonnegative real after
  the port — the same shape as the `latticeNorm` trap that bit Stage 5 twice. Use
  `one_le_weightPM` / `weightPM_pos` / `weightPM_nonneg` and their `mix` versions. (The
  one surviving `positivity` call in this cluster, in `Carrier/Graph.lean`'s
  `integrable_vMonomial_sq_normSq`, is applied to `(v^α)² * ‖x p‖²` — squares, not the
  weight.)
- **Verbatim port** of `PDE/Kinetic/RegularizedVP/XastSpace.lean` milestones M004.a and
  M004.b-through-`muXast`, at TestProject tag `phase4-reference` (`d806e17`), against
  the same Mathlib revision (`5e932f97dd`, v4.29.1 — pinned identically in all three
  repos, verified from the manifests). Statements and proofs verbatim apart from the two
  items above; nothing restated, reordered or reproved.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- No source label is left unclaimed *by this module* — it claims none, for the reason in
  *No `alignment:` rows* above. The Stage-7 labels that are known not to reach `proved`
  are listed in the blueprint's §4 and recorded on the module that carries each.
