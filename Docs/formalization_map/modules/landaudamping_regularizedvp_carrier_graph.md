---
module_path: LandauDamping/RegularizedVP/Carrier/Graph.lean
import_path: LandauDamping.RegularizedVP.Carrier.Graph
namespace: RegularizedVP
dependency_layer: FunctionSpaces
status: production
source: p00b-xast-continuation
alignment:
  - label: def:P00-Xast
    declaration: Xast
    source: p00-reg-vp-gwp
    status: partial
    divergence: >
      P00's own statement of the high regularized class, definitionally the same
      space as P00B's `eq:P00B-Xast-carrier` claimed below and realized by the same
      `Xast`; the row exists so the P00 side of the correspondence is not blind, and
      was added at the stage close when a label sweep found it unclaimed. Same
      representation divergence as the P00B row: the `g`-parametrization absorbs the
      Gevrey multiplier, so `‖h‖²_{X_*} = Σ_{|α|≤M} ‖v^α e^{r_*⟨∇⟩^{s_*}}h‖²` is
      realized as the plain weighted `L²` norm. Two further clauses of P00's
      definition are **not** formalized: the embedding `X_* ↪ W^{m,∞}_{z,v}` for
      `M ≫ d` (nothing in Stage 7 consumes it), and the parameter constraint
      `s_* ∈ (s, 1]` relating `s_*` to a later packet's bootstrap exponent, which
      cannot be stated before that exponent exists.
  - label: prop:P00B-Xast-Hilbert
    declaration: instCompleteSpaceXast
    status: proved
    divergence: >
      The Hilbert-space property is proved of the `g`-parametrized carrier
      `Lp ℂ 2 μ_M`, not of the source's `⋂_{|α|≤M} 𝒟(A_α)`; that the two are
      isometric is a paper argument this Lean does not formalize, because it
      mentions the Gevrey multiplier `m(D)` and Stage 7 never constructs one
      (`DEC-7`, Stage 7.5). The substitution is licensed by the source's own
      Remark after `eq:P00B-Xast-inner` — "the downstream requirement (used by
      Picard-Lindelof) is exactly that `X_*` be a complete inner-product space;
      the precise representation is otherwise immaterial" — and a complete
      inner-product space satisfying `eq:P00B-Xast-norm` and
      `eq:P00B-Xast-inner` is exactly what is delivered. Completeness is also
      obtained structurally rather than by the source's Cauchy argument, so
      `lem:P00B-Aalpha-closed` is not used.
  - label: eq:P00B-Xast-norm
    declaration: norm_sq_eq_sum_norm_Aalpha_sq
    status: proved
    divergence: >
      Literal transcription of the source formula once `A_α` is read in
      `g`-coordinates: `Aalpha d M α x = v^α · x` equals `A_α h = v^α m(D)h`
      under the carrier dictionary `x = m(D)h`. The Lean statement quantifies
      over all `x` in the carrier rather than over `h ∈ X_*`, and the Gevrey
      parameters `s_*`, `r_*` do not appear.
  - label: eq:P00B-Xast-inner
    declaration: inner_eq_sum_inner_Aalpha
    status: proved
    divergence: >
      Same `g`-coordinate reading as `eq:P00B-Xast-norm`. Conjugate-linear in
      the first argument, matching the source's stated convention.
  - label: eq:P00B-Aalpha
    declaration: Aalpha
    status: partial
    divergence: >
      In `g`-coordinates the Gevrey multiplier is absorbed, so `Aalpha` is
      multiplication by the real monomial `v^α` alone and the factor
      `e^{r_*⟨∇_{z,v}⟩^{s_*}}` of the source definition is absent. Also total
      rather than densely defined: `Aalpha d M α` is defined on all of the
      carrier (`eq:P00B-Aalpha-domain` is not formed) and takes the junk value
      `0` for `α ∉ 𝒜`.
  - label: eq:P00B-Xast-carrier
    declaration: Xast
    status: partial
    divergence: >
      The carrier is `Lp ℂ 2 μ_M`, the weighted-`L²` `g`-parametrization, not
      the source's intersection of maximal domains `⋂_{|α|≤M} 𝒟(A_α)`. The two
      are isometric via `h ↦ m(D)h` (see the *Representation choice* section),
      but that isometry is not formalized here.
  - label: lem:P00B-Aalpha-closed
    status: not-formalized
    divergence: >
      Deliberately not formalized (Stage-7 sign-off decision `Q3-A`, tracked as
      register entry `LBL-aalpha-closed`, status `standing`). Its only role in
      P00B is to identify the limits in the hand-rolled completeness proof of
      `prop:P00B-Xast-Hilbert`; in the `g`-parametrization completeness is
      structural (`Lp.instCompleteSpace`), so the closedness of the graph
      operators is never needed. Not a gap: the result it feeds is proved here
      by other means.
tags:
  - regularized-vp
  - xast-carrier
  - hilbert-space
  - graph-operator
  - weighted-l2
  - withDensity
  - landau-damping
---

# The `X_*` carrier — the Hilbert space, the graph operators, and the two structure identities

The carrier type `Xast d M = Lp ℂ 2 μ_M` with its Hilbert-space instances
(`prop:P00B-Xast-Hilbert`), the graph operators `A_α`, and the two identities that make
the carrier *be* the source's `X_*`: `‖x‖² = ∑_{α∈𝒜} ‖A_α x‖²` (`eq:P00B-Xast-norm`) and
`⟪x,y⟫ = ∑_{α∈𝒜} ⟪A_α x, A_α y⟫` (`eq:P00B-Xast-inner`). Second and last module of Stage 7
slice 1; consumes only `Carrier/Weight.lean`.

## Main definitions

- `Xast` — **the `X_*` carrier**, `Lp ℂ 2 (muXast d M)`. The weighted-`L²`
  `g`-parametrization: the element `x` plays the role of `g = m(D)h = A₀h`, so the
  Gevrey multiplier is absorbed into the coordinates.
- `instNormedAddCommGroupXast`, `instInnerProductSpaceXast`, `instCompleteSpaceXast` —
  the three Hilbert-space instances, each an `inferInstanceAs` forwarding from `Lp`.
  **Named** rather than anonymous (as in the source) so that the fidelity record can
  cite one: an `alignment:` row needs a declaration name.
- `instIsScalarTowerXast` — compatibility of the real and complex scalar actions on the
  carrier. Not needed to state anything here, but required to read a `ℂ`-continuous-linear
  map out of `Xast d M` as an `ℝ`-Fréchet derivative, since
  `ContinuousLinearMap.restrictScalars ℝ` needs `LinearMap.CompatibleSMul`. **Proved, not
  forwarded**: Mathlib has it for neither `Lp` nor a general `ℂ`-normed space, and the tower
  law is `rfl` through `IsScalarTower.of_algebraMap_smul` because
  `NormedSpace.complexToReal` defines `r • x` as `algebraMap ℝ ℂ r • x`. Added
  retroactively, when the `hGderiv` discharge in slice 5 asked for it — a consequence of
  `Xast` being a `def`, which does not carry the rest of `Lp`'s instance graph.
- `Aalpha` — **the graph operator `A_α`**, sending a carrier element to the `L²(μ_phys)`
  class of `p ↦ (v^α) • x p`. Junk value `0` off `𝒜`; `A₀` is the inclusion
  `L²(μ_M) ↪ L²(μ_phys)` since `v^0 = 1`. **P16a item 3**: its codomain is written as
  `CylinderFourier.CylinderL2 d d`, which after item 1's re-pointing of the base measure is
  the same type as `Lp ℂ 2 (muPhys d)`. That is what makes the carrier ↔ coefficient bridge a
  term identity rather than a real-number hypothesis; see *Compatibility notes*.

## Main theorems

- `instCompleteSpaceXast` — **`prop:P00B-Xast-Hilbert`.** The carrier is complete;
  with `instInnerProductSpaceXast` that is the proposition's content, that `X_*` is a
  complex Hilbert space, hence Banach. Structural, from `Lp.instCompleteSpace`.
- `norm_sq_eq_weighted_integral` — **M004.c (i).** `‖x‖² = ∫ P_M(p.2)‖x p‖² ∂μ_phys`.
  The `L²(μ_M)` norm as a *physical* weighted integral: write `‖x‖²` as the `μ_M`-Bochner
  integral of `‖x p‖²` through the `L²` inner product, then move the `withDensity` onto
  the integrand with `integral_withDensity_eq_integral_toReal_smul`. The bridge every
  later identity in the module goes through.
- `inner_eq_weighted_integral` — **M004.c (ii).** The companion for the inner product,
  `⟪x,y⟫ = ∫ P_M(p.2) • (conj (x p) · y p) ∂μ_phys`.
- `muPhys_ac_muXast` — `μ_phys ≪ μ_M`, because the density `P_M` is everywhere positive.
  The *reverse* of `withDensity_absolutelyContinuous`, and what lets an a.e. statement
  travel from the carrier measure back to `μ_phys` — needed because `Aalpha` lands in
  `L²(μ_phys)` while its argument lives in `L²(μ_M)`.
- `aestronglyMeasurable_coe_muPhys` — a carrier element is `μ_phys`-a.e.-strongly-measurable,
  by `mono_ac` along the above.
- `integrable_weightPMmix_normSq` — `P_M·‖x‖²` is `μ_phys`-integrable: it *is* the
  `μ_M`-integrand `‖x‖²`, transported through the `withDensity` identity.
- `integrable_vMonomial_sq_normSq` — each `(v^α)²·‖x‖²` is `μ_phys`-integrable for
  `α ∈ 𝒜`, by domination against the previous item via `vMonomial_sq_le_weightPM`.
- `memLp_vMonomial_smul` — **well-definedness of `A_α`**: for `α ∈ 𝒜`,
  `p ↦ (v^α) • x p` is in `L²(μ_phys)`.
- `Aalpha_coeFn` — for `α ∈ 𝒜`, `A_α x` is represented a.e. by the pointwise product.
  The only fact about `Aalpha` that later proofs use.
- `Lp_two_sq_norm_eq_integral` — generic `L²` fact, the `withDensity`-free core of
  M004.c (i): `‖w‖² = ∫ ‖w p‖² ∂ν` for any measure `ν` on `ZV d`.
- `norm_Aalpha_sq_eq_integral` — per-`α`: `‖A_α x‖² = ∫ (v^α)²‖x‖² ∂μ_phys`.
- `norm_sq_eq_sum_norm_Aalpha_sq` — **`eq:P00B-Xast-norm`.**
  `‖x‖²_{X_*} = ∑_{α∈𝒜} ‖A_α x‖²_{L²}`. Split the M004.c weighted integral through
  `P_M = ∑_α (v^α)²` and commute the finite sum past the Bochner integral, each summand
  integrable by the domination above.
- `norm_Aalpha_le` — **operator bound `‖A_α x‖ ≤ ‖x‖`** for `α ∈ 𝒜`, i.e. operator norm
  at most `1`: one summand of the decomposition is at most the total. At `α = 0` this is
  the *second* inequality of `eq:P00B-base-domination`; the first mentions the physical
  norm and is assembled in `RegularizedVP/CarrierBridge.lean`.
- `inner_eq_sum_inner_Aalpha` — **`eq:P00B-Xast-inner`.**
  `⟪x,y⟫_{X_*} = ∑_{α∈𝒜} ⟪A_α x, A_α y⟫_{L²}`, the polarized companion of the norm
  identity, by the same integral split on the pointwise complex inner product.
- `Lp_ext_of_coeFn` — two `Lp ℂ 2 ν` elements with a.e.-equal representatives are equal.
- `Aalpha_add`, `Aalpha_smul` — `ℂ`-linearity of `A_α`, in the two halves. Proved
  pointwise, which is why `muPhys_ac_muXast` is needed: `Lp.coeFn_add x y` is a
  `μ_M`-a.e. statement about the *argument* and has to be pushed to `μ_phys`.

## Mathematical role

Delivers the carrier that every later Stage-7 module is stated over, together with the
two identities that certify it as a realization of `X_*` and the operator bound that
makes `A_α` a contraction. `prop:P00B-Xast-Hilbert` is what Picard–Lindelöf consumes in
slice 4 (`CompleteSpace` is a hypothesis of `AnalysisBase`'s
`banachContinuationOfBounded`), and `norm_sq_eq_sum_norm_Aalpha_sq` is what the energy
estimates of slice 5 differentiate.

## Representation choice — what it establishes and what it does not

**Established here.** The carrier is a complex Hilbert space, and its norm and inner
product are given by the source's formulas `eq:P00B-Xast-norm` / `eq:P00B-Xast-inner`
with `A_α` read in `g`-coordinates.

**Not established here.** That `h ↦ m(D)h` is an isometry of `⋂_{|α|≤M} 𝒟(A_α)` onto this
carrier. On paper it is immediate — `h ∈ X_* ⟺ ∀α∈𝒜, v^α m(D)h ∈ L² ⟺ ∫ P_M|g|² < ∞ ⟺
g ∈ L²(μ_M)`, with `m(D)` a bijection of its maximal domain onto `L²` because `m ≥ 1` is
positive and finite — but the statement mentions the Gevrey multiplier, which Stage 7
never constructs. The rows for `eq:P00B-Xast-carrier` and `eq:P00B-Aalpha` are `partial`
for exactly this reason, and the row for `prop:P00B-Xast-Hilbert` carries the same note.

**Why `proved` is nonetheless right for the proposition.** The source's own Remark, placed
immediately after `eq:P00B-Xast-inner`, says: *"For formalization, `X_*` should be a carrier
type, not merely a predicate. … The downstream requirement (used by Picard–Lindelöf) is
exactly that `X_*` be a complete inner-product space; the precise representation is
otherwise immaterial."* The source therefore names the requirement and waives the
representation, and the requirement is met — with both defining identities proved on top.
The Remark goes on to recommend two specific representations (the `L²` subtype with the
graph inner product, and a finite `Pi`-product over `𝒜` cut to the diagonal); this
development uses a third. The reasons each was rejected — the subtype forces the
distributional-pairing closedness proof, the product forces an awkward diagonal cut and
cross-`α` inner product — are recorded in the blueprint's §0(f)/§9 and in the source
packet's own `M004` representation-choices note.

**What the substitution costs elsewhere.** Exactly one thing: statements mentioning the
physical norm `‖h‖_{L²_{z,v}}` need `h = m(D)⁻¹x`. Stage 7 carries that recovery as a
bundled continuous-linear field `physRep` (sign-off `Q1-C`), which makes
`lem:P00B-base-domination` `partial` on the `CarrierBridge` page and buys the discharge
of `hGderiv` and `hL2ceil` in slices 5 and 6. Building the recovery for real is
Stage 7.5, register entry `DEC-7`.

## Labels deliberately not claimed

- `eq:P00B-symbol` — the Gevrey symbol `m(k,η) = e^{r_*⟨k,η⟩^{s_*}}` is never formed
  (Stage 7.5, `DEC-7`).
- `eq:P00B-Aalpha-domain` — the maximal domain `𝒟(A_α)` is never formed; `Aalpha` is
  total on the carrier, which is what the `g`-parametrization buys.
- `eq:P00B-base-domination` and `lem:P00B-base-domination` — carried by
  `RegularizedVP/CarrierBridge.lean` (slice 2), where the physical side exists.
  `norm_Aalpha_le` here supplies its second inequality only.

## Downstream users

`LandauDamping/RegularizedVP/CarrierBridge.lean` directly (`Xast`, `Aalpha`,
`norm_Aalpha_le`, the instances); every subsequent Stage-7 module transitively — the
regularized field, the local Lipschitz bounds, the Picard–Lindelöf existence core, the
energy estimates and the GWP headline are all stated over `Xast d M`.

## Compatibility notes

- Imports `LandauDamping.RegularizedVP.Carrier.Weight` only (which brings `Mathlib`).
- **The three instances are named**, where the source leaves them anonymous. Required by
  the fidelity record: an `alignment:` row must name a declaration, and
  `prop:P00B-Xast-Hilbert` has no other declaration to point at. No content change —
  each is the same `inferInstanceAs` term.
- **`Aalpha` lands in `L²(μ_phys)`, not in the carrier.** That asymmetry is inherent to
  the source's definition (`A_α : X_* → L²_{z,v}`) and is why `muPhys_ac_muXast` exists:
  a.e. statements have to travel between the two measures in both directions.
- **P16a item 3 — the codomain is now literally `CylinderL2 d d`, and this is what closed
  `MATH-torus-instance`.** Before P16a the codomain was `Lp ℂ 2 (volume : Measure (ZV d))`,
  elaborated in a file that does not `open scoped CylinderFourier`, so its `volume` carried
  Mathlib's `AddCircle.measureSpace 1` rather than `CylinderFourier`'s scoped
  `⟨haarAddCircle⟩`. The two `Lp` types differed by an instance argument, so
  `F α = Aalpha d M α x` did not typecheck against a cylinder-side moment family and
  `Gevrey/CarrierDomination.lean` / `Gevrey/XastBridge/Domination.lean` had to carry
  `hF : ‖A_α x‖ = ‖F α‖` — a plain equation between reals — instead. `Carrier/Weight.lean`'s
  `muPhys` removes the ambiguity at the source, and `hF` is now `fun _ _ => rfl`
  (`LandauDamping.hF_of_coeffOfXast`). **No statement and no proof in this module changed**:
  every declaration here is measure-generic and none inspects `volume`. What did change is
  the two names that used to say `volume`: `volume_ac_muXast` → `muPhys_ac_muXast` and
  `aestronglyMeasurable_coe_volume` → `aestronglyMeasurable_coe_muPhys`, renamed so the names
  keep tracking the mathematics. Both were used only inside this module.
- **Verbatim port** of `PDE/Kinetic/RegularizedVP/XastSpace.lean` milestones M004.b
  (`Xast` onward), M004.c and M004.d, at TestProject tag `phase4-reference` (`d806e17`),
  against the same Mathlib revision (`5e932f97dd`, v4.29.1, pinned identically in all
  three repos). Statements and proofs verbatim apart from the instance naming; nothing
  restated, reordered or reproved. No `autoImplicit` adjustment was needed in this file —
  its two dimension-implicit declarations (`Lp_two_sq_norm_eq_integral`,
  `Lp_ext_of_coeFn`) already bind `{d : ℕ}` explicitly in the source.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `lem:P00B-Aalpha-closed` is recorded `not-formalized` with its reason, per sign-off
  `Q3-A`; register entry `LBL-aalpha-closed` is `standing`, so a later label sweep reads
  it as settled rather than missing. Its grep trigger fires if an `Aalpha_closed`
  declaration ever appears, which would mean the decision was silently reversed.
- `eq:P00B-Xast-carrier`, `eq:P00B-Aalpha` and `prop:P00B-Xast-Hilbert` flip to fully
  faithful only when the multiplier `m(D)` exists and the identifying isometry is proved
  — Stage 7.5, `DEC-7`.
