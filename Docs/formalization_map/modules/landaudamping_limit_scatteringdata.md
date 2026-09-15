---
module_path: LandauDamping/Limit/ScatteringData.lean
import_path: LandauDamping.Limit.ScatteringData
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:P15-limit-bounds
    declaration: ScatteringData
    status: partial
    divergence: "the inherited P14 bounds are carried as fields of a hypothesis bundle rather
      than derived from the limit object `thm:P15-limit` constructs, which this repository does
      not build (gate G-2 branch (b); register entries `MATH-P15-cauchy-derivloss` and
      `MATH-P10-regprofile`). The bundle is strictly more general than the source's hypotheses --
      the source's limit is one instance -- and it additionally carries the standing regularity,
      the polynomial mode summability, the `!= top` finiteness and the `l^2_k` finiteness of the
      streaming density norm that the landed lemmas genuinely consume, plus the junk-free
      `ℝ≥0∞` tail form `rhoTail` of the density bound. **Three junk-free forms are carried
      alongside the source's two**: the landed `Ener_eps` and `Rho_eps` realize the source's
      suprema as an `sSup` and as `sqrt (lintegral ...).toReal`, both of which return the junk
      value `0` when the set is unbounded or the integral is `top`, so a real bound on either
      carries no information at a fixed time and no finiteness. `rhoTail` (the density, in
      `ℝ≥0∞`, on a tail), `enerPointwise` (the energy, at a fixed `t`) and `hfinB` (finiteness of
      the Gevrey functional, which neither `hfin` -- stated at `sobolevWeight 0` -- nor `hreg`'s
      unweighted `MemLp` gives, since `B(t,k,.)` is unbounded in `eta`) repair that at the three
      places a fixed-time estimate needs it. All three are consequences of `eq:P15-limit-bounds`
      at any instance whose family is bounded, which is what P14's closure supplies.
      Truncated 2026-09-06 in one further respect, weakening the bundle and not what the source
      asserts. The velocity-moment naming field `hvelAll` is now asserted only on the retained
      two-index range `|alpha| + |beta| <= floor m`, where it was asserted at every pair.
      Both of its consumers in the whole tree lie inside that range, so no conclusion moved; see
      the module page's compatibility note and register entry
      `MATH-R6-scatteringdata-unconstructed`."
  - label: rem:P15-duhamel-standing
    declaration: duhamel_identity
    status: partial
    divergence: "the Duhamel identity in time is a hypothesis, not a theorem (the source's flag
      F5, which it states explicitly that it does not prove). It is carried already contracted
      against `X_scat`, as the increment estimate rather than the raw identity, since nothing
      downstream uses another form. Re-contracted 2026-09-06 in a second respect, and this one is
      a change of statement rather than of proof: the right-hand side used to be the source's own
      `int norm(F[f](tau))_{W^{1,infinity}}`, a physical-space SUP norm paired against the
      coefficient-space `ell^2_k L^2_eta` norm on the left, which on this carrier is a Plancherel
      statement rather than the elementary Hoelder bound the source writes. It is now the mode-sum
      envelope `Limit.streamFieldEnvelope`, quantified over the decay rate `0 <= g <= lamInf` --
      exactly the right-hand side of the landed pointwise field bounds
      `Limit.field_le_streamNorm` and `Limit.field_le_streamNorm_decay`, so the new field is
      pointwise dominated by the old one at every `tau >= 0`. Both consumers keep their
      conclusions verbatim at the same constant. Register entry `MATH-P15-duhamel-F5`, trigger
      (b)."
  - label: lem:P15-continuity
    declaration: continuity_equation
    status: partial
    divergence: "the continuity equation is an exact identity that the source derives by
      integrating the Vlasov equation in `v` and Fourier-transforming in `x`. `ScatteringData` is
      indexed by a raw moment family rather than a solution object, so deriving it from the landed
      `Limit.RegProfileSolution`/`Limit.UnregProfileSolution` (register entry `MATH-P10-regprofile`,
      whose coefficient-carrier realization landed 2026-08-20) would need the term-by-term
      differentiation licence `MATH-P10-shear-momentderiv`; it is carried as a field of the bundle
      and re-exported rather than derived. The coefficient statement uses +i with stored signed moments; identifying the converted current with physical velocity moments still requires synthesis."
  - label: eq:P15-continuity
    declaration: continuity_equation
    status: partial
    divergence: "same declaration, same divergence: carried as a bundle field because
      `ScatteringData`'s indexing, not the equation's availability, is what stands in the way of
      deriving it (see `lem:P15-continuity`'s row). The +i sign uses stored signed moments."
  - label: prop:P15-cauchy
    status: not-formalized
    divergence: "**not formalized, and deliberately.** Two independent obstructions, both filed.
      (i) Finding M3, register entry `MATH-P15-cauchy-derivloss`: the source bounds the linear
      part by absorbing `the loss of one Sobolev order into the fixed constant, exactly as q_0 was
      chosen with room to spare`, but `q_0`'s only constraint is `q_0 > d` and there is no spare
      order -- a first-order operator does not act boundedly on a fixed-order Sobolev space, so
      the inequality the Groenwall consumes is not established. (ii) Register entry
      `MATH-P10-regprofile`: the proposition subtracts two copies of `eq:reg-profile`; a
      coefficient-carrier realization of that equation landed 2026-08-20
      (`Limit.RegProfileSolution`/`Limit.UnregProfileSolution`), but nothing here has threaded it
      through the subtraction this proposition needs, so obstruction (ii) is now a plumbing gap
      rather than an absent equation -- (i) alone is independent and sufficient to keep this
      deliberately unformalized regardless. Layers F and G were decoupled from it (gate G-2 branch
      (b)) and are stated against `ScatteringData` instead, so nothing downstream is blocked."
  - label: thm:P15-limit
    status: not-formalized
    divergence: "**not formalized, and deliberately** -- it is `prop:P15-cauchy`'s consumer, so
      `prop:P15-cauchy`'s obstruction (i) (`MATH-P15-cauchy-derivloss`) blocks it transitively
      regardless of Step 3's own content. `ScatteringData` is the hypothesis bundle
      that stands in for its conclusion: the limit this theorem would construct is one inhabitant
      of that bundle, so Layers F and G compose with it for free once it lands."
tags:
  - landau-damping
  - p15
  - scattering
  - hypothesis-bundle
---

# `LandauDamping/Limit/ScatteringData.lean`

The hypothesis bundle Layers F and G are stated against, under gate G-2 branch (b).

## Main definitions

- `streamDensityNorm` — `‖A(t)ρ̂(t)‖_{ℓ²_k}` over the punctured lattice, the quantity all the
  scattering decay comes from.
- `bareDensityHNorm` — `‖ρ(t)‖_{H^q_x}`, the punctured-lattice `H^q` norm of the density trace.
- `bareFieldHNorm` — `‖E(t)‖_{H^{q+1}_x}`, the same for the field.
- `scatFieldConst` — the constant of `Limit.field_le_streamNorm`, `(2π)^{-d/2}·C_W·(∑_k⟨k⟩^{2−2σ})^{1/2}`.
  Moved here from `Limit/Scattering.lean` on 2026-09-06, unchanged, because the re-contracted
  Duhamel field states its bound at it.
- `streamFieldEnvelope` — the mode-sum field envelope `(1+τ)·C·e^{−g⟨τ⟩^s}‖A(τ)ρ̂(τ)‖_{ℓ²_k}`, the
  right-hand side of both landed pointwise field bounds and of the re-contracted Duhamel field.
- `ScatteringData` — the bundle: the coefficient family, the velocity-moment naming equation on the
  retained two-index range `|α| + |β| ≤ ⌊m⌋`, the inherited P14 bounds, the potential hypotheses,
  the standing regularity and finiteness, the named time derivative of the density trace, the
  continuity equation, and the flag-F5 Duhamel increment.

## Main theorems

- `streamDensityNorm_nonneg`, `bareDensityHNorm_nonneg`, `bareFieldHNorm_nonneg` — positivity.
- `half_dim_lt_sigma_sub_one`, `scatFieldConst_pos`, `scatFieldConst_nonneg` — the threshold
  `d/2 < σ − 1` that makes the lattice sum converge, and the constant's sign. Moved here from
  `Limit/Scattering.lean` on 2026-09-06, unchanged.
- `streamFieldEnvelope_nonneg` — the envelope is nonnegative on the forward half-line.
- `velocityMomentNaming` — the `α = 0` slice of the bundle's naming equation, on the retained range
  `|β| ≤ ⌊m⌋`. Renamed and truncated 2026-09-06 from `isVelocityMomentFamily`, whose conclusion was
  the untruncated `Limit.IsVelocityMomentFamily`; see the compatibility note.
- `duhamel_identity` — flag F5, re-exported, at every decay rate `0 ≤ g ≤ λ_∞`.
- `duhamel_identity_zero` — the same at `g = 0`, which is the form `Limit.scatIncrement_le` reads.
- `continuity_equation` — `lem:P15-continuity`, re-exported.
- `iteratedCoordDerivX_zero_fun` — every iterated coordinate derivative of the zero function
  vanishes; the technical step of the inhabitation witness.
- `scatteringData_zero` — **inhabitation**: the bundle is satisfied by the all-zero family, in
  every dimension. Checked at the moment the abstraction was designed rather than deferred to the
  first packet that needs a real instance (`run_acceleration.md` §8.4).

## Mathematical role

`prop:P15-scattering` and `thm:P15-damping` are written in the source "under the hypotheses of
`thm:P15-limit`", but their proofs use only the inherited bounds `eq:P15-limit-bounds` and the
Duhamel identity — never the construction of the limit. Decoupling them is what lets Layers F and
G land while Layer D/E is scoped out, and it composes with Layer D/E for free once that lands.

## Downstream users

`LandauDamping/Limit/Scattering.lean` and `LandauDamping/Limit/Damping.lean`.

## Compatibility notes

⚠ **`hvelAll` was truncated on 2026-09-06.** It is the *two-index* naming equation
`∂_η^β (v^α f)^ = i^{|β|}(v^{α+β} f)^`, not only its `α = 0` slice — `lem:P15-current-bound` applies
the Sobolev sup-embedding to the current `v_j f`, i.e. at a nonzero base index, and the embedding
reads η-derivatives — but it is now asserted only on the **retained** range `|α| + |β| ≤ ⌊m⌋`,
where it used to be asserted at every pair. A whole-tree census (blueprint
`_formalization/r10_scattering_carrier.blueprint.md` Stage 0, run over direct projections, derived
lemmas and destructurings alike) finds exactly two consumers, both strictly inside that range:
`Limit.trace_shift_le` (`Limit/Damping.lean`) at `α = e_j`, `β ∈ multiIndexLeDeg d qsup` under its
own `hqm : qsup + 1 ≤ ⌊m⌋`; and `velocityMomentNaming` above at `α = 0`. Nothing in
`Limit/WeightedScattering/` reads the field at all. The change is a **strict generalization** of the
structure — every consumer is unaffected, every conclusion unchanged, and `scatteringData_zero`
still inhabits it — and its point is that the untruncated form is *unsatisfiable at the `ε` limit at
any budget*: the limiting fibre's `η`-derivatives are the limiting moments and the retained range is
finite by design (`Limit/EpsilonLimit/HkmClass/Fold.lean`). The truncated form is exactly what
`Limit.EpsilonLimitSetup.iteratedCoordDerivX_limitMomentRep`
(`Limit/EpsilonLimit/HkmClass/NamingShift.lean`) proves there.

⚠ **`duhamelIncrement` was re-contracted on 2026-09-06** (register entry `MATH-P15-duhamel-F5`,
trigger (b); blueprint `_formalization/r10_duhamel_increment_recontract.blueprint.md`). Its
right-hand side is now `C_Duh ∫ streamFieldEnvelope P C_W (f τ 0) g τ`, at every
`0 ≤ g ≤ λ_∞`, where it used to be `C_Duh ∫ ‖𝓕[f](τ)‖_{W^{1,∞}}`. The old form paired a
physical-space **sup** norm on the right with the coefficient-space `ℓ²_k L²_η` norm on the left,
which is a *Plancherel* statement on this carrier rather than the elementary Hölder bound the
source writes; no mode sum is dominated by `phaseSupSobolevNorm 1` at any order. The new
right-hand side is exactly what the landed pointwise field bounds already produce
(`Limit.field_le_streamNorm` at `g = 0`, `Limit.field_le_streamNorm_decay` at general `g`), so the
new field is **pointwise dominated by the old one** and the bundle is strictly easier to inhabit.
Two consumers, not one — the re-contraction blueprint's census missed the second:
`Limit.scatIncrement_le` (at `g = 0`) and `Limit.scatIncrement_le_decay` (at general `g`). Both
keep their conclusions verbatim at the same constant, each through the new
`Limit.envelope_L1_tail_le`. **The `g` parameter is load-bearing**: without it
`scatIncrement_le_decay` could not recover the stretched-exponential factor, and the whole R6
decay chain (`MATH-R6-unweighted-decay`) would have been weakened. `scatFieldConst` and its three
supporting lemmas moved here from `Limit/Scattering.lean` in the same edit, unchanged, so that the
field can name the constant its consumers' conclusions use.

`scatteringData_zero` is an inhabitation check, not a nondegeneracy claim: the all-zero family
satisfies the bundle, so no theorem stated against it may be read as a statement about a nonzero
solution without a further instance.

## Deferred tasks

`MATH-P15-duhamel-F5` (the Duhamel identity) and the continuity-equation half of
`MATH-P10-regprofile` (the missing coefficient-carrier equation) are the two fields that would
become theorems if those entries closed.

`MATH-R6-scatteringdata-unconstructed` — **no instance of this bundle is built from the project's
own solution**, and the 2026-09-06 census establishes that `hvelAll` was one of *seven* independent
obstructions to building one at the `ε` limit, not the obstruction. With `hvelAll` truncated and
`NamingShift.lean` landed, the six that remain are, field by field:

1. `f` itself — the bundle wants one family on all of `[0,∞)`; the `ε` limit is horizon-by-horizon
   and has no cross-horizon pointwise representative (`MATH-P15E-global-pointwise-representative`).
2. `duhamelIncrement` — flag F5 (`MATH-P15-duhamel-F5`). ⚠ **Re-priced, then re-contracted, on
   2026-09-06.** The reason recorded until then — continuity of `τ ↦ 𝓕[f](τ)` into `L²_{z,v}` — is
   the *source's* obstruction and was never this repository's: the `ε` limit already has pointwise
   `HasDerivAt` at every retained multi-index and every `(k, η)`, which is strictly stronger. What
   blocked the field was the **spatial** step, and the re-contraction removes it by changing the
   statement rather than by building the missing bridge (see the compatibility note above and
   `_formalization/r10_duhamel_increment_recontract.blueprint.md`). Of the six residuals the
   re-pricing listed, three are gone with the sup-norm right-hand side — the Fourier-inversion
   bridge, Hölder at the cylinder, and the Gevrey memberships beyond `α = 0`. The `ℝ`-parameter
   Minkowski inequality was **wrongly recorded as absent**: it is landed in `AnalysisBase` as
   `FunctionSpaces.eLpNorm_integral_le_lintegral_eLpNorm_general`, and
   `Limit/IncrementFTC.lean` now runs it on `X_scat`. What actually remains is three unlanded
   analytic inputs — fibrewise interval integrability of `unregProfileRhs` in time, joint
   measurability of the derivative on `CoeffIndex d d × ℝ`, and a fibre-`L²` bound of the
   right-hand side by the envelope — plus the moment budget: the landed `HasDerivAt` needs
   `N_scat + 1 + q ≤ ⌊m⌋` with `d < 2q`, where `hNscat` supplies only `N_scat + 1 ≤ ⌊m⌋`.
3. `hcurrent` — the continuity equation, needing `MATH-P10-shear-momentderiv`.
4. `hdtTrace` — `HasDerivAt` of `s ↦ bareTrace (f s 0) s k` at the *moving* point `η = sk`. No such
   statement exists anywhere in this tree at any carrier; `Limit/EpsilonLimit/JointRegularity/`
   supplies continuity in time (`continuousOn_bareTrace_time`), not differentiability.
5. `rhoBound`/`rhoTail`/`hstream`/`hstreamMeas` — density-side bounds at **every** horizon and on
   the infinite tail `(t,∞)`; `Limit.FiniteMomentGevreyLimitOn.rhoBound` is at one horizon `D.T`.
6. `hpolysumm`, and the untruncated `hreg`/`hfin`/`hfinB`/`hmeas` — `hpolysumm` was free for a
   regularized datum because `Π_ε` has finite mode support, which the limit does not; the other
   four are asked at every `α`, and the limit controls only the retained range (the same
   over-asking shape `hvelAll` had, not yet repaired because no consumer census was run on them).

## R11 note (2026-09-11) -- GATE S-i, applied

`Limit.ScatteringData` gained the structure parameters `(mrange qtr : N)` and the fields
`hqdim : d < 2 * qtr` and `hmrange : mrange + 2 + qtr <= floor P.m`, and **three** fields moved:

* `hvelAll` and `hreg` are asked at nonnegative times and on the retained pointwise range
  `|alpha| + |beta| <= mrange`, with `hreg`'s `FieldTrace.S3RegX` order also `mrange`;
* `hdtTrace` is asked at `0 < t`.

The reason is that those three are the only *pointwise* fields at a nonzero base multi-index, and
at an `eps`-limit carrier a pointwise claim at velocity-moment order `|alpha|` spends
`|alpha| + q_tr` moments of the retained range -- the limiting fibre's `eta`-derivatives **are**
the limiting moments. The four fields the pre-edit census expected to need truncating
(`hstream`, `hstreamMeas`, `hfin`, `hfinB`, `hmeas`) did **not**: the carrier vanishes at negative
times by construction, so they are about the zero family there and hold at every real `t`
unchanged.

The bundle is now inhabited at something other than `Limit.scatteringData_zero`:
`Limit.GlobalEquationFamily.globalScatteringData` builds it at the `eps`-limit carrier, which is
what `MATH-R6-scatteringdata-unconstructed` and `MATH-R10-global-scatteringdata` asked for. The
residual scope is `DEC-R11-scatteringdata-scope` (closed, with the measured budget),
`MATH-R11-dttrace-endpoint` and `MATH-R11-damping-chain-at-eps-limit`.
