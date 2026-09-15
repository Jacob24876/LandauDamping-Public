---
module_path: LandauDamping/RegularizedVP/Concrete/IBP.lean
import_path: LandauDamping.RegularizedVP.Concrete.IBP
namespace: RegularizedVP
dependency_layer: Kinetic
status: partial
source: p00-reg-vp-gwp
alignment:
  - label: eq:P00-L2-identity
    declaration: shiftedDivIBP_of_integrable
    status: partial
    divergence: >
      `ShiftedDivIBP` becomes a theorem under integrability conditions per direction plus
      `P`-periodicity of the **field** `F`, which the gate as landed does not require and which
      the concrete `pullbackField` satisfies because it is a finite Fourier sum. Three
      refinements of that blueprint sentence, measured on landing. (i) The blueprint said "two
      integrability conditions per direction"; the landed package `ShiftedDivIBPIntegrable` has
      `2 + 3d` — per direction the weighted density `F_j‖u‖²` and **both** of its directional
      derivatives (`∇_v` and `−t∇_z` are discharged in different Fubini orders, so their
      integrals must exist separately whenever `t ≠ 0`), plus the two integrands of the gate
      itself, without which `∫(A+B) = 0` does not yield `∫A = −∫B`. (ii) `0 < d` and `0 < P` are
      added, the first because the divergence-theorem route needs the ambient type as
      `Fin (n+1) → ℝ`. (iii) The identity here is only the integration-by-parts *step* of
      `lem:P00-L2`'s proof, not the lemma's conclusion; the source justifies the vanishing
      boundary term by `z`-periodicity **and** a decay hypothesis at `|v| → ∞` (valid because
      `f_ε ∈ X_*`), whereas the Lean replaces the decay half by `L¹` membership of the
      derivative — strictly different, and neither implies the other in general.
tags:
  - regularized-vp
  - integration-by-parts
  - divergence-theorem
  - fubini
  - periodic-box
  - skew-cancellation
  - landau-damping
---

# Discharging the integration-by-parts gate `ShiftedDivIBP`

`RegularizedVP.ShiftedDivIBP` is one of the four gate propositions that `SkewCancellation.lean`
carries as hypotheses rather than proves. This module derives it, for a smooth `P`-periodic pair
`(F, u)` satisfying explicit `L¹` conditions on the fundamental cell — which is what lets `P16`'s
quadratic instance supply `hIBP` instead of assuming it.

## Main definitions

- `ibpDensity` — the `j`-th weighted density `F_j · ‖u‖²` on phase space, the quantity whose
  shifted divergence integrates to zero.
- `ShiftedDivIBPIntegrable` — the `L¹` package the derivation consumes: the two gate integrands,
  and per direction the weighted density together with both of its directional derivatives.

## Main theorems

- `integral_fderiv_eq_zero_of_integrable` — **the `v`-half.** `∫_{ℝ^d} ∂_{x_j}G = 0` for a
  differentiable `G` with `G` and `∂_{x_j}G` both in `L¹`. **No decay-at-infinity hypothesis.**
- `insertNth_zero_add_single` — `Fin.insertNth j 0 y + Pi.single j P = Fin.insertNth j P y`, the
  shift that identifies the two `j`-faces of the box.
- `periodic_boundary_cancel` — consequently a `P`-periodic field takes equal values on those two
  faces.
- `boxIntegral_split_coord` — **peel the `j`-th coordinate off the box.** `∫_{[0,P]^{n+1}}
  ∂_{x_j}G` equals the difference of the two face integrals, by Mathlib's divergence theorem
  applied to the vector field whose only nonzero component is the `j`-th.
- `integral_box_fderiv_z_eq_zero` — **the `z`-half.** `∫_{[0,P)^d} ∂_{z_j}G = 0` for a `C¹` field
  `P`-periodic in the `j`-th coordinate.
- `re_fderiv_ofReal` — the real part of a directional derivative of `ofReal ∘ N` is the
  directional derivative of `N`.
- `re_shiftedVelocityDeriv_normSqC`, `re_shiftedDivergence_ofReal` — `Re (𝒟ₜ‖u‖²)_j` and
  `Re (𝒟ₜ·F)` written in purely real terms, which is where the `ℂ`-valued statement of the gate
  meets the real analysis the integration by parts is done in.
- `ibpDensity_apply` — the unfolding lemma for the weighted density.
- `fderiv_ibpDensity_v`, `fderiv_ibpDensity_z` — Leibniz for the weighted density, in the
  velocity and position slots.
- `shiftedDivIBP_of_integrable` — **the gate as a theorem** (`eq:P00-L2-identity`).

## Mathematical role: two halves, two different arguments

`𝒟ₜ = ∇_v − t∇_z` has a `v`-half integrated over all of `ℝ^d` and a `z`-half integrated over the
bounded cell `[0,P)^d`, and they are discharged in completely different ways.

The `v`-half is Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` at `g ≡ 1`: the
constant function is globally differentiable, its `fderiv` is `0`, and the identity `∫ f·∂g =
−∫ (∂f)·g` collapses to `0 = −∫ ∂_{x_j}G`. **This is the finding of the slice.** Integrability of
the derivative already supplies everything the boundary flux at infinity was there to provide, so
`VDecayFlux` — which `SkewCancellation.lean`'s docstring calls the honest seam, and which the
source itself flags as a missing hypothesis of its own argument — is **not** a hypothesis of
`shiftedDivIBP_of_integrable`. The gate stays in place for the general `l2_skew_cancellation`,
where nothing supplies the `L¹` conditions; it is no longer a *necessary* input for the concrete
instance.

The `z`-half genuinely has a boundary, and periodicity is what kills it. The coordinate is peeled
off the box by `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'` applied to the
vector field supported in the single direction `j` — so the divergence reduces to `∂_{x_j}G`, all
faces but the two `j`-faces contribute `0`, and the survivors differ by exactly the shift
`insertNth_zero_add_single`. Using the divergence theorem rather than a hand-rolled Fubini peel is
what kept this item short: no `measurePreserving_piFinSuccAbove` argument appears anywhere.

Item 33 then puts the halves together: the Leibniz identity `∑_j 𝒟ₜ_j(F_j‖u‖²) = ∑_j F_j
(𝒟ₜ_j‖u‖²) + (𝒟ₜ·F)‖u‖²` turns both sides of the gate into one integral, which vanishes direction
by direction — `∇_v` by the first half at each fixed `z` (Fubini in the `(z,v)` order), `∇_z` by
the second at each fixed `v` (Fubini in the `(v,z)` order, `integral_prod_symm`).

## The Pi-order `Set.Ico` is not the pointwise half-open box

`fundamentalDomain d P`'s `z`-block is `Set.Ico (0 : X d) (fun _ => P)` in the **product** order,
where `z < b` unfolds to `z ≤ b ∧ ¬ b ≤ z`. That set is the *closed* box `[0,P]^d` minus its
single top corner `(P,…,P)`, **not** `Set.univ.pi fun _ => Set.Ico 0 P`. Two consequences, both
load-bearing:

- the `Ico → Icc` passage the divergence theorem needs is `Set.Icc_diff_right` plus
  `measure_singleton`, not a pi-box `ae` lemma. `Set.pi_univ_Ico` does not exist and cannot: only
  `Set.pi_univ_Ico_subset`, one inclusion, is true.
- at `d = 0` the block is **empty**, since the unique point of `X 0` is its own upper bound.
  Checked directly: `Set.Ico (0 : X 0) (fun _ => P) = ∅`, hence `fundamentalDomain 0 P = ∅`.

## `d = 0` and `d = 1`, checked (blueprint risk `R3`)

- **`d = 0`.** The cell is empty, as `R3` says. But what `R3` predicted — that the affected
  statements are *false* rather than vacuous — does not hold for this slice.
  `integral_box_fderiv_z_eq_zero` is not even statable at `d = 0` (`Fin 0` has no `j`), and
  `ShiftedDivIBP P t F u` at `d = 0` is provable **unconditionally**: both integrands are empty
  sums, so the identity reads `0 = −0`. `0 < d` is therefore a requirement of the route (the
  divergence theorem needs the ambient type as `Fin (n+1) → ℝ`), not a repair of a false claim.
- **`d = 1`.** Nondegenerate: `volume (Set.Ico (0 : X 1) (fun _ => P)) = ENNReal.ofReal P`, and
  both `integral_box_fderiv_z_eq_zero` and `shiftedDivIBP_of_integrable` instantiate.
- `ShiftedDivIBPIntegrable` is satisfiable — it holds for the zero lift at every `d`, `P`, `t` —
  so the theorem is not vacuous by an unsatisfiable hypothesis. That witness is degenerate; a
  non-degenerate one (a Gaussian in `v` against the concrete `pullbackField`) is item 37's job.
- Item 31 carries no dimension hypothesis at all: it integrates over the whole space and is
  vacuous in `j` at `d = 0`.

## Page status is `partial`, and exactly why

Under `scripts/check_page_status.py`'s sharpened criterion — *does the repo contain a proof of
the hypothesis for a concrete instance?* — the answer for `ShiftedDivIBPIntegrable` is **no**.
Discharging it for `u = S_ε f(t)` is `P16b` item 37's job and needs `∇u ∈ L²`, i.e. Layer G's
item 30. So the conditionality here is a gap rather than reusability, and the page is `partial`
even though every theorem in it is proved with no `sorry`. The two halves
(`integral_fderiv_eq_zero_of_integrable`, `integral_box_fderiv_z_eq_zero`) are unconditional in
the ordinary sense of an analysis lemma and would be `production` on their own; the page status
tracks the headline.

## Downstream users

None yet. This is the `hIBP` supplier for `P16b` item 37 (`skewBridge_concrete`). Note that item
37 is now recorded as blocked by an obstruction **prior** to this one: register entry
`MATH-P16-seps-smooth-lift`, restated 2026-08-21, finds `L2SkewBridgeData` unsatisfiable for any
bundle whose `physRep` is not an isometric identification, because `m(D)^{-1}` does not commute
with multiplication by the field. That is a defect of the *bridge datum*, not of `hIBP`; this
module's contribution is unaffected and stays the right supplier for whatever shape the bridge
finally takes.

## Compatibility notes

- Imports only `LandauDamping.RegularizedVP.SkewCancellation`, so it can be read and reused
  independently of the rest of the `Concrete/` layer.
- `SkewCancellation.lean` is **not** edited by this module: `l2_skew_cancellation` keeps all four
  gates and all three formally-unused hypotheses, exactly as its docstring says. What changes is
  that `hIBP` is now derivable for the concrete instance from `hu_smooth`/`hu_per`/`hF_smooth`
  plus `L¹` data — which is what that docstring's note predicted would happen.
- `hFper` is stated for **every** shift direction `i` (`F (z + Pi.single i P) v j = F z v j`),
  though the proof only ever uses `i = j`. Kept as stated in the blueprint because the concrete
  field is periodic in all directions and a per-direction hypothesis would be a strange surface.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `VDecayFlux` is **not** retired as a definition, and `l2_skew_cancellation` still takes it. Only
  the claim "it is a necessary input" is retired, for the concrete instance. Removing the gate from
  the general lemma is a separate decision and is not taken here.
- Reachable from `LandauDamping.All` (the import was added in the same commit, in the `P16b`
  block), so the whole-tree build and `check_axioms.py` both see it.
- **The blueprint's two extra hypotheses `hWconj`/`hAconj` are not carried, and are not needed
  here.** `ShiftedDivIBP` and `skewIntegrand` already type the field as `X d → X d → (Fin d → ℝ)`,
  so realness of `F` is a *typing* fact at this layer, not an assumption. The realness obligation
  (`MATH-P08-Wreal`, `MATH-P08-conjsym-open`) lands on whoever builds `F` from `fieldCoeff`, i.e.
  item 37, and those two entries stay open as prerequisites of that item rather than of this one.
- `ShiftedDivIBPIntegrable` was checked satisfiable (the zero lift, every `d`, `P`, `t`); the
  witness is degenerate, and no non-degenerate one is landed. That is what makes the page
  `partial`.
