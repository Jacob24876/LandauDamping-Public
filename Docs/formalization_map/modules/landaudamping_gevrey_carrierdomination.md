---
module_path: LandauDamping/Gevrey/CarrierDomination.lean
import_path: LandauDamping.Gevrey.CarrierDomination
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
tags:
  - bootstrap-quantities
  - carrier
  - gevrey
  - plancherel
  - domination
  - coefficient-side
  - landau-damping
---

# The carrier/energy domination `‖f‖²_{X_*} ≤ Ener_ε`

Register entry `MATH-xast-ener`. One inequality across the coefficient/physical seam — the
one the endgame actually needs, and **not** the `c_mix = 1` isometry of `D-5`.

## Why this exists, and why it is not D-5

The bootstrap layer is coefficient-side (`Ener_ε` is built from `gevreyNormB`, a weighted
coefficient square); the regularized-VP layer is physical (`X_* = L²(μ_M)` on `ZV d`), and
`regularizedVP_continuationCriterion`'s hypothesis `hbd` is a bound *there*. Feeding a
bootstrap bound into the continuation criterion has to cross the seam.

It crosses one way only. The two-way identification — `Ener_ε` *equals* a physical operator
norm — is `D-5`, needs the Gevrey multiplier constructed (`DEC-7`), and is not used. The
domination is elementary, and the register entry's estimate of 2–4 declarations was low
mainly because the sum-of-squares step wanted its own lemma.

## Why it is nearly free

Three facts already present, none re-derived here:

- `RegularizedVP.norm_sq_eq_sum_norm_Aalpha_sq` — `‖x‖² = ∑_{α ∈ 𝒜} ‖A_α x‖²`, with `A_α`
  landing in the *unweighted* `L²`. The carrier norm is already a sum over velocity
  multi-indices of moments.
- `CylinderFourier.enorm_sq_le_weightedFourierSq` — `‖f‖ₑ² ≤ weightedFourierSq W f` for
  `1 ≤ W`. **The core inequality was already in `AnalysisBase`**; mixed Plancherel with
  constant `1` is inside it.
- `CylinderFourier.one_le_sobolevGevreyWeight` — the Sobolev-Gevrey weight is `≥ 1` for
  `0 ≤ σ`, `0 ≤ λ`. `s` is unconstrained.

And the index sets are literally the same `Finset`: `RegularizedVP.Aindex d M` *is*
`MultiIndex.multiIndexLeDeg d M` by definition, so the carrier's set sits inside the
bootstrap's as soon as `M ≤ ⌊P.m⌋₊`.

## The obstruction this module found: a `MeasureSpace UnitAddCircle` instance diamond

`ZV d` and `Cylinder d d` really are the same `abbrev`, and `cylinderMeasure d d` really is
`volume`. So it looks as though `Aalpha`'s codomain **is** `CylinderL2 d d`. It is not.

- `AnalysisBase` declares `scoped instance : MeasureSpace UnitAddCircle := ⟨haarAddCircle⟩`
  under `CylinderFourier`, deliberately, so its cylinder layer has one instance path.
- `RegularizedVP/Carrier/{Weight,Graph}.lean` do **not** `open scoped CylinderFourier`, so the
  `volume` in `Aalpha`'s codomain resolves to Mathlib's `AddCircle.measureSpace 1`.

The two `Lp` types differ by an instance argument. `cylinderL2_eq_physical` is kept in the
module precisely because it proves the identification **by `rfl`** while not being about
`Aalpha`'s space at all — a reader who writes it, sees it succeed, and concludes the seam is
closed has been misled, and this is the one place that says so.

This is `AnalysisBase`'s own logged risk **A5**, recorded as resolved *within* that repo and
never checked across repos. Registered as `MATH-torus-instance`. It is plausibly part of why
Stage 7 kept `physRep` abstract.

**It is contained, and costs no mathematics.** The carrier-level theorems take the
cylinder-side moment family `F` as input with `hF : ‖A_α x‖ = ‖F α‖` — an equation between
real numbers, which typechecks where a term identity does not. When the instance paths are
unified `hF` becomes `fun α _ => rfl`.

## Main theorems

- `cylinderL2_eq_physical` — `CylinderL2 d d = Lp ℂ 2 (volume : Measure (ZV d))` by `rfl`, for
  the *scoped-instance* reading of `volume`. **Kept as the documented trap**, not as a tool.
- `enormSq_le_weightedCoeffSq_sobolevGevrey` — the core, in `ℝ≥0∞`: `‖F‖ₑ²` is at most the
  Sobolev-Gevrey weighted coefficient square of `F`'s coefficient field.
- `norm_sq_le_gevreyNormB_sq` — the same in `ℝ`, against `Ener_ε`'s summand. **Carries the
  module's one real side condition**, finiteness of the weighted square: `gevreyNormB` is
  `√((·).toReal)` and `toReal ⊤ = 0`, so at an infinite square the right-hand side collapses
  to `0` and the inequality is false. That is the guard `BootstrapQuantities`' docstring
  tells downstream monotonicity steps to carry.
- `Aindex_subset_multiIndexLeDeg` — the index-set inclusion for `M ≤ N`.
- `xast_normSq_le_sum_gevreyNormB_sq` — `‖x‖²` at most the sum of `gevreyNormB` squares over
  the bootstrap's index set. **The strongest statement that needs no `D-4` hypothesis.** Takes
  the moment family `F` with `hF : ‖A_α x‖ = ‖F α‖` (`MATH-torus-instance`).
- `sum_sq_le_sq_sum` — a finite sum of squares of nonnegatives is at most the square of the
  sum. Needed because `Ener_ε` sums the norms, not their squares.
- `xast_normSq_le_Ener_eps_sq` — the statement `MATH-xast-ener` names.
- `xast_normSq_le_sum_gevreyNormB_sq_of_carrier` — **`P16a` item 8b**: the same statement with the
  instance-diamond hypothesis `hF` gone, the moment family being the carrier element's own graph
  images, at which `hF` is `fun _ _ => rfl`. The strongest statement in this module needing
  nothing from `D-4` *and* nothing from `MATH-torus-instance`.
- `xast_normSq_le_Ener_eps_sq_of_carrier` — **`P16a` item 8b**: `MATH-xast-ener`'s headline with
  `hF` gone. What remains is `hfc` (`D-4`) plus the two genuine side conditions.

## What is *not* discharged, and why the page is `partial`

`Ener_ε` takes its coefficient family as an **abstract input** (`Q-HUMAN-1` / `OPQ-M009-3`):
there is no map in this repo from a carrier element to its coefficient field, because the
`f_ε` function space is deliberately not fixed. So `xast_normSq_le_Ener_eps_sq` assumes the
identification as `hfc`, in exactly the style `CarrierBridge` assumes `physRep`.

**That hypothesis is `D-4`'s territory and is undischarged with no witness in this repo** —
so by the Stage-8 slice-3 criterion (`scripts/check_page_status.py`) this page is `partial`,
not `production`. `xast_normSq_le_sum_gevreyNormB_sq` is the escape hatch: it says the same
thing without `hfc` and is what a consumer should use until the function space is fixed.

`hbdd` is a genuine side condition rather than a gap — `Ener_ε` is an `sSup` over a real
image, so `le_csSup` needs it, and without it the supremum is the junk value `0`.

## No `alignment:` rows

This module states no source result. P01 defines the bootstrap quantities and P00B the
carrier; **neither states a comparison between them**, because in the source they are norms
of the same object and no comparison is needed — the comparison exists only because this
formalization keeps the two sides apart. Emitting a row against a label neither packet has
would manufacture a correspondence, which is the defect Stage 8 spent four slices removing.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Discharge `hfc`**, at which point this page becomes `production` and the domination applies to a
  solution rather than to a carrier element paired with an assumed coefficient family. This needs
  **two** things, not one, and an earlier version of this bullet named only the first:
  fixing the `f_ε` function space (`D-4`), *and* the `v^α`/Gevrey-multiplier commutation lemma
  (`MATH-P07-F3`). `hfc` identifies `Ener_ε`'s abstract family with the coefficient fields of
  `v^α m(D)h`, whereas P01 intends `‖B(v^α f_ε)‖` with no `m(D)` between — reconciling those two
  readings of `Ener_ε` is not a function-space choice. Found at the P07 intake, which flagged the
  same ordering mismatch from the source side (`sec:P07-flags`, F3).
- The finiteness hypothesis `hfin` is stated per multi-index. If `InitialBounds`'
  `SmallData.finite` idiom is extended to the carrier, it should supply `hfin` wholesale.
- **Unify the `MeasureSpace UnitAddCircle` instance path** (`MATH-torus-instance`), after which
  `hF` is `fun α _ => rfl` and both carrier-level theorems lose a hypothesis.
- Nothing here needs `D-5`, and closing `D-5` would not simplify it.
