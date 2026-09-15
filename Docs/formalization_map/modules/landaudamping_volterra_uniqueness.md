---
module_path: LandauDamping/Volterra/Uniqueness.lean
import_path: LandauDamping.Volterra.Uniqueness
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: volterra-density-decay-b
alignment:
  - label: thm:main
    declaration: K_VP_arbitrary_Xnorm_bound
    status: proved
    divergence: >
      Paper B's headline theorem, whose display `eq:main-density` already had the row
      below while the theorem itself had none. Added at Stage 8 slice 2 by the
      enclosing-label test. Carries the same profile-finiteness hypothesis recorded
      on that row: the paper places no explicit hypothesis on `ρ` beyond solving the
      equation -- which B123 itself calls "the risky arbitrary-solution statement" --
      and the author confirmed the finite class was intended throughout, so this is
      `proved` with the class made explicit rather than `partial`.
  - label: eq:main-density
    declaration: K_VP_arbitrary_Xnorm_bound
    status: proved
    divergence: the profile-finiteness of ρ (A·‖ρ k‖ ∈ L² at every nonzero mode) is
      an explicit hypothesis where Paper B leaves it implicit in the class that its
      main theorem quantifies over; confirmed by the author that the finite class was
      intended throughout and is how the result will be consumed, so this is
      transcription of an implicit hypothesis rather than a narrowing. The constant
      is the explicit 2 of the K_VP smallness package rather than the paper's
      unspecified C.
tags:
  - volterra
  - uniqueness
  - contraction
  - neumann-series
  - arbitrary-solution
  - x-norm
  - vlasov-poisson
  - landau-damping
---

# Uniqueness for the per-mode Volterra equation

Closes debt **D-1** of the Phase-4 staging plan: inside the smallness window there is only **one**
profile-finite solution of `eq:volterra`, so bounds proved for the constructed Neumann sum transfer
to an arbitrary one.

## Why this was the top of the debt register

Every transfer estimate in the chain is stated for a `ρ` *hypothesised* to satisfy `eq:volterra`,
and every capstone is instantiated at `rhoNeumann`. Without uniqueness, "the solution" is not
well-defined — there might be several, and a bound holding for the constructed one says nothing
about the others. B123 acknowledges this, calling Paper B's version "the risky arbitrary-solution
statement" and offering two repairs in §B2: assume an a-priori per-mode `MemLp`, or prove a
uniqueness theorem. The migration took the first; this module supplies the second.

## The argument, and where it is not free

Pure contraction, and short. Subtracting two solutions cancels the source, so `u := ρ₁ − ρ₂`
satisfies `u = T_K u` a.e.; `eLpNorm_A_volterraOp_le` gives `‖A·‖u‖‖₂ ≤ ε₀·‖A·‖u‖‖₂`;
`ennreal_absorb_le` at `Y = 0` turns that into `‖A·‖u‖‖₂ ≤ (1−ε₀)⁻¹·0 = 0`; and `A ≥ 1 > 0` upgrades
`A·‖u‖ = 0` a.e. to `u = 0` a.e.

**The one genuinely new ingredient is linearity of `volterraOp`.** `∫(f − g) = ∫f − ∫g` needs both
integrands integrable on each slice `(0,t]` — a Bochner integral of a non-integrable function is `0`
by convention, so without integrability the two sides can genuinely differ. That is
`integrableOn_kernel_mul`, and it is the only reason profile-finiteness appears in `volterraOp_sub`.

## Main theorems

- `integrableOn_kernel_mul` — the Volterra integrand is integrable on the slice `(0,t]`: the
  weighted profile is `L²` on `(0,∞)` hence `L¹` on the **finite-measure** slice, `A ≥ 1` drops the
  weight, and the model kernel bound makes the kernel bounded by `C*·δ·t` there.
- `volterraOp_sub` — linearity on profile-finite data.
- `volterraSolution_unique` — **the D-1 deliverable.** Two measurable profile-finite solutions with
  the same source agree a.e. `ε₀ < 1` is essential: it is what makes `(1−ε₀)⁻¹` finite, and at
  `ε₀ ≥ 1` the equation genuinely can have several solutions. Profile-finiteness of **both** is
  equally essential — it makes the left side finite so the absorption is not `∞ ≤ ∞`.
- `eq_rhoNeumann_of_solves` — every profile-finite solution *is* `rhoNeumann`. **This is the
  statement that converts "true of our construction" into "true of the solution".**
- `XnormSq_congr_ae` — the squared `X`-norm sees only the per-mode a.e.-classes.
- `Xnorm_congr_ae` — likewise for the `X`-norm.
- `K_VP_arbitrary_Xnorm_bound` — **`eq:main-density` for an arbitrary profile-finite solution**:
  `‖ρ‖_X ≤ 2·‖H‖_X`, not merely for the Neumann sum.

## What this does and does not close

**It moves `eq:main-density` from `not-formalized` to `proved`**: there is now a Lean theorem about
an arbitrary solution, where before there was none.

The one point that needed a human answer, and got one. Paper B's `thm:main` reads: "Let `H(t,k)` be
any forcing with `‖H‖_X < ∞` … and suppose that for every `k ≠ 0` the unnormalized spatial
coefficient `ρ̂(t,k)` solves the scalar Volterra equation. Then `‖ρ‖_X ≤ C‖H‖_X`" — placing **no
explicit hypothesis on `ρ`**, which is why B123 flags it as risky. The uniqueness argument needs `ρ`
profile-finite, so the question was whether that is a narrowing or a transcription of the paper's
intended class. **The author has confirmed the finite class was intended throughout and is how the
result will be consumed**, so the row is `proved` with the finiteness recorded as an explicit
hypothesis in its `divergence:`. Absent that confirmation this would have stayed `partial`.

**`eq:cor-L1` is untouched** and stays `not-formalized` on the `GaussianSummation` page. The same
transport would work — `l1_summation_K_VP`'s summand is an integral, so it needs an
`integral_congr_ae` per mode rather than `eLpNorm_congr_ae` — but it is a separate step and was not
taken here.

## Compatibility notes

- Imports `LandauDamping.Volterra.GaussianSummation`. **The abstract half of this module
  (`integrableOn_kernel_mul` … `eq_rhoNeumann_of_solves`) depends only on the
  `DensityDecayTransfer` chain and is stated for an arbitrary kernel `K`**; the import is for the
  `K_VP` capstone at the end, and the layering note in the module docstring records this.
- **No `alignment:` row for the uniqueness theorem itself.** B123 §B2 names the result exactly, but
  **no paper states it as a lemma**, so there is no label to cite and inventing one would be the
  defect the Stage-4 label cleanup removed. It is repo-side infrastructure, the same treatment
  `measurable_rhoNeumann` gets. What carries a row is its *consequence*.
- **`eq:main-density`'s row moved here from the `GaussianMain` page**, where it stood
  `not-formalized`. One label, one declaration, one page.
- **`0 ≤ t` is unused in `integrableOn_kernel_mul`** and is named `_ht` accordingly — the slice
  `(0,t]` already forces the ordering, since `τ ∈ (0,t]` gives `τ ≤ t`. This follows the convention
  `volterraOp_weighted_pointwise_le` already uses in this chain, and is the fifth instance in Phase 4
  of a hypothesis a proof does not consume (the first four are recorded in the staging plan's debt
  register). Retained because it documents the forward-time regime the consumers work in.
- **New content, not a port.** Unlike every other module in the Volterra chain, this one has no
  TestProject source: the uniqueness theorem does not exist there. Statements and proofs are written
  here.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`eq:cor-L1`'s arbitrary-solution version**, which would flip the last `not-formalized` row of
  the Volterra chain.
