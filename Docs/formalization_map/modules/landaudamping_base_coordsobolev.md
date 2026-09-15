---
module_path: LandauDamping/Base/CoordSobolev.lean
import_path: LandauDamping.Base.CoordSobolev
namespace: CoordSobolev
dependency_layer: FunctionSpaces
status: production
tags:
  - coordinate-derivative
  - multi-index
  - sobolev-norm
  - sup-norm
  - phase-space
  - shifted-derivative
  - free-transport
  - d1-promotion-candidate
---

# Coordinate derivatives and Sobolev/sup norms on `X d`

The **D11** norm layer of the P00A field-trace packet, the coordinate calculus all three norms
are built from, and the **D10** free-transport shifted derivative that shares its convention.
Twenty-three declarations, arriving with Phase 4 Stage 5 slice 1 as the promotion-eligible half
of the `FieldTrace/Defs` remainder.

    coordDerivX → iteratedCoordDerivX → iteratedPhaseDeriv
                       ↓                       ↓
         etaSobolevNorm, supSobolevNorm    phaseSupSobolevNorm
                       ↓
         shiftedVelocityDeriv → shiftedDivergence

Definitions plus one `∂^0 = id` computation and the two `≤ iSup` projections. **No estimates:**
the comparison `phaseSupSobolevNorm ≤ max(1,T^N) • supSobolevNorm` and the finiteness of either
norm are downstream.

## Main definitions

- `coordDerivX` — the partial derivative `∂_{x_j} f = D f · e_j` along
  `Geometry.coordinateDirection j`. Total: `fderiv` is junk (`0`) where `f` is not
  differentiable, so differentiability is a separate hypothesis wherever it matters.
- `iteratedCoordDerivX` — the multi-index derivative `∂_x^α f`, folding `coordDerivX j` `α j`
  times over `List.finRange d`. The fold order is a **fixed spelling choice**; that it does not
  matter for smooth `f` is Clairaut, proved downstream.
- `iteratedPhaseDeriv` — the mixed phase-space derivative `∂_z^α ∂_v^β g`, velocity slot first.
  The order is definitional here; commutation is downstream.
- `etaSobolevNormSq` — the order-`q` `L²` Sobolev norm-squared
  `∑_{|α|≤q} ∫ ‖∂^α g‖²`, in **physical (derivative) form**.
- `etaSobolevNorm` — its square root.
- `supSobolevNorm` — `W^{N,∞}_x`: `max_{|β|≤N} sup_x ‖∂_x^β f(x)‖`, an `ℝ≥0∞`-valued `iSup`
  over the whole coordinate space.
- `phaseSupSobolevNorm` — `W^{N,∞}_{z,v}`: `max_{|α|+|β|≤N} sup_{(z,v)} ‖∂_z^α∂_v^β g(z,v)‖`.
  The constraint **couples** the two multi-indices, so this is not a product of two
  `supSobolevNorm`s.
- `shiftedVelocityDeriv` — D10's `𝒣_t = ∇_v - t∇_z`, componentwise.
- `shiftedDivergence` — the induced `𝒣_t · G = ∑_j (𝒣_t Gⱼ)ⱼ` on `ℂ^d`-valued fields. **This is
  the surface the `L8` divergence-free deliverable is stated on.**

## Main theorems

- `coordDerivX_def` — the `rfl` display, in the source's `Pi.single j 1` spelling.
- `iteratedCoordDerivX_def` — the `rfl` display of the fold.
- `iteratedCoordDerivX_zero` — `∂_x^0 f = f`. Unconditional: no differentiability needed,
  because no derivative is taken.
- `iteratedPhaseDeriv_def` — the `rfl` display.
- `etaSobolevNormSq_def` — the `rfl` display.
- `etaSobolevNormSq_nonneg` — nonnegativity, **which holds for the junk value too**: each
  integrand is a square, and a Bochner integral of a nonnegative function is nonnegative
  whether or not it is integrable.
- `etaSobolevNorm_def`, `etaSobolevNorm_nonneg` — display and `Real.sqrt_nonneg`.
- `supSobolevNorm_def` — the `rfl` display of the nested `iSup`.
- `le_supSobolevNorm` — the projection `‖∂_x^β f(x)‖ ≤ ‖f‖_{W^{N,∞}}` for `|β| ≤ N`. **The only
  fact consumers need**; nothing downstream unfolds the `iSup`.
- `phaseSupSobolevNorm_def` — the `rfl` display.
- `le_phaseSupSobolevNorm` — the corresponding projection, likewise the only fact consumed.
- `shiftedVelocityDeriv_def` — the `rfl` display in the source's two-`fderiv` spelling.
- `shiftedDivergence_def` — the `rfl` display of the sum.

## Mathematical role

Two things, and they are separable.

**The norms are the statement vocabulary of the field bounds.** `eq:P00A-field-WNinf-x` reads
`sup_t ‖E_ε[h](t)‖_{W^{N,∞}_x} ≤ C‖h‖_{L²}`, so `supSobolevNorm` is what the P00A capstone is
*about*; `phaseSupSobolevNorm` is the same for the pullback, and `etaSobolevNorm` is the
per-fiber norm the sup-embedding consumes.

**`ℝ≥0∞` for the two sup norms is the design point (`Q-LA-6`), not a convenience.** Both are
`iSup`s over the *whole unbounded* space, so they are always defined and finiteness is the
proposition `· < ⊤` rather than a hypothesis baked into the definition. For a periodic field
the supremum over `ℝ^d` coincides with the supremum over `𝕋^d`, and the pullback's supremum
over unbounded `(z,v)` reduces to it through `∂_z^α∂_v^β 𝓕 = t^{|β|}(∂_x^{α+β}E)(z+t•v)` — so
"sup over unbounded `v` reduces to sup over `𝕋^d`" is a *provable* monotonicity-plus-periodicity
statement, with **no compact `v`-support assumed anywhere**. That is why the definition can
afford to be total.

`shiftedDivergence` is the operator that annihilates free-transport pullbacks. It is here
rather than with `pullbackField` because it is built from `coordDerivX` and mentions no field.

## Why it lives under `Base/` — and why it should not stay there

**A D1 promotion candidate, and a clean one.** Every declaration mentions only `X d`,
`Geometry.coordinateDirection`, `MultiIndex.multiIndexLeDeg` and Mathlib. No `LDParameters`, no
echo, no Vlasov–Poisson, no ε-regularizer, no lattice. This is coordinate calculus on
`Fin d → ℝ` plus three norms built from it, and it would read identically in any PDE
development.

The Phase-4 staging plan §5 lists "`Defs`'s coordinate-derivative and Sobolev-norm scaffolding"
as a promotion candidate. **This module is that scaffolding, separated out so the claim is
checkable rather than aspirational** — the Stage-5 blueprint split the `Defs` remainder along
the promotion verdict precisely to force the question, and the promotion-eligible half turned
out to be 23 of the 27 declarations.

**Promotion is batched, decided at the Stage-5 gate.** It moves to `AnalysisBase` together with
`Base/MultiIndex.lean` and `Base/CountableMinkowskiL2.lean` in **one** cross-repository round
trip, not three. Until then it lives here, written to the promotion standard so that the move
is mechanical.

Contrast its slice-1 sibling `Base/FieldTrace/Field.lean`, which is **deliberately not**
promotable: its pointwise Fourier synthesis is content `AnalysisBase` has declined to have.

## Checked, and *not* base coverage

`AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.EtaDeriv` declares an `etaSobolevSq`,
whose name invites the conclusion that `etaSobolevNormSq` is already covered. **It is a
different object.** The base's is
`∑_{N ≤ m} ∑_{|j| = N} ∑'_k ∫ ‖∂_η^j a(k,η)‖²` — summed over the **lattice**, indexed by
derivative **words** `Fin N → Fin n`, and taking **Schwartz-valued** coefficient families;
this module's is a single-fibre, multi-index-indexed norm of one `g : X d → ℂ`.

Recorded because this is the **third near-miss of Phase 4**, after `etaFreqSq` (no base
definition at all) and `weightedMixedCoeffSquare` (base equivalent across a currying seam).
The discipline that catches them is to open the candidate, not to match its name. Likewise
checked and absent from `AnalysisBase` under a `def` grep: `iteratedCoordDerivX`,
`iteratedPhaseDeriv`, `supSobolevNorm`.

## Downstream users

None yet — slice 1 is the gate. Consumers arrive in slices 3–9: `FiberSobolev`'s sup-embedding
(`etaSobolevNorm`), `FieldBound`'s `W^{N,∞}_x` assembly (`iteratedCoordDerivX`,
`supSobolevNorm`), and `PullbackField`'s chain rule and divergence-free lemma
(`iteratedPhaseDeriv`, `phaseSupSobolevNorm`, `shiftedDivergence`). Each will `open
CoordSobolev`.

## Compatibility notes

- Imports `Mathlib`, `AnalysisBase.Geometry.Euclidean` and `LandauDamping.Base.MultiIndex`.
  Nothing else from this repo — which is the strongest available evidence for the promotion
  claim.
- **Two deviations from the Stage-5 blueprint, both deliberate.** It named this module
  `Base/FieldTrace/Derivatives.lean` in namespace `FieldTrace`. Filing a module that mentions
  no field-trace object *under* `Base/FieldTrace/` would contradict the promotion verdict the
  split exists to express, so it sits at `Base/CoordSobolev.lean` beside `Base/MultiIndex.lean`;
  and the namespace is `CoordSobolev`, because keeping domain-agnostic coordinate calculus
  behind a field-trace name is exactly what hides reusable content. Same call `multiIndexLeDeg`
  got in Stage 4 and the countable-`L²` toolkit got in Stage 3 slice 2. Cost: one `open` line
  per downstream module.
- **`X d` needed no re-typing.** `AnalysisBase.Geometry.X d` *is* the source's
  `PDEGeometry.X d` on the nose — `Fin d → ℝ` with the **sup (Pi) norm**, not the Euclidean
  norm. This is the one part of the `FieldTrace` block where the blueprint's flagged
  `X d`/`EuclideanSpace` seam does not arise; that risk is downstream, in `FiberSobolev`.
- **The coordinate direction is re-pointed at `Geometry.coordinateDirection`**, not an inline
  `Pi.single j 1`. The same term by definition, so every `_def` lemma states the source's
  spelling verbatim and still holds by `rfl`. Re-pointing buys `norm_coordinateDirection`
  (`‖e j‖ = 1` for the sup norm, an *equality*), which the downstream chain-rule bounds want.
- **`shiftedVelocityDeriv` is defined through `coordDerivX`** rather than with two inline
  `fderiv`s as in the source. Definitionally equal, so `shiftedVelocityDeriv_def` records the
  source's spelling and is still `rfl`; the gain is that every derivative in the module goes
  through one convention, which is the property a reader has to check.
- **D10 is placed after D11**, inverting the source's order, so that `coordDerivX` precedes its
  use. No other reordering.
- **No `alignment:` rows, and no `source:`.** D10 (`𝒣_t = ∇_v - t∇_z`) and all three D11 norms
  appear in P00A **only in unlabelled displays** — the norms are *used* inside
  `eq:P00A-field-WNinf-x` and its relatives via the `‖·‖_{W^{N,∞}}` notation, but nothing
  defines them under a label. There is therefore no label to cite, and inventing one would be
  the defect the Stage-4 label cleanup removed. Same treatment as `MultiIndex` and
  `CountableMinkowskiL2`. Resolved by opening each label, not by reading the citation.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/Defs.lean` lines 273–303 (D10) and
  346–390, 406–478 (D11) at TestProject tag `phase4-reference` (`d806e17`) — byte-identical to
  `phase4-volterra-split` (`adf5841`), which Stage 4 cited for the same file. Statements
  verbatim modulo the `coordinateDirection` re-pointing; proofs unchanged.

## Finite smoothness orders (2026-09-06)

- `CoordSobolev.contDiff_of_natLe` — monotonicity of `ContDiff` in a natural-number order, with
  the comparison stated in `ℕ` so call sites discharge it by `omega`.
- `CoordSobolev.contDiff_nat_of_infty` — a `C^∞` function is `C^n` for every natural `n`. The
  bridge every regularized (`ε > 0`) producer of a finite-order regularity bundle crosses.

Both were added when item (a) of `MATH-R9-limit-class-membership` finitized
`FieldTrace.S3RegX`/`S3RegE`; the whole coordinate-derivative calculus downstream compares its
orders in `ℕ` through them. Promotion candidate: `PROM-R9-finite-order-coord-calculus`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Queued for D1 promotion to `AnalysisBase`**, batched with `Base/MultiIndex.lean` and
  `Base/CountableMinkowskiL2.lean`. Nothing blocks it but the batch and the target namespace.
- **The Clairaut commutation of `iteratedCoordDerivX`'s fold order is not here** — it arrives in
  slice 9 (`PullbackField/ChainRule`). Until then the fold order is part of the definition, and
  any lemma that needs order-independence must say so.
