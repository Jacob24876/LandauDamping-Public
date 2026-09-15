---
module_path: LandauDamping/Base/FieldTrace/Field.lean
import_path: LandauDamping.Base.FieldTrace.Field
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
alignment:
  - label: eq:P00A-pullback-field
    declaration: pullbackField
    status: proved
    divergence: the displayed identity is exact, the packet's z+tv being the Lean's
      z + t • v. What the identity inherits is the field's junk-tolerance, since
      field is a tsum that evaluates to 0 where the coefficient family is not
      summable; so the equation holds unconditionally but carries analytic meaning
      only where the L5 convergence bound applies, which is downstream in slice 8.
      The packet treats the series formally at this point too.
tags:
  - field-trace
  - electric-field
  - fourier-synthesis
  - pullback
  - free-transport
  - epsilon-regularizer
  - vlasov-poisson
  - d1-quarantine
  - landau-damping
---

# The field `E_ε[h]`, its pullback, and a minimal pointwise Fourier synthesis

Completes the P00A definition chain begun in `Base/FieldTrace/Defs.lean`:

    fieldCoeff ──(pointwise Fourier synthesis)──→ field ──(z + t•v)──→ pullbackField

Definitions and their `rfl` unfoldings only. **Convergence of the field series is not asserted
here** — `field` is a `tsum`, hence junk (`0`) where the coefficient family is not summable.
Absolute convergence is the `L5` deliverable, in slice 8.

Thirteen declarations: nine of pointwise Fourier synthesis (four definitions, three `rfl`
displays, two facts), four of field and pullback.

## Main definitions

- `mixedIntRealDot` — the pairing `k·x = ∑ᵢ kᵢ xᵢ`, an honest `Finset.sum`
  rather than an `inner`: `X d` carries the sup norm and has no inner-product structure.
- `fourierModeNormalization` — the factor `(2π)^{-d/2}`, written as
  `1/√((2π)^d)` so that nonnegativity is manifest.
- `fourierMode` — the character `e_k(x) = (2π)^{-d/2} e^{i k·x}` of the
  `2π`-periodic box. **Exponent `i k·x`, not `2πi k·x`** — see the convention section.
- `inverseFourierSeries` — the **pointwise** synthesis `∑'_k g(k) e_k(x)`.
  This is the object `AnalysisBase` deliberately does not provide.
- `field` — D8's `E_ε[h](t,x) = ∑_k Ê_ε[h](t,k) e^{ik·x}`, `ℂ^d`-valued, synthesized
  componentwise from `fieldCoeff`. A `tsum` per component.
- `pullbackField` — D9's free-transport pullback `𝓕_ε[h](t,z,v) = E_ε[h](t, z + t•v)`. **This is
  the object `𝒣_t = ∇_v - t∇_z` annihilates** (`L8`).

## Main theorems

- `fourierModeNormalization_eq_rpow` — **the convention pin.** `(2π)^{-d/2}` in real-power form,
  which is how P00A writes it. Stated as a theorem rather than left to prose because a
  normalization error here would produce bounds off by constants that still typecheck.
- `fourierModeNormalization_nonneg` — nonnegativity of the factor. **Relocated from
  `FieldBound`**, where the source keeps it `private`.
- `mixedIntRealDot_def`, `fourierMode_def`, `inverseFourierSeries_def` — the `rfl` displays.
- `field_apply` — `rfl`: the componentwise series `∑'_k Ê(t,k)ⱼ e_k(x)`.
- `pullbackField_apply` — `rfl`: evaluation at the characteristic point `z + t•v`.

## The Fourier fork, and how it was resolved

The staging plan §5 flags the source's `FourierModes` / `InverseFourierSeries` /
`PeriodicBoxOrthogonality` / `FourierModeCalculus` as "a reinvented periodic Fourier-series
layer duplicating Mathlib's `AddCircle`/`fourier`", obsolete by design, and instructs:
re-express consumers against the canonical `Cylinder` API, and **if that turns out genuinely
hard, raise it as a fork rather than quietly reintroducing the duplicate layer.** The Stage-5
recon raised it; it was signed off on 2026-07-30 and this module is the answer.

**Why re-expression is not available — a structural mismatch, not a naming one.**
`AnalysisBase`'s synthesis is an `L²` isometry (`Fcyl`, `(Fcyl d n).symm`) returning an element
of `CylinderL2`, i.e. an **a.e.-equivalence class**. The D8/D9 deliverables are `W^{N,∞}`
sup-norm bounds on `∂_x^β E_ε` at *points*, which an a.e.-class cannot support: `sup_x ‖·‖` is
not a function of the class. The canonical API therefore does not produce the object the packet
estimates, by the base's own design choice, and no amount of re-pointing changes that.

**What was ported, and what was refused.** Exactly the pointwise character and the `tsum`, plus
one nonnegativity fact and one traceability theorem — nine declarations. The 548 lines that
genuinely duplicate base Plancherel, `PeriodicBoxOrthogonality` (298) and `FourierModeCalculus`
(250), are **not** ported, and nothing in the `FieldTrace` block references them (checked by
reference across all four modules, not by name). **The prohibition still binds for those; it was
never about the character.**

**This module is therefore not a promotion candidate, and that is the point.** Unlike its
slice-1 sibling `Base/CoordSobolev.lean`, which is domain-agnostic and queued for promotion, a
pointwise periodic synthesis is content `AnalysisBase` has *deliberately declined* to have.
Promoting it would reintroduce upstream exactly what the plan calls obsolete. It stays here
permanently — as does `field`/`pullbackField`, which rest on `fieldCoeff` and are irreducibly
Vlasov–Poisson-specific.

## The normalization convention, pinned — and a blueprint correction

**`fourierMode k x = (2π)^{-d/2} · e^{i k·x}`: exponent `i k·x`, with no `2π`.**

The Stage-5 blueprint's §2 recommended `exp(2πi ∑ⱼ kⱼ xⱼ)`. **That was wrong, and it is
corrected here and in the blueprint.** `e^{2πi k·x}` is the **unit-box** character, with period
`1` in each coordinate; this repo's box is `2π`-periodic — `PeriodicBox.twoPiShift n i = 2π·nᵢ`,
and `PeriodicX2pi g` means `g (x + twoPiShift n) = g x`. The character with that period is
`e^{i k·x}`. Adopting the blueprint's spelling would have produced a family that is **not
periodic for this repo's box at all**, while still typechecking.

This is the risk the blueprint itself flagged third in §7 ("getting it inconsistent with
`fieldCoeff`'s `-i k` prefactor yields bounds off by constants that still typecheck"), so it is
recorded as a theorem and not only in prose. Consistency with `fieldCoeff` is the other half:
`∂_{x_j} e^{i k·x} = i kⱼ e^{i k·x}`, so `Ê = -i k Ŵ ρ̂` synthesizes to `E = -∇(W ∗ ρ)` with no
stray factor. Had the exponent carried a `2π` and the coefficient not, the two would disagree by
`(2π)^{|β|}` at each derivative order.

The `(2π)^{-d/2}` prefactor is the source's and is kept: `FieldBound` reads
`fourierModeNormalization` 43 times, so it is load-bearing there. Relative to the packet's bare
`e^{ik·x}` it is a single global factor, which P00A absorbs into `c_d` and the opaque field
constants `C_{ε,N,T,W}`; no estimate reads its value. A recorded representation choice, not a
hidden assumption.

## The label question, resolved by opening the labels

Two findings, both from reading the tex rather than the citations.

**`field` carries no row.** P00A's `eq:P00A-field-fourier` is the *coefficient* formula
`Ê = -ikŴρ̂` for `k ≠ 0` together with the stipulation `Ê(t,0) = 0` — nothing more. The field
series `E(t,x) = ∑_k Ê(t,k)e^{ik·x}` follows it in an **unlabelled display**. So
`eq:P00A-field-fourier` belongs to `fieldCoeff` and stays on the `Base/FieldTrace/Defs` page;
there is no label for `field`, and inventing one would be the defect the Stage-4 cleanup
removed.

**`eq:P00A-pullback-field` was missing from the blueprint's §5 label table.** The table
accounted for 23 of the packet's 24 labels and omitted this one, which is exactly a slice-1
declaration — the blueprint records slice 1 as carrying no labels, and that was wrong. Found by
enumerating `\label{` in the packet rather than trusting the table; corrected in the blueprint.

## Downstream users

None yet — slice 1 is the gate. `FieldBound` (slices 7–8) consumes `field`, `field_apply`,
`fourierMode`, `fourierModeNormalization` and `mixedIntRealDot`; `PullbackField` (slice 9)
consumes `pullbackField` and `pullbackField_apply`. Each will `open PeriodicSynthesis`.

## Compatibility notes

- Imports `Mathlib`, `AnalysisBase.Geometry.PeriodicBox` and
  `LandauDamping.Base.FieldTrace.Defs`.
- **Two namespaces in one file, deliberately.** The synthesis sits in `PeriodicSynthesis` and the
  packet objects in `FieldTrace`. Calling the character `FieldTrace.fourierMode` would misname a
  general periodic-box object; splitting it into a third module would separate a 7-declaration
  layer from its only consumer.
- **`mixedIntRealDot` is written through `PeriodicBox.latticeVecToX`**, the base's canonical
  `ℤ^d → X d` cast, rather than an inline `(k i : ℝ)`. The same term, so `mixedIntRealDot_def`
  states the source's spelling and holds by `rfl`.
- **No `inner`.** `X d` carries the sup norm and has no inner-product structure, so the pairing
  is a plain `Finset.sum`, exactly as in the source. `Q-LA-7` makes the same point for the mixed
  bracket.
- **`Base/FieldTrace/Defs.lean`'s docstring is stale on one point** and has been amended: it says
  `field` is "deliberately not migrated" pending re-expression against the `Cylinder` API. The
  deferral is now discharged, and by the opposite route — the sign-off rejected re-expression as
  structurally unavailable.
- **`fourierModeNormalization_nonneg` moved here from `FieldBound`**, where the source keeps it
  `private` while reading it eight times. It is a one-line fact about a definition in this
  module, so slice 7 will not re-derive it.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/Defs.lean` lines 242–271,
  `PDE/HarmonicAnalysis/FourierModes.lean` lines 16–22 and 88–107, and
  `PDE/HarmonicAnalysis/InverseFourierSeries.lean` lines 19–23, all at TestProject tag
  `phase4-reference` (`d806e17`) — byte-identical to `phase4-volterra-split` (`adf5841`).
  Statements verbatim modulo the `latticeVecToX` re-pointing.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Periodicity is not ported** — `fourierMode_periodic` and
  `inverseFourierSeries_periodic_of_summable_norm`, with the four `mixedIntRealDot`/`complex_exp`
  lemmas they need, about 55 lines. Nothing in the `FieldTrace` block references `PeriodicX2pi`;
  it appears only in prose. Note that `CoordSobolev.supSobolevNorm`'s design rests on the
  sup-over-`ℝ^d`-equals-sup-over-`𝕋^d` reduction being *provable*, which is true and is where
  these would be needed — so **if slice 8's `Assembly` wants it, pull `fourierMode_periodic` from
  TestProject `FourierModes.lean:108` and its dependencies from lines 18–56.** Recorded here
  rather than ported speculatively.
- **`fourierMode_conj_apply` and `fourierMode_mul_apply` are not ported** — the
  multiplicative/conjugation algebra of the character, used only by the orthogonality half,
  which is refused.
- **`L5` convergence is not here.** Until slice 8, `field` is a formal series and every statement
  about it is junk-tolerant rather than false.
- **Not a promotion candidate** — this module is meant to stay under `Base/`.
