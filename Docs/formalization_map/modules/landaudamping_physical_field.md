---
module_path: LandauDamping/Physical/Field.lean
import_path: LandauDamping.Physical.Field
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
alignment:
  - label: thm:MV
    declaration: physFieldOfDensity
    status: partial
    divergence: the electric field is realized as the lattice synthesis of the coefficient product `-i k_j What(k) rhohat(k)`, with `rhohat` the mass-one coefficient `Limit.massOneCoeff` -- the convolution theorem taken as the DEFINITION of `grad W * (rho - n0)` -- whereas `cleanLD.tex:97` displays the real-space convolution itself; the two agree wherever the real-space integral converges (`torusConv_gradW_eq_physFieldOfDensity`), and the Fourier realization is well defined under the source's own `|What(k)| <= C_w |k|^{-2}` (line 109) while the real-space one is not, since that decay leaves `grad W` in `H^s` only for `s < 1 - d/2`, hence not a function for `d >= 2` (GATE U2-c).
  - label: thm:MV
    declaration: torusConv_gradW_eq_physFieldOfDensity
    status: partial
    divergence: GATE U2-c's fidelity anchor is NARROWER than the source in exactly one way -- it identifies the defined field with the source's literal real-space convolution `grad W * (rho - n0)` only on the subclass of kernels that are continuous and `2pi`-periodic, which `cleanLD.tex`'s decay hypothesis `|What(k)| <= C_w |k|^{-2}` does not supply for `d >= 2`, so on the source's full kernel class the anchor is silent and the Fourier realization is the definition. Separately, and NOT a narrowing, the anchor derives the symbol dictionary `W k = -(2 pi)^d What(k)`: multiplication by a fixed nonzero real is a bijection of the source's hypothesis class (decay with a free constant, average zero, conjugate symmetry all transport), so quantifying the public theorem over `W` excludes no kernel.
  - label: thm:MV
    declaration: torusConv_gradW_eq_physicalField
    status: partial
    divergence: the real-space spelling of the same bridge, retained but NOT on the public path after GATE U2-c; it requires `Continuous gradW` and `PeriodicX2pi gradW`, which the source's kernel hypothesis does not supply for `d >= 2`, and the symbol relating `gradW` to this repository's `W` carries the derived sign `-(i k_j W k)`, so `W k` is minus the box coefficient of the source's kernel.
tags:
  - harmonic-analysis
  - fourier
  - convolution
  - physical-side
  - uniqueness
  - normalization
  - sign-convention
---

# The competitor's electric field as a torus convolution

## Main definitions

- `physFieldOfDensity` — **the field clause's object after GATE U2-c**: the lattice synthesis of
  the coefficient product `−i k_j Ŵ(k)·ρ̂(k)`, i.e. the convolution theorem taken as the definition
  of `∇W ∗ ρ`. Needs no hypothesis on `∇W` as a physical-space function.
- `torusConv` — the torus convolution on the source box,
  `torusConv Kern u x = ∫_{Q_d} Kern (x − y) · u y dy`. This is the literal `∇W ∗ (ρ − n₀)` of
  `cleanLD.tex`'s own display, and GATE U2-a fixes the public uniqueness clause to use it rather
  than the Fourier-symbol operator. No analogue existed in either repo (re-checked against
  `AnalysisBase` before declaring).

## Main theorems

- `physFieldOfDensity_def` — the defining series.
- `physFieldOfDensity_eq_physicalField` — **unconditional** bridge to the repository's
  coefficient-space field: given only that the density's **mass-one** coefficients are the
  coefficient field's free-transport trace, the two agree term by term. No summability, no
  continuity, no regularity of `∇W`.
- `physFieldOfDensity_eq_physicalField_of_ne` — the same with the coefficient identification asked
  **only off the zero mode**. The field symbol carries the factor `k_j`, so the zero mode's term
  vanishes in both series and the hypothesis is never read there. This is the form a physical
  competitor meets: its density differs from the profile's velocity integral by the constant
  `∫f⁰ − n₀`, which lives on the zero mode alone.
- `torusConv_gradW_eq_physFieldOfDensity` — **GATE U2-c's fidelity anchor**: on a kernel regular
  enough for the real-space convolution to exist (continuous, `2π`-periodic), the *defined* field
  **is** `∇W ∗ (ρ − n₀)`. The symbol dictionary it derives is `(2π)^d·c_k(∂_j W_kernel) = −i k_j W k`,
  i.e. `W k = −(2π)^d Ŵ(k)`; since that substitution is a bijection of the source's hypothesis
  class (decay with a free constant, conjugate symmetry, average zero), stating the public theorem
  at `W` excludes no kernel. Derived from `torusConv_gradW_eq_physicalField` at the coefficient
  field `b k _ = boxCoeff (ρ − n₀) k` and `t = 0`, which is why it costs ~40 lines rather than a
  second inversion argument.

- The box's integrability, the reflected-translation invariance of its integral, the lattice
  character's algebra and `setIntegral_mul_latticeChar_neg` now live in
  `LandauDamping/Physical/BoxTranslation.lean`, split out under `HYG-R10-physical-consolidation`
  item (4) before this file crossed the size cap. They have no convolution content.
- `torusConv_def`, `periodicX2pi_torusConv` — the defining identity, and the fact that the
  convolution inherits the kernel's periodicity with no hypothesis on `u` and no measure theory.
- `torusConv_latticeChar` — **the engine.** A pure character is an eigenfunction of the
  convolution:
  `torusConv Kern (latticeChar l) x = (2π)^d · ν_d · boxCoeff Kern l · latticeChar l x`.
  Blueprint item 19.13a's working form, and what item 19.14 actually consumes.
- `boxCoeff_torusConv` — **the convolution theorem** (blueprint item 19.13b):
  `boxCoeff (Kern ∗ u) k = (2π)^d · ν_d · boxCoeff Kern k · boxCoeff u k`. Fubini on `Q_d × Q_d`
  (legitimate: bounded kernel, finite box, `u` integrable on the box) followed by the translation
  identity.
- `torusConv_gradW_eq_physicalField` — **the bridge** (blueprint item 19.14): the physical torus
  convolution `∇W ∗ (ρ − n₀)` *is* `Limit.physicalField`, provided the kernel's box coefficients
  are the field symbol `−i k_j Ŵ(k)`.

## Mathematical role

`Limit.physicalField` is this repository's electric field, spelled in coefficient space as a
lattice series `∑_k (−i k_j Ŵ(k) b(k, tk)) e^{ik·x}`. `cleanLD.tex` spells the same object in
physical space, as `E = ∇W ∗ (ρ − n₀)`. GATE U2-a decided the public uniqueness clause uses the
physical spelling, so the clause cannot be stated at all until the convolution exists and has been
identified with the coefficient-space field. This module is exactly that, and nothing else: the
convolution, the character algebra and box-translation facts it rests on, the convolution theorem,
and the bridge.

**The constant `(2π)^d ν_d` is derived, not chosen, and it is cross-checked.** In the mass-one
coefficient `c_k(f) := (2π)^{-d} ∫_{Q_d} f e^{-i⟪k,·⟫}` the convolution theorem is the textbook
`c_k(Kern ∗ u) = (2π)^d c_k(Kern) c_k(u)`; `boxCoeff = ν_d⁻¹ c_k` turns that into the displayed
`(2π)^d ν_d`. `torusConv_latticeChar` produces the same constant by a *different* route (a
pointwise substitution rather than Fubini), and the two agree — which is the check blueprint risk
R3 asks for. In `torusConv_gradW_eq_physicalField` the normalizations cancel **exactly**:
`ν_d² (2π)^d = 1` on the nose, since `ν_d = 1/√((2π)^d)`. No compensating factor is inserted
anywhere in the file.

## The sign finding: the blueprint's stated sign was wrong, and the repair is in the hypothesis

`_formalization/r10_physical_uniqueness.blueprint.md` item 19.14 states the kernel hypothesis as
`boxCoeff (gradW j) k = Complex.I * (k j) * W k`. **That sign is the opposite of what the landed
`Limit.bareFieldCoeff` forces.** The blueprint's own risk R4 and Conventions 4 say the repair goes
into the symbol stated in the hypothesis — never into a compensating sign downstream — so
`torusConv_gradW_eq_physicalField` carries

```
hgradW : ∀ k, boxCoeff gradW k = -(Complex.I * ((k j : ℝ) : ℂ) * W k)
```

The derivation (re-run independently while writing this module, in the `c_k` normalization):

- `physicalField W b t · j = ∑_k (−i k_j Ŵ(k) · bareTrace b t k) e^{i⟪k,·⟫}`, so
  `c_k(physicalField) = −i k_j Ŵ(k) · bareTrace b t k`;
- `c_k(torusConv Kern u) = (2π)^d c_k(Kern) c_k(u)` (`boxCoeff_torusConv`);
- `hrho` gives `c_k(ρ − n₀) = ν_d · bareTrace b t k`;
- matching, and using `(2π)^d ν_d = ν_d⁻¹`, gives `c_k(gradW) = −i k_j Ŵ(k) · ν_d`, i.e.
  `boxCoeff gradW k = −i k_j Ŵ(k)`.

**Equivalently: the repo's abstract symbol `W k` is *minus* the box coefficient of the interaction
kernel**, `boxCoeff W_kernel k = −W k`. A reader comparing with the source's `E = ∇W ∗ (ρ − n₀)`
must be told where the sign lives, and it lives there. This is the same convention already pinned
one layer down by `Limit.texFieldCoeff_neg` (`PhysicalPDE/Density.lean`), which says
`texFieldCoeff (fun k => −Ŵ(k)) = bareFieldCoeff W`; the present module carries it through a
genuine physical convolution rather than through a symbol. Both the module docstring and this page
record it, and the blueprint's item 19.14 should be corrected to match — flagged, not edited here.

## The mode normalization on the field leg, and where it goes

`MATH-R10-competitor-field-mode-normalization` recorded that the `ν_d = (2π)^{-d/2}` in the field
leg was **unplaced**: `physFieldOfDensity` synthesized `boxCoeff`-scale coefficients while
`Limit.physicalField` synthesizes `bareTrace`-scale ones, so
`physFieldOfDensity_eq_physicalField`'s hypothesis could not be met at the competitor's own
density together with the coefficient convention `MATH-R10-competitor-coefficient-convention`
pins (`b = ν_d·physCoeff`). The entry left open *which* of the two readings of the kernel
hypothesis the source intends.

**It is not a fidelity choice; it is forced, and the defect was on the definition's side.** Both
`Limit.physicalDensity b t = ∑_k bareTrace b t k · latticeChar k` and `physFieldOfDensity` are
syntheses against the **unnormalized** character, and the coefficient a synthesis against
`latticeChar` reads off is the mass-one one, not `boxCoeff`. So `bareTrace b t k` *is* the
mass-one coefficient of the density that `b` represents, `physFieldOfDensity` must be stated at
`Limit.massOneCoeff`, and the bridge's hypothesis then says exactly "`ρ` has the same Fourier
coefficients as the coefficient field's own density" — which the competitor meets by blueprint
item 19.15 plus `Limit.physCompetitorFamily_zero`. The definition of `physFieldOfDensity` was
changed accordingly (its docstring already claimed `ρ̂(k)`, so the change makes the declaration
agree with its own stated meaning); no theorem's *statement* elsewhere moved, `Limit.boxCoeff`,
`Limit.physCoeff` and `Limit.physCompetitorFamily` are untouched, and
`Limit.PhysicalCompetitor.hpde` reads verbatim as before.

Redoing the A1 match with the corrected `hrho` moves the `ν_d` onto the kernel, which is the
second reading the register entry named: `boxCoeff gradW k = ν_d·(−i k_j Ŵ(k))`, equivalently
`(2π)^d·c_k(gradW) = −i k_j Ŵ(k)`. That is `torusConv_gradW_eq_physFieldOfDensity`'s hypothesis,
and it is the one under which the real-space convolution and the defined field agree. A1's sign
and its `(2π)^d ν_d² = 1` cancellation are untouched by any of this.

## Interval and regime

Every dimension `d`. No `hd : 1 ≤ d` is needed anywhere: at `d = 0` the box is a point of measure
`1` and every statement is a triviality that still holds. The kernel hypotheses are uniformly
`Continuous` + `PeriodicBox.PeriodicX2pi` (on the `2π`-cover this is continuity on the torus), and
the box has finite measure `(2π)^d`, so every integrand in the file is bounded on a finite measure
space and integrability is never an extra assumption. `torusConv` is a Bochner integral, hence
junk (`0`) where its integrand is not integrable, and `physicalField` is a `tsum`, hence junk off
summability — the bridge's `hsum` is what rules the second junk branch out. No decay, smallness,
Gevrey or `ε`-uniformity hypothesis appears anywhere.

## Downstream users

Layer C0 of `_formalization/r10_physical_uniqueness.blueprint.md`. `torusConv` is the field
spelling in the competitor's classical-solution predicate (blueprint items 19.28, 19.26/19.27's
`heqn`, and the public clause 20.x), and `torusConv_gradW_eq_physicalField` is the single step that
turns that physical clause into the coefficient-level `Limit.physicalField` the landed uniqueness
theorem is stated against. `boxCoeff_torusConv` is not consumed by the bridge — the bridge inverts
`ρ − n₀` rather than the convolution, which is much cheaper — but it is the named result of the
layer and it is what certifies the constant.

## Compatibility notes

- The file imports `AnalysisBase.Geometry.PeriodicBoxTranslation` directly. Nothing in
  `LandauDamping` imported it before; `setIntegral_sourceBox_sub_eq_of_periodic` and
  `setIntegral_sourceBox_sub_shift_eq_of_periodic` are the first consumers of the box-translation
  layer in this repo, and they use it as it stands — no new `AnalysisBase` declaration was needed.
- `Limit.boxCoeff`'s integrand is spelled `Complex.exp (-(I * (∑ i, (k i : ℝ) * x i : ℝ)))` and
  `Limit.latticeChar` is `Complex.exp (I * (mixedIntRealDot k z : ℝ))`. `latticeChar_neg_eq` is the
  single lemma that identifies `latticeChar (-k)` with the former, and everything in this file
  reaches `boxCoeff` through it plus `setIntegral_mul_latticeChar_neg`. Do not re-derive the
  pairing inline.
- `bareFieldCoeff` writes the mode index as `((k j : ℤ) : ℂ)` while `boxCoeff`'s integrand writes
  `(((k j : ℤ) : ℝ) : ℂ)`. The two are equal but not syntactically so; `torusConv_gradW_eq_physicalField`
  bridges them with an explicit cast rewrite rather than by `push_cast`ing the whole goal (which
  splits `((2π)^d : ℝ) : ℂ)` into `π^d · 2^d` and then blocks the `ν_d² (2π)^d = 1` cancellation).
- The character-algebra lemmas (`periodicX2pi_latticeChar`, `latticeChar_add_right`,
  `latticeChar_zero`, `latticeChar_mul_neg`, `latticeChar_neg_eq`) are facts about
  `Limit.latticeChar` and would sit equally well beside it in
  `Limit/EpsilonLimit/PhysicalPDE/Modulation.lean`. They are here because this packet's scope was a
  single new file; see the deferred task below.

## Deferred tasks

- **The character-algebra block belongs next to `latticeChar`.** `periodicX2pi_latticeChar`,
  `latticeChar_add_right`, `latticeChar_zero`, `latticeChar_mul_neg` and `latticeChar_neg_eq` are
  general facts about `Limit.latticeChar` with no convolution content, and `Modulation.lean` is
  where `latticeChar_add` (the mode-side twin of `latticeChar_add_right`) already lives. They were
  landed here because the slice was authorized to touch one file; moving them is a mechanical
  relocation with no proof change, and should happen the next time `Modulation.lean` is edited.
- **The split is done.** This file reached 975 lines — past AGENTS.md's cap, and past the point
  `HYG-R10-physical-consolidation` item (4) said to split at — and the box/character block moved to
  `LandauDamping/Physical/BoxTranslation.lean`. It is now 728 lines and the new file is 303, with
  no proof changed. What remains here is the convolution, the defined field and the three bridges.
  The character-algebra sub-block still wants to travel further, to `PhysicalPDE/Modulation.lean`
  beside `Limit.latticeChar_add`; that is recorded on the new file's page.
- The blueprint's item 19.14 still states `hgradW` with the wrong sign. Correcting the blueprint
  text is flagged, not done here — same status as the source edits locked decisions 10–13 left
  outstanding.
