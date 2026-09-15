---
module_path: LandauDamping/Base/GevreySymbol/Split.lean
import_path: LandauDamping.Base.GevreySymbol.Split
namespace: CylinderFourier
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-bracket
    declaration: le_mixedBracket_onLine
    status: partial
    divergence: clause (vi) only, and proved **without** the source's hypothesis `tau >= 0` and
      without routing through clause (v) - the middle step goes through `|tau|` and the squared
      comparison is direct, so both are unnecessary and both are dropped, which strengthens the
      statement rather than weakening it. Clauses (i)-(v) of the same lemma are all already
      formalized elsewhere in the two repositories and none is restated here; see the
      compatibility notes.
tags:
  - landau-damping
  - p11
  - mixed-bracket
  - kinetic-line
  - promotion-candidate
---

# On-line mixed-bracket lower bounds (P11 item 3)

## Main theorems
- `le_mixedBracket_onLine` — **`lem:P11-bracket`(vi)**: `τ ≤ ⟨ℓ, τℓ⟩` for every `ℓ ≠ 0` and every
  real `τ`; the leg `lem:P11-prefactor` spends, and the reason that lemma needs `ℓ ≠ 0`. Direct
  from `⟨ℓ,τℓ⟩² = 1 + (1+τ²)|ℓ|² ≥ 2 + τ² > τ²` and `τ ≤ |τ|`.
- `mixedBracket_zero_left` — `⟨0, w⟩ = ⟨w⟩`: at the zero mode the mixed bracket **is** the
  Japanese bracket of the velocity frequency. This is the identification `lem:P11-Jsup` runs on,
  since the weight-splitting rule is applied there at the split `Y = (0, η−ξ)` and its bracket
  must be recognized as `⟨η−ξ⟩` before `lem:P11-heat` can be quoted.
- `latticeBracket_le_mixedBracket_onLine` — `⟨ℓ⟩ ≤ ⟨ℓ, τℓ⟩`, with no nonvanishing hypothesis
  (at `ℓ = 0` both sides are `1`); the form the `ℓ`-summation of `lem:P11-lsum` needs, stated at
  `latticeBracket` because that is the weight
  `weighted_l1_le_latticeBracketConst_mul_l2` (P05 atom (c)) is stated at.

## Mathematical role
The one genuinely new clause of `lem:P11-bracket`, plus the two bracket identifications its
consumers need. Along the kinetic line `η = τℓ` the mixed bracket dominates the time variable, and
that single fact is what converts a polynomial weight in the mode variable into decay in time.

## Compatibility notes
**Five of the six clauses of `lem:P11-bracket` were already formalized, and two of the five were
missing from the blueprint's own already-formalized table.** A `Grep` before writing each
declaration found:

| clause | declaration |
|---|---|
| (i) `⟨X+Y⟩ ≤ ⟨X⟩+⟨Y⟩` | `CylinderFourier.mixedBracket_add_le` (AnalysisBase) |
| (ii) Peetre `⟨X+Y⟩ ≤ √2⟨X⟩⟨Y⟩` | `CylinderFourier.mixedBracket_peetre` (AnalysisBase) |
| (iii) `⟨X+Y⟩^p ≤ ⟨X⟩^p + ⟨Y⟩^p`, `0 ≤ p ≤ 1` | `LandauDamping.mixedBracket_rpow_add_le` (P03 M006(i)) |
| (iv) `k ≠ 0 ⇒ \|k\| ≥ 1` | `CylinderFourier.one_le_latticeNorm` (AnalysisBase) |
| (v) `⟨t⟩ ≤ ⟨k, tk⟩`, `k ≠ 0` | `CylinderFourier.jbr_le_mixedBracket_onLine` (P08, `Gevrey/Nonlinear/Regions.lean`) |

Clause (iii) is landed with the *weaker* hypothesis `0 ≤ s` in place of the blueprint's `0 < p`;
clause (v) is landed with the **identical** statement, so `Gevrey/Density/Initial.lean` imports
`Regions.lean` for it rather than this file restating it. The algebraic handle
`⟨k,tk⟩² = 1 + (1+t²)|k|²` is likewise not declared here — it is
`CylinderFourier.mixedBracket_onLine_sq` in
`AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/FrequencyLine.lean`, which this file
imports.

**Two duplicates, caught by two different gates, neither of them a single-module build.** A first
draft restated both `mixedBracket_onLine_sq` and `jbr_le_mixedBracket_onLine`. `Split.lean` built
clean in isolation both times. The first was caught by `lake build LandauDamping.All`
(*"environment already contains `CylinderFourier.mixedBracket_onLine_sq` from
AnalysisBase…FrequencyLine"*) and the second only by
`python scripts/formalization_index.py check` (*"duplicate declaration
`jbr_le_mixedBracket_onLine` in multiple modules"*). Recorded because it is a live instance of the
`AGENTS.md` rule that a per-module build subsumes neither the aggregate build nor the index gate.

`FrequencyLine.lean` also carries `one_le_mixedBracket_onLine`, `mixedBracket_onLine_mono`,
`mul_latticeNorm_le_mixedBracket_onLine` and `mixedBracket_onLine_le_latticeBracket_mul`. The last
is the *reverse* comparison to `latticeBracket_le_mixedBracket_onLine` above (`⟨k,tk⟩ ≤ ⟨k⟩√(1+t²)`
versus `⟨k⟩ ≤ ⟨k,tk⟩`), so the two do not collide mathematically or by name.

## Downstream users
`LandauDamping.Density.sup_conv_le_of_symbol_le` (item 12, through `mixedBracket_zero_left`);
`lem:P11-prefactor` (item 17) and `lem:P11-lsum` (item 20), neither yet landed.

## Deferred tasks
`PROM-P11-symbol`: the whole `Base/GevreySymbol/` layer is promotion material for `AnalysisBase`,
and this file is written in namespace `CylinderFourier` so the move is textual. The only
Landau-damping symbol it uses is `LandauDamping.jbr`, which is a bracket and not a parameter.
