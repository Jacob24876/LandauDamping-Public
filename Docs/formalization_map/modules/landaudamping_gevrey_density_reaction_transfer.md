---
module_path: LandauDamping/Gevrey/Density/Reaction/Transfer.lean
import_path: LandauDamping.Gevrey.Density.Reaction.Transfer
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: partial
source: p12-density-reaction-kernel
alignment:
  - label: eq:P12-cstar
    declaration: cstar
    status: proved
  - label: eq:P12-thz
    declaration: thetazero
    status: proved
  - label: eq:P12-strict-subadd-bracket
    declaration: mixedBracket_rpow_add_le_of_half
    status: proved
  - label: lem:P12-transfer
    declaration: transfer_HL
    status: proved
  - label: eq:P12-prefactor-id
    declaration: prefactor_split
    status: proved
  - label: lem:P12-prefactor
    declaration: prefactor_le
    status: proved
  - label: eq:P12-Phiinfty
    declaration: Phiinfty
    status: partial
    divergence: the source's display is a chain, and this declaration is only its first link —
      it is the definition `Φ_∞ := sup over τ in [0,T], sup over n, Φ♯(τ,n)` and nothing more.
      The two inequalities of the same display, ending in `≤ C_sup·Ener_ε(T) < ∞`, are
      `Phiinfty_le_Ener`, and the constant substitution is recorded on that row rather than here,
      because a definition states no constant.
  - label: lem:P12-profiles
    declaration: Phiinfty_le_Ener
    status: partial
    divergence: the constant is the repo's landed `Csup` (P11 item 11a's `CqCore`-based one), not
      the tex's closed form of `eq:P11-Csup` — the same substitution P11's blueprint already records
      in five `alignment:` rows.
  - label: def:P12-THL
    declaration: THL
    status: proved
tags:
  - landau-damping
  - p12
  - gevrey
  - reaction-kernel
  - weight-transfer
  - prefactor
---

# `lem:P12-transfer`, `lem:P12-prefactor` and `def:P12-THL` — P12 slice 2, the pointwise layer

## Main definitions
- `cstar` — **`eq:P12-cstar`**: `c_* = 1 − s·2^{s−1}`, the Gevrey rate surviving on the small bracket after the `HL` transfer. A `def` because the source's `\formal`(ii) records the coefficient as forced, not free.
- `thetazero` — **`eq:P12-thz`**: `θ₀ = (2/3)^s`, the fraction of the time gap `Δ = λ(τ) − λ(t)` that survives.
- `Phiinfty` — **`eq:P12-Phiinfty`**: `Φ_∞ = sup_{0≤τ≤T} sup_{n} Φ^♯(τ,n)` in `ℝ≥0∞`.
- `THL` — **`def:P12-THL` (`eq:P12-THL`)**: the reaction term, generic in the outer regularizer `r`. The first definition of `T_HL` in the tree.

## Main theorems
- `s_lt_one` — `P.s < 1`, from `P.hs : s < sstar` and `P.hsstar : sstar ≤ 1`. Discharges the source's flag F5.
- `cstar_pos`, `cstar_lt_one`, `thetazero_pos`, `thetazero_le_one` — the two coefficients lie in `(0,1)` resp. `(0,1]`.
- `mixedBracket_rpow_add_le_of_half` — **`eq:P12-strict-subadd-bracket`**: `⟨ℓ+m, η+ζ⟩^s ≤ ⟨ℓ,η⟩^s + ϑ_s⟨m,ζ⟩^s` when `⟨m,ζ⟩ ≤ ½⟨ℓ,η⟩`, with `ϑ_s = s2^{s−1} < 1`.
- `mixedBracket_le_three_halves_mul_of_HL` — **`eq:P12-KL`**: on `HL`, `⟨k,ξ⟩ ≤ (3/2)⟨ℓ,τℓ⟩`.
- `transfer_HL` — **`lem:P12-transfer` (`eq:P12-transfer`)**: the mirrored weight transfer, in the multiplied-through form.
- `prefactor_split` — **`eq:P12-prefactor-id`**: `ξ − τk = (t−τ)k − w`, `w = tk − ξ`.
- `amp_val_eq`, `norm_cdot_cvec_fieldSymbol`, `abs_sum_mul_le` — the three carriers item 16 needs: `Echo.amp` on plain lattice vectors, the exact norm of the field pairing, and discrete Cauchy–Schwarz read off `Density.norm_cdot_le`.
- `prefactor_le` — **`lem:P12-prefactor` (`eq:P12-prefactor`)**: `‖(ξ−τk)·Ê(ℓ)‖ ≤ C_W'[(|k·ℓ|/|ℓ|²)(t−τ) + ‖w‖/|ℓ|]‖ρ̂(ℓ)‖`.
- `Phisharp_le_Phiflat` — `ℓ^∞ ≤ ℓ²` at a single mode.
- `Phiinfty_le_Ener` — **`lem:P12-profiles`, second claim**: `Φ_∞ ≤ C_sup·Ener_ε(T)`.

## Mathematical role
This file is the pointwise half of P12's Layer C. `transfer_HL` is the packet's key estimate: on the
`HL` region the bootstrap symbol at `(t; k, ξ)` transfers onto the **density** symbol `𝖠(τ; ℓ, τℓ)`,
which is what turns the trilinear reaction term into a *scalar* Schur operator acting on the density
profile `ϱ` alone. The two coefficients it produces — `c_* < 1` on the Gevrey decay and `θ₀ < 1` on
the retained gain — are the register's `MATH-P11-THL`(i) made quantitative, and both are absorbed
downstream by `LDParameters.scaleRadius` (`Echo/Rescale.lean`) rather than by any further estimate.

`prefactor_le` splits the amplitude into P06's `|k·ℓ|/|ℓ|²·(t−τ)` plus an `O(‖w‖)` remainder; that
split is exactly why `eq:P12-majorant` is a sum of **two** kernels, `Echo.SchC` and
`Density.RemK` (`Reaction/Majorant.lean`), and not one.

`THL` closes a gap the blueprint measured: `Density.assembly_flat` takes `T_HL` abstractly,
constrained only by its `hsplit`, and no definition of it existed anywhere in the tree.

## Compatibility notes

**This is the `HL` sibling of `Density.symbolA_le_of_not_HL`, and reuses none of it.** P11's transfer
(`Splitting.lean:177`) runs off the `HL` region, where `⟨M⟩ ≥ ½⟨L⟩` forces `⟨K_ξ⟩ ≤ 3⟨M⟩`: cost
`3^σ`, gain coefficient `3^{-s}`, and the weight lands on the *distribution* symbol. Here `⟨M⟩ < ½⟨L⟩`
forces `⟨K_ξ⟩ ≤ (3/2)⟨L⟩`: cost `(3/2)^σ`, gain coefficient `θ₀ = (2/3)^s`, weight on the density
symbol. The constants genuinely differ and neither statement implies the other.

**P11's prefactor route is deliberately not reused.** `rem:P12-prefactor-alt` records that
`Density.norm_sub_smul_le_two_mul` (`‖ξ−τk‖ ≤ 2⟨L⟩⟨M⟩`) is strictly worse near the diagonal — at
`ℓ = k`, `τ ↑ t` it tends to `⟨t⟩/|k|` while the true amplitude tends to `0` — and yields an
unbounded row sum. `prefactor_le` therefore goes through the *first* identity of
`eq:P12-prefactor-id` and through the exact pairing computation `norm_cdot_cvec_fieldSymbol`, never
through Cauchy–Schwarz on the whole `(ξ−τk)` factor, which would replace `|k·ℓ|` by `|k||ℓ|` and lose
the cancellation.

**Correction C6 is a named hypothesis, never standing.** `prefactor_le` carries
`hW : |ℓ|²‖Ŵ(ℓ)‖ ≤ C_W'` explicitly. It is strictly stronger than P11's `eq:P11-HW`
(`|ℓ|‖Ŵ(ℓ)‖ ≤ C_W`), but P11 already assumes it for its repair term, so nothing new enters the
packet system. Note the spelling differs from `Density.assembly_flat`'s `hW'`, which writes the same
hypothesis as `‖W l‖ ≤ C_W' · latticeNorm l ^ (-2 : ℝ)`.

**`s < 1` is a theorem here, not a hypothesis.** The source's flag F5 expects `s < 1` to be
unavailable; `LDParameters` supplies it in one term (`s_lt_one`), so every `P.s`-instantiated
statement drops it. It is still used *sharply*: `c_* ↓ 0` as `s ↑ 1` (`rem:P12-why-strict`). The
generic statements `cstar_pos`, `cstar_lt_one` and `mixedBracket_rpow_add_le_of_half`, stated at a
free real `s`, keep `hs1` explicitly. `s_lt_one` is placed in this file rather than beside
`LandauDamping.s_le_one` in `Parameters.lean` because editing `Parameters.lean` fires the
`LBL-P11-a-lt-s` deferral trigger.

**`THL` is generic in the outer regularizer (correction C2).** `r` is an arbitrary factor; the only
property any downstream step uses is `‖r k ξ‖ ≤ 1`. The theorem therefore lands once for both
instances the source names, `r = ς_ε(k,·)²` (`eq:P11-Hnl`) and `r = Π_ε(k)ς_ε(k,·)`
(`eq:P11-Hnl-flat`). `Density.Nb_easy_le` already takes its outer factor generically, so this matches
the landed pattern. The parameter bundle `P` does not occur in `THL`'s body and
`linter.unusedVariables` is switched off for that one declaration; the binder is kept for signature
uniformity with every theorem about `T_HL`.

**Why this page is `status: partial`.** `Phiinfty_le_Ener` carries P11's undischarged bundle
(`hvel`, `hreg`, `hL2`, `hfin`, `hbddE`) verbatim from `Density.Phiflat_le_Ener`, and none of the
five is discharged in the tree today — the same call as `Gevrey/Density/Profiles.lean`. The bundle is
carried *verbatim* on purpose: `ass:P10-D`, which the source leans on for these facts, is recorded in
`Repair.lean:300` as not available to be instantiated, so P12 must be no stronger than P11 and is
also not weaker.

## Downstream users
`lem:P12-majorant` (P12 item 20), which spends `transfer_HL` at its Step 4, `prefactor_le` at its
Step 6, `Phiinfty_le_Ener` at its Step 3, and states its conclusion about `THL`; and through it
`thm:P12-main` (item 26) and `cor:P12-P11-closed` (item 27), which discharges `hHL` in
`Density.assembly_flat`.
