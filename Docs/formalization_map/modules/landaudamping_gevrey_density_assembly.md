---
module_path: LandauDamping/Gevrey/Density/Assembly.lean
import_path: LandauDamping.Gevrey.Density.Assembly
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: partial
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-repair-inert
    declaration: Nb_Hin_flat_le
    status: proved
  - label: eq:P11-Hin-flat
    declaration: Nb_Hin_flat_le
    status: proved
  - label: eq:P11-Hnl-flat
    declaration: Nb_easy_flat_le
    status: proved
  - label: eq:P11-eps1
    declaration: eps1
    status: partial
    divergence: Uses the smaller sufficient threshold with denominator 1+2(1+C_res)CdefFlat
      when the old denominator is positive, and permits the zero-defect case.
  - label: thm:P11-assembly-flat
    declaration: assembly_flat
    status: partial
    divergence: conditional on P12's `hHL`, which is out of scope (flag F2), and on
      `hfin : N_b[rho_eps](T) <> infinity`, an `eps`-dependent qualitative input that comes from P00
      and is not proved here. Both are named hypotheses, neither is omitted, and
      `rem:P11-finiteness-flat` is explicit that `hfin` must not be proved `eps`-uniformly.
  - label: eq:P11-assembly-flat
    declaration: assembly_flat
    status: partial
    divergence: same two conditions as `thm:P11-assembly-flat` - P12's `hHL` and the qualitative
      finiteness `hfin` - are carried as named hypotheses. The `(H3)` arithmetic of `eq:P11-eps0`
      is deliberately not formalized here; it belongs to P13's admissibility surface and to the open
      decision `DEC-P09-twoK`.
tags:
  - landau-damping
  - p11
  - gevrey
  - density-source
  - volterra
  - bootstrap
---

# `lem:P11-repair-inert` and `thm:P11-assembly-flat` — P11 items 29 and 30

## Main definitions
- `eps1` — **`eq:P11-eps1`**, `ε₁ = min{1, [1+2(1+C_res)C^♭_def]^{-1}}`.

## Main theorems
- `eps1_pos`, `eps1_absorb` — positivity at nonnegative defect, including zero, and uniform absorption.
- `rpow_tsum_sq_add_le` — the `ℓ²(ℝ≥0∞)` triangle inequality over a countable index.
- `Nb_add_le` — **`N_b` is subadditive**, Minkowski in `ℓ²(kstar;L²(0,T))`.
- `Nb_Hin_flat_le` — **`lem:P11-repair-inert`, the initial half**: `thm:P11-initial` verbatim, at
  `m = Π_ε(k)`, with the same `C_in`.
- `Nb_easy_flat_le` — **`lem:P11-repair-inert`, the easy half**: `thm:P11-easy` verbatim, at
  `m = Π_ε(k)σ_ε(k,ξ)`, with the same `C_nl`.
- `le_two_mul_of_le_add_half` — the absorption step in `[0,∞]`; `hfin` is what licenses it.
- `assembly_flat` — **`thm:P11-assembly-flat`, the packet's deliverable.**

## Mathematical role
P11's output: for every `ε ∈ (0,ε₁]`,

`N_b[ρ̂_ε](T) ≤ 2(1+C_res)·[C_in·ε₀ + (C_nl + C_HL)·N_b[ρ̂_ε](T)·Ener_ε(T)]`,

**unconditionally in `T` and uniformly in `ε ∈ (0,ε₁]`** — `C_res`, `C_in`, `C_nl` and `ε₁` are all
free of `T` and of `ε`, which is visible on their signatures.

Item 26 puts `ρ̂_ε` in Volterra form at the `ε`-**independent** kernel `K`, so P10's landed
`volterra_solve` and `reduction` apply verbatim; `Nb_add_le` splits `N_b[H]` four ways; items 29
and 28 bound three of the four pieces and `hHL` the fourth; and for `ε ≤ ε₁` the defect is at most
`½N_b[ρ̂_ε]`, which `hfin` licenses subtracting.

## Compatibility notes

**The three datum hypotheses' Gevrey exponent moved from `s*` to `P.s` on 2026-09-04**
(`MATH-MAIN-same-exponent`): `hregin` in R2 Stage A, `hL2in`/`hbddin` in R2 Stage C the same day.
Nothing in this file's proofs changed: all three are threaded verbatim into `Density.Nb_Hin_le`,
whose whole chain runs at the source's own exponent because `SmallData`/`gevreyNormSharp` do —
and which used to weaken `hL2in`/`hbddin` to `P.s` on entry anyway, so Stage C deleted a step
rather than adding one. `hintin` is unchanged (it mentions no Gevrey weight). See
`landaudamping_gevrey_density_initialnb.md`.

**Item 29 is two instantiations, not two re-proofs.** `it:repair-c` is explicit that this must land
before item 30, "or a formalizer will either re-prove [items 14 and 23] (wasted) or assume them
(unsound)". Both landed statements carry the **outer** regularizing factor as an arbitrary bounded
symbol `m`, so the repaired forms cost one `|m| ≤ 1` each: `Pieps_le_one` for `H^in`, and
`Pieps_le_one` together with `sepsSymbol_le_one` for `T_{LH}+T_{HH}`. The **inner**
`σ_ε(k−ℓ, ξ−ℓτ)` is untouched — it comes from the equation's inner `S_ε`, which `def:P11-Pi` does
not move.

**The outer-symbol slot was opened in this commit, as a strengthening.** `enorm_Tnl_le`,
`majorant_le` (`Gevrey/Density/MajorantBound.lean`), `ofReal_wAbs_Tnl_le` and `Nb_easy_le`
(`Gevrey/Density/EasyBound.lean`) were landed in slice 2 with the outer factor hard-coded as
`σ_ε(k,ξ)²`; the repaired equation's outer factor is `Π_ε(k)σ_ε(k,ξ)`, so item 29's easy half was
not an instantiation of what was landed. The four statements are therefore **generalized** to an
arbitrary bounded symbol `m` — strictly stronger, with the landed forms recovered at
`m = σ_ε(k,ξ)²` — rather than duplicated. Only `enorm_Tnl_le`'s proof changes (the factor is
discarded by `|m| ≤ 1` instead of `σ_ε² ≤ 1`); the other three pass `m` through. This is the shape
the blueprint's item 29 assumes when it says "item 12 was stated at an arbitrary bounded symbol, so
both instantiations are `exact` applications".

**`N_b`'s triangle inequality is new here.** The P10 subtree deliberately avoids it
(`Nb_le_of_mode_le` replaces it wherever the constant is `k`-free), but `eq:P11-assembly-flat`
genuinely needs it: the four summands of `H_ε` carry four different constants. Per mode it is the
`L²((0,∞))` triangle inequality on the truncated weighted moduli — which is where the measurability
hypotheses on each summand are spent — and across modes it is `rpow_tsum_sq_add_le`, the binary case
of the landed `FieldTrace.rpow_tsum_sq_finset_sum_le`.

**`N_b[H] ≠ ⊤` is derived, not assumed.** All four summands are finite under the hypotheses already
present (`hfin`, `hHL`, and items 29 and 28), so `reduction`'s finiteness side condition costs no
extra hypothesis.

**Why this page is `status: partial`.** Two undischarged inputs, both on the `alignment:` rows and
both deliberate: P12's `hHL` (`MATH-P11-THL`, flag F2 — `T_HL` is out of scope for this packet) and
`hfin`, which `rem:P11-finiteness-flat` says must **not** be proved `ε`-uniformly. The `(H3)`
arithmetic of `eq:P11-eps0` is not formalized here at all: it belongs to P13's admissibility surface
and to `DEC-P09-twoK`, the open decision about exactly which `K` it quantifies over.

## Downstream users
P12 (`T_HL`) and P13 (the `(H3)` arithmetic).

## Deferred tasks
`MATH-P11-THL` — P12's obligation `N_b[T_HL] ≲ Rho_ε(T)Ener_ε(T)`, carried here as the hypothesis
`hHL`. `DEC-P09-twoK` — the `(H3)` arithmetic that would turn `eq:P11-assembly-flat` into
`Rho_ε ≤ 2Kε₀` is stopped one step short of, precisely because that step is where the two-constant
question bites.

## R11 Part A -- the datum radius threaded through (2026-09-11)

`Nb_Hin_flat_le` and `assembly_flat` gained
`{lam' : R} (hlamlo : lam P 0 <= lam') (hlamhi : lam' <= P.lam1)` and read their three datum
hypotheses at `lam'`. Both conclusions are **unchanged** -- `Density.Cin d (floor P.m) P` is
returned by `Density.CinAt_le_Cin` -- so this is a pure hypothesis weakening and every consumer
keeps its statement.

## R12 Packet B radius migration (2026-09-13)

The assembly chain now quantifies mu, consumes SmallDataAt P mu, and carries lam P 0 <= lam' <= mu <= P.lam1, preserving the existing conclusions and constants.
