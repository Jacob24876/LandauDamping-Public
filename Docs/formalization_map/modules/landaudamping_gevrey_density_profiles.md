---
module_path: LandauDamping/Gevrey/Density/Profiles.lean
import_path: LandauDamping.Gevrey.Density.Profiles
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: partial
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-profiles
    declaration: Phiflat_le_Ener
    status: partial
    divergence: the constant is `Csup` (`CqCore` times the packet's explicit Leibniz constant)
      rather than the source's closed form `eq:P11-Csup`; the moment order and the Sobolev order are
      identified as the single integer `floor m` rather than left as two independent parameters; and
      three hypotheses are carried that the source's display does not write, namely item 11a's `hL2`
      junk-value guard, the `weightedCoeffSq` finiteness `hfin`, and `BddAbove` for `Ener_eps`'s
      image.
tags:
  - landau-damping
  - p11
  - gevrey
  - energy
  - profiles
  - junk-value
---

# `lem:P11-profiles` — the flat profile is controlled by the energy (P11 item 19's bound)

## Main theorems
- `Phiflat_le_Ener` — **`lem:P11-profiles` (`eq:P11-flat-bound`)**:
  `Φ^♭(τ) ≤ C_sup(d, ⌊m⌋₊, λ(0), s, σ+1) · Ener_ε(T)` for `0 ≤ τ ≤ T`, with the constant
  **independent of `τ`**.

## Mathematical role
`def:P11-profiles`'s objects live in `Gevrey/Density/Easy.lean`; this file carries the one estimate
attached to them. The `τ`-independence of the constant is the entire content: item 11b produces it at
the *running* Gevrey radius `λ(τ)`, and `FieldTrace.Csup_mono_mu` replaces that by `λ̄ = λ(0) ≥ λ(τ)`.
`lem:P11-profiles` says in its own text that this monotonicity is "the only reason a single
`τ`-independent constant exists; a formalization must carry it" — and it is now carried, in
`Base/GevreySymbol/MomentSup.lean`.

## Compatibility notes

**No parameter-fact wrappers.** The three facts the proof needs (`0 < λ(t)`, `s ≤ 1`, `0 ≤ σ`) are
already `LandauDamping.lam_pos`, `LandauDamping.s_le_one` and `LandauDamping.sigma_nonneg` in
`Parameters.lean`. A first draft of this file restated all three; the duplicate-declaration gate
caught one of them (`s_le_one`) and the other two were removed with it. Recorded because only one of
the three was machine-detectable.

**The moment order and the Sobolev order are identified, at `⌊m⌋₊`.** Item 11a/11b state their bound
at a Sobolev order `q` with `d < 2q` and sum moments over `|α| ≤ q`; `Ener_ε` sums over
`|α| ≤ ⌊m⌋₊`. For the two `α`-sums to be the same sum, `q = ⌊m⌋₊`. That is the source's own reading
of `lem:P11-sup` in this application — `eq:P11-Csup` subscripts *every* factor of its constant with
`m`, not with a separate `q` — so the identification is faithful rather than a convenience. It is
still narrower than the blueprint's signature, which left `q` free, and is recorded as part of the
`divergence:` row.

**`d < 2⌊m⌋₊` is a hypothesis and is not derivable from `P`.** `P.hm` gives `d/2 < m`, which does not
imply `d < 2⌊m⌋₊`: at `d = 2`, `m = 1.4` the left holds and the right fails (`⌊m⌋₊ = 1`). The gate is
therefore carried explicitly, exactly as the blueprint's `hq` does.

**Two junk-value guards, in opposite carriers.** `Ener_ε` is a real `sSup`, which Mathlib gives the
value `0` on an unbounded set, so `hbddE` is needed or the bound is vacuous in the wrong direction
(this is P09 item 9's `bddE` in the same role, and §Risks 4 of the P11 blueprint names it).
Independently, `gevreyNormB` is `√(·.toReal)` and `⊤.toReal = 0`, so `hfin` is needed or the right
side collapses while the left does not — the same trap one carrier down, and exactly
`SmallData.finite`'s clause. `ofReal_sqrt_toReal` is where `hfin` is spent.

**Why this page is `status: partial`.** `hvel`, `hreg`, `hL2`, `hfin` and `hbddE` are all
undischarged in the tree today: item 14 instantiates the first four and the bootstrap supplies the
last, and neither is built. Same call as `Base/GevreySymbol/MomentSup.lean` and
`Base/GevreySymbol/MomentSum.lean`.

## Downstream users
`thm:P11-easy` (item 23), which spends this bound on the `Φ^♭` factor of its final product.
