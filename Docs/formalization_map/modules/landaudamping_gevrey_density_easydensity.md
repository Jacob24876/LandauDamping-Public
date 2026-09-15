---
module_path: LandauDamping/Gevrey/Density/EasyDensity.lean
import_path: LandauDamping.Gevrey.Density.EasyDensity
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: partial
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-lsum
    declaration: rpow_lintegral_easyDensity_le
    status: partial
    divergence: not the lemma itself (that is `eLpNorm_Vsum_le` on
      `Gevrey/Density/Lsum.lean`) but its integrated form, the `L^2(nu)` norm of the Schur density
      `G = 1_{(0,T]} <tau>^nu V`. It carries two hypotheses the source does not write -- `hrho`,
      measurability in `tau` of each mode of the density, and `hV`, measurability in `tau` of
      `tau |-> Vsum P a rho tau k` -- and takes the profile bound `Phiflat <= ofReal E` as an
      abstract hypothesis, discharged by `lem:P11-profiles` at the call site.
  - label: lem:P11-profiles
    declaration: lintegral_gfun_sq
    status: partial
    divergence: only the identification of the source's `norm g_{L^2(0,T)}` with the density
      functional, as the exact identity between the time integral of `g^2` and `Nb[rho](T)^2`; the
      lemma's own bound on the profiles is `Phiflat_le_Ener` on `Gevrey/Density/Profiles.lean`. The
      `tsum`/`lintegral` interchange needs `hrho`, which the source does not write.
tags:
  - landau-damping
  - p11
  - gevrey
  - density-source
  - schur-test
  - ennreal
  - measure-theory
---

# The Schur density of `thm:P11-easy` (P11 item 23, the `L²(ν)` input)

## Main definitions
- `easyDensity` — **the Schur density** `G(τ,k) = 1_{(0,T]}(τ)·⟨τ⟩^{ν}·V(τ,k)`, on
  `SchurTest.X d = ℝ × k*`.

## Main theorems
- `sq_rpow_half` — `(x^{1/2})² = x` in `ℝ≥0∞`.
- `easyDensity_apply`, `measurable_easyDensity` — the density on the time window, and its
  measurability (from `hV`, through `measurable_from_prod_countable_left`).
- `varrho_eq_ofReal_wAbs` — `ϱ(τ,ℓ)` is `ENNReal.ofReal` of P10's weighted modulus, definitionally.
- `lintegral_varrho_sq` — its square integrates to `N_b[ρ]`'s per-mode functional.
- `lintegral_gfun_sq` — **`∫⁻_{(0,T]} g(τ)² dτ = N_b[ρ](T)²`**, an identity, not an estimate.
- `rpow_lintegral_easyDensity_le` — **the `L²(ν)` norm of the density**:
  `‖G‖_{L²(ν)} ≤ latticeBracketConst·E·N_b[ρ](T)` whenever `Φ^♭ ≤ E` on `(0,T]`.

## Mathematical role
`SchurTest.lintegral_diagKernel_sq_le` consumes a density on `ν = (volume ↾ [0,∞)) ⊗ count`. The one
`thm:P11-easy` feeds it carries the **inverse** of the decay `eq:P11-mu` carries, so that the Schur
kernels are `N₁` and `Ñ₂` themselves rather than `μ_w`. The `⟨τ⟩^{ν}` then cancels *exactly* against
`lem:P11-lsum`'s `⟨τ⟩^{-ν}`; what survives is `‖gΦ^♭‖_{L²(0,T]}`, and `lem:P11-profiles` freezes the
profile factor.

## Compatibility notes

**`lem:P11-lsum` is applied under the `dτ` integral, in its squared form, and not through any
Minkowski inequality in `k`.** The source's Step 2 applies Minkowski in `ℓ²(k*)` to the
`dτ`-integral; here the `ℓ²(k*)` norm is taken *inside* the time integral instead, where item 20
applies pointwise in `τ`. Nothing is lost: the Schur test's own `L²(ν)` norm already sums over the
mode, so the mode never has to be pulled through the time integral by hand.

**`E` is real-valued rather than `ℝ≥0∞`-valued on purpose.** Item 19 delivers `E = C_sup·Ener_ε`, a
finite constant, and finiteness is what lets it leave the `dτ` integral through
`lintegral_const_mul'` (whose side condition is `≠ ⊤`, not `Measurable`).

**`hrho` is what makes `∫⁻_{(0,T]}g² = N_b[ρ]²` an identity.** Without it only the inequality
`∑'_ℓ ∫⁻ ϱ² ≤ ∫⁻ ∑'_ℓ ϱ²` is unconditional, and that is the wrong direction. It is the narrowest
form of the assumption: measurability in `τ`, mode by mode, which is the same hypothesis P10's
`memLp_wAbsTrunc` already carries for `N_b` to be usable at all.

## Downstream users
`LandauDamping/Gevrey/Density/EasyBound.lean` — `thm:P11-easy`.
