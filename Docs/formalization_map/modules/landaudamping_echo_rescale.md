---
module_path: LandauDamping/Echo/Rescale.lean
import_path: LandauDamping.Echo.Rescale
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p12-density-reaction-kernel
alignment:
  - label: lem:P12-rescale
    declaration: LDParameters.scaleRadius
    status: proved
  - label: rem:P12-rescale-lean
    declaration: lam_scaleRadius
    status: proved
tags:
  - landau-damping
  - p12
  - gevrey
  - parameters
  - rescaling
  - echo-resonance
---

# `lem:P12-rescale` — rescaling the Gevrey radius by `θ ∈ (0,1]`

## Main definitions
- `LDParameters.scaleRadius` — **`lem:P12-rescale`(i)**: the rescaled bundle `P^θ`, obtained from `P` by scaling `lam2`, `lamInf` and `delta` by `θ ∈ (0,1]` and copying every other field, in particular `s`, `a`, `b`, `sigma`, `m` and `lam1`.
  The repo's first `LDParameters` construction.

## Main theorems
- `lam_scaleRadius` — **`rem:P12-rescale-lean`**: `lam P^θ t = θ · lam P t` at every real `t`.
- `scaleRadius_s`, `scaleRadius_a`, `scaleRadius_b`, `scaleRadius_sigma`, `scaleRadius_lam1`, `scaleRadius_lamInf`, `scaleRadius_delta`, `scaleRadius_lam2` — the eight `simp` projections, each `rfl`.

## Mathematical role
P12's pointwise majorant (Layer C) does not produce the reaction kernel at the packet's own Gevrey
radius `λ`: the gain exponent it produces carries an extra factor `θ₀ = (2/3)^s ∈ (0,1]`. The
repair is to run P06's landed Schur machine at the rescaled radius `λ^θ = θλ`.

In Lean `λ` is not a free function — it is `lam P t = P.lamInf + P.a · P.delta · ∫_t^∞ ⟨u⟩^(-1-P.a) du`
(P09's derivative-first radius since P09 Slice B), determined
by the `LDParameters` bundle. So `eq:P12-rescale` is a *construction* on `LDParameters` rather than
a substitution, exactly as `rem:P12-rescale-lean` prescribes. The alternative the source
considers and refuses — generalizing `Echo.Sch` over an abstract nonincreasing `λ` — would touch
the 261 landed declarations of `LandauDamping/Echo/`.

**`a` and `s` are copied unchanged, and that is the content.** The four landed Echo Schur bounds
carry the threshold hypothesis `ha' : P.a < (3*s-1)/2`, which mentions only `P.a`; because
`scaleRadius` does not touch `a`, that hypothesis survives the rescaling verbatim and the landed
bounds apply to `Sch (P.scaleRadius …) s (c/θ)` with no re-proof (source flag F2).

## Compatibility notes

**Five nontrivial fields, nine copied ones.** Only the order relations that mention a rescaled
field change statement: `0 < θλ₂`, `θλ₂ < θλ_∞`, `θλ_∞ < λ₁`, `0 < θδ` and
`(1+a)θδ < λ₁ - θλ_∞`. The first two are `θ > 0` applied to `0 < λ₂ < λ_∞`; the last two use
`θ ≤ 1` together with `lamInf_pos` resp. `P.hdelta`. The remaining nine hypotheses of
`LDParameters` are literally `P`'s own, supplied by structure-update syntax. (The `(1+a)` factor
in the last one arrived with P09 Slice B's tightening of `hdelta_top`; since `a` is not rescaled it
is the same factor on both sides and the discharge is unchanged in shape.)

**No field was added to `LDParameters`.** The threshold `a < (3s-1)/2` that P12 needs stays an
explicit hypothesis on the consuming theorems (blueprint decision D2, branch HYP, consistent with
the standing P11 gate). `LandauDamping/Parameters.lean` is untouched, so the deferral-register
trigger of `LBL-P11-a-lt-s` does not fire.

**`lem:P12-rescale`(iii) is deliberately not a declaration.** The kernel identity
`Sch_{c/θ, λ^θ} = ⟨t⟩^b/⟨τ⟩^b · amp · (t-τ) · e^{-cλ(τ)⟨M'⟩^s} · e^{-θΔ⟨K⟩^s}` is a `ring` rewrite
once `lam_scaleRadius` is available, and stating it here would fix the spelling of the two brackets
in a module that otherwise knows nothing about them.

## Downstream users
`cor:P12-P06-operator` at the rescaled parameters, and P12's Layer C/D items, which run
`LandauDamping/Echo/SchurAssembly.lean`'s operator bound at `P.scaleRadius` and rate `c/θ₀`.
