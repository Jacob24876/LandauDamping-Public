import LandauDamping.Gevrey.Background.Scalar
import LandauDamping.Gevrey.Background.Multipliers
import LandauDamping.Gevrey.Background.Tensor
import LandauDamping.Gevrey.Background.Field
import LandauDamping.Gevrey.Background.Equilibrium
import LandauDamping.Gevrey.Background.Equilibrium.Bounds
import LandauDamping.Gevrey.Background.Calculus
import LandauDamping.Gevrey.Background.Estimate
import LandauDamping.Gevrey.Background.Estimate.Pairing
import LandauDamping.Gevrey.Background.Estimate.Physical
import LandauDamping.Gevrey.Background.Identity
import LandauDamping.Gevrey.Background.Identity.Leibniz

/-!
# P07 — the background-forcing energy estimate (re-export shell)

Thin re-export over the P07 layer. **This module declares nothing**, so per `AGENTS.md` it has no
module page (`formalization_index.py check` fails a page whose source declares nothing); the
layer-level record lives here.

Source of record: `IntakeTex/P07_energy_linear_background_pedantic.tex`, registered as
`p07-energy-linear-background`.

## What the layer proves

`prop:P07-bg-quantified` / `eq:P07-main`, with the constant `eq:P07-Cstar` exhibited in closed
form:

```
|⟪B v^α f_ε(t), B v^α(F_ε[f_ε](t)·∇_v f⁰)⟫|
      ≤ C_⋆ ⟨t⟩ ‖Aρ_ε(t)‖_{ℓ²_k} ‖B v^α f_ε(t)‖_{L²},
C_⋆ = 2^{(σ+2)/2} C_W (√d + m) Θ⁰ ,
```

together with `cor:P07-P09` (the sum over `|α| ≤ m` under the *same* constant) and
`rem:P07-realpart`.

## Slice map

| slice | module | content |
|---|---|---|
| 1 | `Background/Scalar` | `lem:P07-moving` (punctured half), `lem:P07-exp-poly` |
| 2 | `Background/Multipliers` | `lem:P07-split`, `lem:P07-field-density` |
| 3 | `Background/Field` | `eq:P07-l2k`, `lem:P07-field-l1`, `eq:P07-Efield` |
| 4 | `Background/Equilibrium{,/Bounds}` | `Φ_α`, `Θ_α`, `Θ⁰`, `lem:P07-Phi`, suff. cond. |
| 5 | `Background/Estimate/*` | `eq:P07-Cstar`, Steps 2–5, `cor:P07-P09`, physical form |
| 6 | `Background/{Calculus,Tensor,Identity*}` | `lem:P07-calculus`, `lem:P07-identity` |

`eq:P07-leibniz` lives outside this tree, in `LandauDamping.Base.CoordSobolev.Leibniz`, with the
sup-norm/`ℓ²` bridge that carries it to the frequency space in
`LandauDamping.Base.CoordSobolev.WordDeriv`, because both are `coordDerivX` calculus with no
Landau-damping content. `Background/Identity/Leibniz.lean` is where they meet `Φ_α`: it discharges
`lem:P07-identity`'s `hLeibniz`, so `Φ_α` is **certified** to be `∂^α_ξ(iξ f̂⁰)` rather than a
formula of that shape — at the cost of `C^∞` in place of the source's `C^m`
(register entry `MATH-P07-normseam`).

## Architecture: this layer builds on `AnalysisBase`, and does not port P02

The decisive fact is that the tex's own Fourier convention `def:P07-fourier` is, on the nose and
with no constant, `CylinderFourier.srcCoeffIntegral d d`: the `(2π)^{-d}` on the torus is already
inside `UnitAddTorus.mFourierCoeff` and the velocity leg uses `e^{-i⟪v,η⟫}` verbatim. Every
declaration below lives on the base/scoped side (`CoeffIndex d d`, `CoeffL2 d d`, `CylinderL2 d d`),
i.e. the same side as `CarrierDomination.enormSq_le_weightedCoeffSq_sobolevGevrey`. **Nothing here
mentions `RegularizedVP.ZV`, `muXast`, `Xast` or `Aalpha`**, so no `hF`-style workaround for the
`MeasureSpace UnitAddCircle` instance diamond is needed and `MATH-torus-instance`'s grep trigger is
untouched. Feeding P07 into the `RegularizedVP` continuation argument *will* hit that diamond; the
boundary is stated here so it is not crossed by accident.

`DEC-1` is re-read on this event and re-scoped rather than closed: **P02 is not needed by P07 — the
base's `SourceNormalized` layer supplies the convention.**

## Two things this layer does *not* do

* **`D-4` is untouched.** `ass:P07-R` is taken as a hypothesis in exactly the style `D-4` covers;
  the conclusion's two factors enter as abstract coefficient fields plus finiteness, the same
  abstraction `Ener_eps`/`Rho_eps` already use. `rem:P07-R-is-rhs` is explicit that (R) is only
  finiteness of the conclusion's own right-hand side, so this is faithful rather than a weakening.
* **`ass:P07-f0`(F0b) is assumed, not derived** (`MATH-P07-F2`), and the `v^α`/multiplier ordering
  mismatch it shares with `ass:P07-R` is `MATH-P07-F3`. `lem:P07-sufficient` is the checkable
  sufficient condition the source supplies instead, and it is the non-vacuity witness.
-/
