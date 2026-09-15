---
module_path: LandauDamping/Base/CoordSobolev/Leibniz.lean
import_path: LandauDamping.Base.CoordSobolev.Leibniz
namespace: CoordSobolev
dependency_layer: FunctionSpaces
status: production
source: p07-energy-linear-background
alignment:
  - label: eq:P07-leibniz
    declaration: leibniz_iteratedCoordDerivX_coord_smul
    status: partial
    divergence: proved at `ContDiff R inf` where the source's `ass:P07-f0`(F0a) supplies only
      `C^m` for the transform this is applied to. *Some* smoothness is not a narrowing -- the
      identity is false without it, `iteratedCoordDerivX` being a total junk-tolerant definition
      whose value off the differentiability set is zero, and the argument itself needs no more than
      `|alpha| + 1` derivatives. The gap is that the ambient Clairaut machinery
      (`PullbackField/ChainRule.lean`) is stated at `inf` throughout, so the finite order cannot be
      threaded through. Register entry `MATH-P07-normseam` carries it; it became load-bearing when
      `Gevrey/Background/Identity/Leibniz.lean` used this lemma to discharge `lem:P07-identity`'s
      `hLeibniz`, the first consumer that pays for it in a headline statement.
tags:
  - coordinate-derivative
  - multi-index
  - leibniz
  - sup-norm
  - d1-promotion-candidate
  - landau-damping
---

# The two-term Leibniz rule for a degree-one coordinate factor

`eq:P07-leibniz` of the P07 packet: the multi-index Leibniz rule for the product of a
**degree-one** coordinate factor `x_j` with a smooth `f`,

```
d_x^a (x_j f) = x_j d_x^a f + a_j d_x^(a - e_j) f .
```

Only two terms survive, because `d^g x_j = 0` whenever `|g| >= 2`.

## Main theorems

- `contDiff_coord_smul` -- the product `x |-> x j . f x` is `C^inf` when `f` is; the factor `x |-> x j` is a continuous linear map.
- `coordDerivX_coord_smul_add_const_smul` -- the one-step product rule, stated in the exact `x_j . A + c . B` shape the induction hypothesis produces, so the induction step is a single rewrite rather than three.
- `leibniz_iteratedCoordDerivX_coord_smul` -- **`eq:P07-leibniz`**, by induction on the total degree, peeling one derivative at a time with `iteratedCoordDerivX_add_single`.

## Mathematical role

P07's `lem:P07-Phi` needs `d^a_x (x_j F)` in closed form, because the object it bounds is
`Phi_a = d^a_x (i x F)` and `eq:P07-Phi-bound` counts exactly the two surviving terms.
`LandauDamping.Gevrey.Background.Equilibrium`'s `phiOf` is that two-term expression, carried over
an abstract derivative family per the blueprint's gate G2-a.

## Downstream users

`Gevrey/Background/Equilibrium.lean` (`phiOf`, `norm_phi_le`) is the consumer of the *formula*.
`Gevrey/Background/Identity/Leibniz.lean` is the consumer of the *theorem*: it carries this identity
across the sup-norm/ell-2 change of norm (via `Base/CoordSobolev/WordDeriv.lean`) and uses it to
discharge `lem:P07-identity`'s `hLeibniz`, so `Phi_alpha` is certified to be
`d^alpha_xi (i xi f-hat-0)`.

## Compatibility notes

Stated over `Geometry.X d = Fin d -> R` with Mathlib's Pi **sup** norm, because that is the domain
`CoordSobolev.iteratedCoordDerivX` is defined on. `Gevrey/Background/Equilibrium.lean`'s `phiOf`
lives on `EuclideanSpace R (Fin d)` -- the ell-2 structure the Japanese bracket needs -- and the
two are different normed spaces on the same carrier. **That seam is not bridged here.**

With a general codomain `F` the statement uses the real scalar action, so at `F = C` the factor is
a real `smul` rather than a complex `mul`. The two are defeq but not syntactically equal, so
`exact` succeeds where `rw [Complex.real_smul]` fails; AGENTS.md records this measured hazard.

Imports `LandauDamping.Base.FieldTrace.PullbackField.ChainRule` for
`iteratedCoordDerivX_add_single`, `coordDerivX_comm` and `contDiff_iteratedCoordDerivX`. That is
*up* the current file tree but not up the promotion tree: register entry `M-4-pile` already records
that all of `ChainRule.lean` is general `coordDerivX` calculus queued to travel with `M4`.

## Deferred tasks

- **The sup-norm / ell-2 seam is bridged** (`Base/CoordSobolev/WordDeriv.lean`), so the gate-G2-a
  identification of `phiOf` with a genuine derivative family is available:
  `Gevrey/Background/Identity/Leibniz.coordDerivFamily` is that family and `leibniz_srcFourier` is
  the certificate. What register entry `MATH-P07-normseam` now carries is the *residue*: the bridge
  runs at `ContDiff R inf` because Clairaut does, so the identification is not available at the
  source's `C^m`.
- Promotion: general `coordDerivX` calculus with no field, mode or Fourier content, so it travels
  with `M4` (`M-batch`, `M-4-pile`). No `sorry`/`admit`/`axiom`.
