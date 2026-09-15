---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/GaussianKernelBounds.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.GaussianKernelBounds
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
tags:
  - field-trace
  - gaussian-kernel
  - coordinate-product
  - hermite
  - convolution-kernel
  - d1-quarantine
  - landau-damping
---

# The Gaussian kernel: smoothness, `L¹`/`L²`, and derivative `L¹` norms

P00A's `M008.b`. Thirty declarations, arriving with Phase 4 Stage 5 slice 4.

Everything the convolution-smoothness argument of `M008.d` needs about the kernel
`ϑ̂_ε(η) = (π/ε²)^{d/2} e^{-‖η‖²/(4ε²)}`: `C^∞`, `L¹`, `L²`, and **integrability of every
iterated coordinate derivative**, plus the aggregate `L¹` bookkeeping `M008.e` consumes.

## The one structural idea: the kernel is a coordinate product

    ϑ̂_ε(η) = ∏ᵢ gfac_ε(ηᵢ),      gfac_ε(t) = (π/ε²)^{1/2} e^{-t²/(4ε²)}

(`key_eq`), and everything follows: multi-index derivatives factor coordinatewise, each 1-D
factor is `(polynomial)·Gaussian` by the Hermite closure, hence integrable, and a product of
integrable 1-D factors is integrable for the product measure.

## Main definitions

- `thetaepsFourierX` — the kernel pulled back to `X d`. See the section below.
- `thetaGaussRate`, `thetaGaussCoord`, `thetaGaussFactor` — the per-coordinate Gaussian data.
- `prodCoordFun` — the coordinate product `η ↦ ∏ᵢ hᵢ(ηᵢ)`.
- `thetaDerivL1` — the per-multi-index `L¹` norm of a kernel derivative. Opaque.
- `youngConst` — the aggregate `√(∑_{|α|≤q} thetaDerivL1²)`. Opaque.

## Main theorems

- `normSq_xToEuclidean` — `‖xToEuclidean η‖² = ∑ᵢ ηᵢ²`; replaces the source's `etaFreqSq`, whose
  *definition* was that sum.
- `thetaepsFourierX_pos`, `thetaepsFourierX_nonneg` — strict positivity of the kernel.
- `thetaGaussRate_pos` — the rate is positive for `ε > 0`.
- `iterate_deriv_constGauss` — **the Hermite closure**: every derivative of `c·e^{-a t²}` is
  `(polynomial)·e^{-a t²}`, because `(P e^{-at²})' = (P' - 2at P) e^{-at²}` preserves the shape.
- `integrable_polyGauss` — `(polynomial)·Gaussian` is integrable on `ℝ`.
- `coordDerivX_prodCoordFun` — one coordinate derivative touches only one factor.
- `iterate_coordDerivX_prodCoordFun` — the iterate version.
- `iteratedCoordDerivX_prodCoordFun` — **the factorization of multi-index derivatives.** The
  induction tracks which coordinates have been differentiated, and needs `List.finRange`'s
  nodup-ness so no coordinate is visited twice.
- `htheta_form`, `thetaGaussCoord_pow_eq`, `thetaGauss_prod` — the algebra of the prefactor.
- `key_eq` — **the coordinate-product representation.** Everything above feeds it.
- `contDiff_thetaGaussFactor`, `contDiff_thetaepsFourierC` — smoothness.
- `integrable_gaussian_sumSq` — Gaussian integrability on `X d`. **Note how much cheaper this is
  than its `E`-side twin in `SymbolBound`**: here `volume_pi` applies directly, because `X d`
  *is* the `Pi` type. That asymmetry is the whole reason this module lives on `X d`.
- `integrable_thetaepsFourier_real`, `integrable_thetaepsFourierC`, `memLp_thetaepsFourierC` —
  the `L¹` and `L²` deliverables.
- `integrable_iterate_deriv_thetaGaussFactor` — the 1-D derivative integrability.
- `integrable_iteratedCoordDerivX_thetaepsFourierC` — **the deliverable `M008.d` needs.** `α` is
  unrestricted — no `|α| ≤ q` — which is what lets the smoothness argument differentiate under
  the integral to arbitrary order.
- `thetaDerivL1_nonneg`, `youngConst_pos` — the only facts about the constants that are
  exported. `youngConst_pos` comes from the `α = 0` term alone, and is the second place `0 < ε`
  is needed.

## Why this module works on `X d`, and why that is not a regression

**It is stated on the sup-normed `X d`, not on `EuclideanSpace`**, where Stage 4 put the velocity
frequency. This is the point at which the Stage-5 velocity re-typing is settled for all of
`M008`, and it is deliberate.

The reason is `volume_pi` and `Integrable.fintype_prod`: they need the **literal `Pi` structure**
of `Fin d → ℝ`. `EuclideanSpace` is `WithLp 2 (Fin d → ℝ)` and its volume is defined *through*
the re-norming, so working there would mean re-deriving the coordinate product rule against
`EuclideanSpace` projections and re-deriving product integrability — for no gain, since slice 3's
`M007.g` transfers both directions for free.

So the adopted route is: **do the derivative work on `X d` for the pulled-back kernel, and
transfer with `M007.g` where an `E`-side statement is wanted.** In particular `S3RegE_of_S3RegX`
at the pulled-back fibre yields `S3RegE q fibre`, so slice 3's bridge is load-bearing rather
than decorative. `SymbolBound`'s page records the same decision from the other side.

## Downstream users

`YoungConvolution` (slice 4) and the convolution-smoothness argument of slice 5, which consumes
`integrable_iteratedCoordDerivX_thetaepsFourierC` and `youngConst`.

## Compatibility notes

- Imports `Mathlib`, the slice-3 `SupEmbedding` module (for `xToEuclidean` and `CoordSobolev`)
  and the slice-4 `SymbolBound` module.
- **The coordinate-product and 1-D Gaussian machinery is a verbatim port** — it was already on
  `X d` in the source and needed no re-typing at all. Only the kernel-specific lemmas are
  restated, for the pullback `thetaepsFourierX`, with `etaFreqSq η` becoming `∑ᵢ ηᵢ²`.
- **Three `show` steps became `change`**, per this project's linter; the seventh through ninth
  instances in Phase 4.
- **No `alignment:` rows.** `M008.b` is a milestone step with no P00A label of its own.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 1562–1898 at
  TestProject tag `phase4-reference` (`d806e17`).

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Most of this module is LD-agnostic** — `prodCoordFun`, the Hermite closure,
  `integrable_polyGauss` and the three product-derivative lemmas mention no Vlasov–Poisson object
  and are general multivariate-Gaussian calculus. Folded into the standing `FiberSobolev`
  promotion question; revisit at the Stage-5 close.
