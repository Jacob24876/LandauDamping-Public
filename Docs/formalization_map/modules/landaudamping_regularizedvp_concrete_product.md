---
module_path: LandauDamping/RegularizedVP/Concrete/Product.lean
import_path: LandauDamping.RegularizedVP.Concrete.Product
namespace: RegularizedVP
dependency_layer: Kinetic
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:P00-product
    declaration: norm_prodLowConcrete_le
    status: partial
    divergence: >
      The source's `eq:P00-product` measures the field factor in the Gevrey algebra
      norm `‖φ‖_{Gev^{s_*,r_*}_{z,v}}` and reduces the estimate to P03's Gevrey
      product rule, which it explicitly does not reprove. This bounds the same
      product by the `W^{N,∞}` sup-Sobolev norm of the field, with constant `d`,
      which is available because in the `g`-parametrization the carrier weight is a
      velocity polynomial and the estimate is a pointwise `L^∞ · L²` bound with no
      Gevrey convolution anywhere. Two further differences: the product is the dot
      product in the `Fin d` vector index (`P16a` G2), matching `eq:reg-profile`'s
      field contraction, where the source's display is scalar; and `‖b‖` is the `Pi`
      **sup** norm on `Fin d → Xast d (M+0)`, so the constant `d` is purely the cost
      of the `d`-term contraction.
tags:
  - regularized-vp
  - tame-product
  - measurable-section
  - lp-space
  - bilinear-map
  - landau-damping
---

# The tame product `𝓕_ε · b`, concretely

Layer D of `P16a`, second half (blueprint items 19–21): the imported tame product **A4** of
`ass:P00B-imported-estimates`, built rather than assumed.

## Main definitions

- `fieldAlongSection` — the `j`-th component of a `W^{N,∞}_{z,v}` field, pulled back to the
  carrier's base space along `boxSection`.
- `prodLowTerm` — one term of the dot-product contraction, as a carrier element.
- `prodLowConcrete` — **the concrete tame product** `(a·b)(p) = ∑_j a_j(section p) · b_j(p)`,
  built as a finite sum of `Lp` elements.
- `prodLowConcreteBilin` — the same as a plain bilinear map, before the norm bound is attached.
- `prodLowConcreteL` — **B1**: the bounded bilinear map the bundle's `prodLowL` field wants.

## Main theorems

- `fieldAlongSection_apply` — the defining equation.
- `measurable_fieldAlongSection`, `aestronglyMeasurable_fieldAlongSection` — the field is `C^∞`
  hence continuous, and the section is measurable; **no continuity of the section is used or
  available**.
- `norm_fieldAlongSection_le` — item 11 transported to the carrier's base space; the only
  property of the field factor A4 uses.
- `memLp_prodLowTermFun` — `L²`-membership of one term, by `MemLp.of_le_mul` against `b_j`
  alone, the field contributing only the constant `‖a‖`.
- `coeFn_prodLowTerm` — the representative of one term.
- `norm_prodLowTerm_le` — the one-term operator bound `‖𝓕_{ε,j}·b_j‖ ≤ ‖a‖‖b_j‖`.
- `prodLowConcrete_def` — the definition, for rewriting.
- `norm_prodLowConcrete_le` — **A4**, `‖a·b‖_{X_*} ≤ d ‖a‖_{W^{N,∞}} ‖b‖`.
- `prodLowTerm_add_right`, `prodLowTerm_smul_right`, `prodLowTerm_add_left`, `prodLowTerm_smul_left` — termwise bilinearity, by `Lp` extensionality.
- `prodLowConcrete_add_right`, `prodLowConcrete_smul_right`, `prodLowConcrete_add_left`, `prodLowConcrete_smul_left` — and its `Finset.sum`.
- `prodLowTerm_zero_right`, `prodLowConcrete_single` — the product against a **single** carrier
  direction: `Pi.single` collapses the `d`-term contraction to its one live term. This is the
  shape a non-degeneracy witness reads (`Concrete/Nondegeneracy.lean`), the `L²` product being
  nonzero as soon as one term is.
- `prodLowConcreteBilin_apply`, `prodLowConcreteL_apply` — the two bundlings apply as the bare
  product (`simp`).
- `prodLowConcrete_eq` — the bundle's `prodLow_eq` field.
- `opNorm_prodLowConcreteL_le` — the bilinear map's operator norm is at most `d`.

## Mathematical role

A4 is one of the four estimates `ass:P00B-imported-estimates` assumes. In the source it is
frontier work, deferred to P03's Gevrey algebra. In the `g`-parametrization it is elementary,
and this module is the reason: the carrier weight `P_M` is a velocity **polynomial**, not a
Gevrey weight, so the product estimate is `L^∞ · L²` and
`Lp.norm_le_mul_norm_of_ae_le_mul` — which is stated for an **arbitrary** measure — never sees
the weight at all.

## Why the construction is termwise

`prodLowConcrete` is `∑ j, prodLowTerm …`, a finite sum of `Lp` elements, not one
`MemLp.toLp` of the summed integrand. Both give the same class, but the termwise route makes
every obligation a one-term statement, and nothing needs `MemLp` of a `Finset.sum`.

## Compatibility notes

- **Signatures say `Lp ℂ 2 (muXast d ·)`, not `Xast d ·`, and this is load-bearing.** The two
  are the same by `def` and interchangeable by defeq at every use site, but `Xast`'s
  `AddCommGroup`/`Module` instances are *forwarded* through `inferInstanceAs`, so the `+` and `•`
  in a statement written at `Xast d M` are not **syntactically** the ones `Lp.coeFn_add` /
  `Lp.coeFn_smul` are about. Measured here: at the `Xast` spelling the bilinearity proofs fail —
  `rw` reports "did not find an occurrence" on a goal that visibly contains the pattern, and
  `simp only` silently reports the hypothesis unused. `Carrier/Graph.lean` avoids it the same
  way, by stating `Aalpha_add`/`Aalpha_smul` over `Lp ℂ 2 (muXast d M)`. This is the trap
  `AGENTS.md` records for `pullback_coordDerivX_v`, in a second instance.
- `simp only`, not `rw`, in the four termwise bilinearity proofs, for the same reason.
- **`prodLowConcreteBilin` is a nested `LinearMap` record, not `LinearMap.mk₂`.** `mk₂` has to
  recover the module instances on `Fin d → Lp ℂ 2 (muXast d (M + 0))` from the shapes of its four
  hypotheses, and doing so times out `whnf` at the default heartbeat limit; spelling the two
  levels out gives the elaborator the codomain directly.
- Everything is written at the spelling `M + 0`, per decision `R5`/`D1`: `Xast d (M + 0)` is
  `rfl`-equal to `Xast d M` but not syntactically equal, so no transport is ever performed.

## Downstream users

The bundle's `prodLow` / `prodLowL` / `tame_product` / `prodLow_eq` fields — i.e. `P16a`
item 25, which is blocked on `MATH-P16-feps-continuity` for an unrelated reason.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `lem:P00-product`'s packet-facing wrapper is claimed on the `ProfileGWP/Surfaces` page
  (`aux2_tame_product`), so it is not re-claimed here; this page claims the displayed estimate.
