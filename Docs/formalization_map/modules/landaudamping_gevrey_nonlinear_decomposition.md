---
module_path: LandauDamping/Gevrey/Nonlinear/Decomposition.lean
import_path: LandauDamping.Gevrey.Nonlinear.Decomposition
namespace: LandauDamping.Nonlinear
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: lem:P08-leibniz
    declaration: velocityMul_transport_leibniz
    status: proved
    divergence: recorded although the row is `proved`, because two things about the statement
      should not have to be rediscovered. **(a) The coefficient field is free.** `L` is
      `RegularizedVP.skewIntegrand t F` for an arbitrary real field `F : X d -> X d -> (Fin d -> R)`,
      not specifically `F_eps(t) = E_eps(t, z + t.v)`; that is a *generalization*, since `L` never
      differentiates its coefficients (`rem:P08-kinematics` read on this identity), and the packet's
      field is one such `F`. No hypothesis on `F` appears at all. **(b) The identity is pointwise in
      `(z, v)`**, where the source writes an equation between functions; `funext` closes the gap and
      pointwise is the form every intended consumer uses. The hypothesis is the source's own
      `C^1`, at order `1` and not `inf` -- nothing here iterates a derivative, so this module does
      **not** inherit the `MATH-P07-normseam` residue that forced `eq:P07-leibniz` to `ContDiff R
      inf`.
  - label: eq:P08-leibniz
    declaration: velocityMul_transport_leibniz_filter
    status: proved
    divergence: recorded although the row is `proved`. This is the displayed equation in the tex's
      own spelling, with the sum restricted to `{j : gamma_j >= 1}` exactly as written at tex 1687.
      It is the same number as `velocityMul_transport_leibniz`'s sum over all of `Fin d`, and the
      agreement is **proved here rather than asserted**: off the filter `gamma_j = 0`, so the
      coefficient `(gamma j : C)` is `0` and the summand vanishes whatever junk value truncated `N`
      subtraction gives `v^{gamma - e_j}`. Carries (a) and (b) of the row above verbatim.
tags:
  - landau-damping
  - gevrey
  - transport-operator
  - velocity-moment
  - multi-index
  - leibniz
  - derivation
  - coordinate-derivative
  - d1-promotion-candidate
  - kinetic
---

# P08 slice 10, item 67 -- `lem:P08-leibniz`, the Leibniz rule for `v^gamma` against `L`

`lem:P08-leibniz` (`eq:P08-leibniz`, tex 1681-1702):

```
v^gamma (L h) = L (v^gamma h) - sum_j gamma_j F_{eps,j} v^{gamma - e_j} h,
L = sum_j F_{eps,j} (d_{v_j} - t d_{z_j}) .
```

**Blueprint item 67 is what this module declares.** Item 68 (`lem:P08-L2`, the four `L^2`
memberships) landed 2026-08-07 in the submodules and is reached through this file's imports --
`Decomposition/FieldSum.lean` (Step 1, `eq:P08-Xi`), `Decomposition/ShearSum.lean` (Step 3's
`l^1 * l^2` engine) and `Decomposition/L2.lean` (the four memberships); each has its own page.
**Items 69-71 landed 2026-08-07**, in `Gevrey/Nonlinear/Algebraic.lean` and
`Gevrey/Nonlinear/Algebraic/Steps.lean` over the new `Decomposition/Extensionality.lean` (which this
module now imports); each has its own page. Nothing in *this* file is any part of them -- this file
is a differentiation identity on the Euclidean lift and it bounds nothing at all, and its
cylinder-element form is `velocityMul_transport_leibniz_elt`, which lives with item 71. Nothing here
is `thm:P08-main` and nothing here may be cited as the nonlinear energy estimate.

## Main theorems

- `velocityMonomial_toEuclid`, `velocityMonomial_toEuclid_eq` -- `v^gamma` read on the sup-normed carrier `Geometry.X d`, pointwise and as an equality of functions.
- `contDiff_velocityMonomial_toEuclid`, `differentiable_velocityMonomial_toEuclid` -- `v |-> v^gamma` is `C^inf`, hence differentiable: a finite product of powers of coordinate projections.
- `coordDerivX_velocityMonomial` -- **`d_{v_j} v^gamma = gamma_j v^{gamma - e_j}`**, with truncated `N` subtraction and no case split at `gamma_j = 0`.
- `shiftedVelocityDeriv_velocityMonomial_mul` -- **the derivation identity one axis at a time**: `(D_t(v^gamma h))_j = v^gamma (D_t h)_j + gamma_j v^{gamma - e_j} h`. The `z`-half contributes nothing because the monomial is a constant multiplier there.
- `velocityMul_transport_leibniz_of_differentiable` -- `eq:P08-leibniz` from separate differentiability in each slot, which is the shape `Gevrey/Nonlinear/Cancellation.lean` uses for `lem:P08-drift`.
- `velocityMul_transport_leibniz` -- **`lem:P08-leibniz`** at the source's hypothesis `h in C^1`.
- `velocityMul_transport_leibniz_filter` -- **`eq:P08-leibniz`** with the tex's restricted sum `sum_{j : gamma_j >= 1}`.

## Mathematical role

### Exactly `d` terms, all at `|gamma| - 1` (`rem:P08-moment-drop`, correction C8)

This is the one thing about the statement that must not be got wrong. The sum runs over the `d`
axes `j : Fin d` and each summand carries `v^{gamma - e_j}` and nothing else. A coarser form -- a
sum over all `beta <= gamma`, or terms at more than one order -- would still be *true*, and would
silently cost `thm:P08-main` its constant: the single-order form is what keeps `Omega_m` of
`eq:P08-Omega` **linear** in `|alpha|` rather than exponential, and `Omega_m` reaches `Csharp`
through blueprint item 21.

Both spellings of the sum are in the tree and are proved equal, so the claim is checkable:
`velocityMul_transport_leibniz` sums over `Finset.univ` and
`velocityMul_transport_leibniz_filter` over `Finset.univ.filter (1 <= gamma .)`, the tex's own
index set. The `gamma_j = 0` axes vanish **numerically** rather than by a case split, because the
coefficient `(gamma j : C)` is `0` there and multiplies away the junk value that truncated `N`
subtraction gives `gamma - e_j`. That is the
`CoordSobolev.leibniz_iteratedCoordDerivX_coord_smul` convention, copied deliberately.

### The mathematics is three facts

`L` is a first-order operator in `(z, v)` whose coefficients `F_{eps,j}` are *not* differentiated,
so it is a derivation; `d_{z_j} v^gamma = 0`; and `d_{v_j} v^gamma = gamma_j v^{gamma - e_j}`. The
proof is those three, in that order, with the contraction against `F` and the rearrangement last.
No estimate, no constant, no field property beyond the type of `F` -- which is why the statement
takes no hypothesis on `F` whatsoever.

### Carrier: `velocityMonomial` is reused through `toEuclid`, not respelled

`L` lives on the sup-normed phase space `Geometry.X d x Geometry.X d` (`RegularizedVP.skewIntegrand`
over `CoordSobolev.shiftedVelocityDeriv`) while `Nonlinear.velocityMonomial` is defined on
`EuclideanSpace R (Fin d)`. The two carriers are the same underlying `Fin d -> R` with two norms,
and `v^gamma` contains no norm, so `velocityMonomial_toEuclid` is a coordinate unfolding with no
analytic content -- `CoordSobolev.toEuclid_apply_coord` is `rfl`.

The monomial is therefore **reused**, not redefined. A fourth spelling of `v^gamma` (beside
`CylinderFourier.wordMonomial`, `RegularizedVP.Carrier.vMonomial` and `velocityMonomial` itself)
would add to the drift surface `landaudamping_gevrey_nonlinear_velocityexpansion.md` already
records, and keeping `velocityMonomial` as the head symbol is also what lets this identity compose
with blueprint items 32 and 34, whose statements are phrased in it. The cost is that every
statement here reads `velocityMonomial gamma (toEuclid d v)` rather than a one-word monomial; that
was judged cheaper than the third-versus-fourth-spelling problem.

### Why the regularity hypothesis is essential, and why it is `1` and not `inf`

`shiftedVelocityDeriv` is **total and junk-tolerant** -- `fderiv` is `0` off the differentiability
set -- so `eq:P08-leibniz` is simply false without a regularity hypothesis. Concretely at `d = 1`,
`gamma = e_j`, `t = 0` and `h` nowhere differentiable in `v`: the left side is `v_j . 0 = 0` while
the right side is `F_j . d_{v_j}(v_j h) - F_j h = 0 - F_j h = -F_j h`. The source states the lemma
"for every `C^1` function `h`" and `velocityMul_transport_leibniz` takes exactly that.

The order is `1`. `eq:P07-leibniz` had to be proved at `ContDiff R inf` because its ambient
Clairaut machinery is stated at `inf` (`MATH-P07-normseam`'s residue); nothing here iterates a
derivative, so that seam is not crossed and the source's own order is affordable.

## Downstream users

`Gevrey/Nonlinear/Algebraic/Steps.lean`. Item 71 (`eq:P08-vaLg`, `B_velocityMul_Lg_eq`) landed
2026-08-07 and **is** the consumer of `shiftedVelocityDeriv_velocityMonomial_mul`, this module's
engine, applied componentwise so that the transport factor is untouched; item 69 reaches it through
item 71. Item 68 landed the same day (`Decomposition/L2.lean`, `B_velocityMul_Lg_memL2`) but **does
not consume this module**: it carries the coefficient-side form of `eq:P08-leibniz` as a hypothesis,
which is item 71's job, and item 71 does it at the level of `CylinderL2` elements rather than
coefficients. `velocityMul_transport_leibniz_of_differentiable` exists because those consumers
reach
`lem:P08-drift` (items 56, 57) through `Gevrey/Nonlinear/Cancellation.lean`, which carries
differentiability slotwise rather than jointly.

## Compatibility notes

The declaration name follows the blueprint's `velocityMul_transport_leibniz`. The blueprint writes
the conclusion with `(gamma j) . F_{eps,j}` as a scalar action; the Lean writes
`(gamma j : C) * ((F z v j : R) : C)` because `skewIntegrand`'s coefficient field is real-valued by
type -- which is how the repository carries realness of `E_eps` -- and the summand is a product in
`C`.

`L` is `RegularizedVP.skewIntegrand`, imported from `LandauDamping/RegularizedVP/SkewCancellation.lean`
rather than restated. That is deliberate: items 56, 57 and 69 all read `L` through the same
definition, so item 67 composes with them without a bridge. It is the same import edge
`Gevrey/Nonlinear/Cancellation.lean` already has.

`FieldTrace.coordDerivX_const_mul` (`Base/FieldTrace/FieldBound/ModeDerivatives.lean`) is reused for
the position half rather than re-derived; that is the only reason this module imports the
`FieldBound` subtree.

## Deferred tasks

- No `sorry`/`admit`/`axiom`. `#print axioms LandauDamping.Nonlinear.velocityMul_transport_leibniz`
  is in `Meta/AxiomsAudit.lean` and transitively covers every helper in the file.
- **Items 68-71 landed 2026-08-07 in sibling modules, not here**, and the page must not be read as
  covering slice 10. Item 68 (`lem:P08-L2`) is in `Decomposition/{FieldSum,ShearSum,L2}.lean`; items
  69, 70 and 71 are in `Algebraic.lean` and `Algebraic/Steps.lean` over
  `Decomposition/Extensionality.lean`. Each has its own page, and each is **conditional** on inputs
  not instantiated at `f_eps` -- `MATH-P08-decomp-nonvacuity` is the joint record.
- **`coordDerivX_velocityMonomial` and its two differentiability helpers are general-purpose
  `coordDerivX` calculus**, with no field, mode, Fourier or Landau-damping content -- the same
  family as `Base/CoordSobolev/Leibniz.lean` and as the pile the register's `M-4-pile` tracks. They
  are here because item 67 is their only consumer and `Base/CoordSobolev.lean` is written to a
  promotion standard; they travel with `M4`. `M-4-pile`'s `evidence` list does not yet name them.
- The two-level shape (`..._of_differentiable` and the `ContDiff R 1` corollary) is deliberate and
  is one level, not a wrapper of a wrapper: the slotwise form is the proof and the `C^1` form is the
  source's hypothesis. If a consumer ever needs only `DifferentiableAt` at the single point
  `(z, v)`, the slotwise form weakens further with no change to the argument; it was stated with
  `Differentiable` to match `Cancellation.lean`'s existing shape rather than to be maximally sharp.
