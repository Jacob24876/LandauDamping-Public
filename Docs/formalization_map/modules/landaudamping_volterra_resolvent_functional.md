---
module_path: LandauDamping/Volterra/Resolvent/Functional.lean
import_path: LandauDamping.Volterra.Resolvent.Functional
namespace: Volterra
dependency_layer: FunctionSpaces
status: production
source: p10-density-volterra-reduction
alignment:
  - label: def:P10-Nb
    declaration: Nb
    status: proved
    divergence: the value is `[0,infinity]`-valued (a square root of a `lintegral` of a
      nonnegative integrand) rather than real, so the functional is total and no summability
      hypothesis is needed to write it down; the source's implicit finiteness becomes the explicit
      hypothesis `Nb ... != infinity` at each consumer.
  - label: eq:P10-Nb
    declaration: Nb_def
    status: proved
    divergence: the displayed formula, with the mode sum outside the time integral. The source
      writes the two in the opposite order; they agree by Tonelli, which is
      `Volterra.Resolvent.Nb_eq_Rho_eps`'s content in `Reduction.lean`.
tags:
  - landau-damping
  - volterra
  - resolvent
  - bootstrap-quantities
  - function-spaces
---

# The density functional `N_b` and its per-mode `L^2` reading (P10 Layer C.0)

## Main definitions
- `wAbs` -- the weighted modulus `<t>^b A(t;k,kt) times norm of u(t,k)`, a nonnegative real whose square is `N_b`'s integrand.
- `wAbsTrunc` -- its zero-extension outside `(0,T]`, the single device that moves the bounded interval of `def:P10-Nb` onto the half-line the base's Young layer is stated over.
- `NbSqMode` -- the per-mode squared functional, `[0,infinity]`-valued and total.
- `Nb` -- **`def:P10-Nb`**: the source's functional, over the punctured lattice `k != 0`.
- `NbAll` -- the all-of-`Z^d` sibling. It was the index set the landed `LandauDamping.Rho_eps` used until 2026-08-15; since the re-index it is the record of that former convention, consumed by `LandauDamping.Rho_epsAll_le_Rho_eps_add_zeroMode`.

## Main theorems
- `wAbs_def`, `wAbsTrunc_apply`, `Nb_def`, `NbAll_def` -- the four unfolding lemmas.
- `wAbs_nonneg`, `wAbsTrunc_nonneg` -- the two positivity lemmas.
- `norm_le_wAbs` -- `eq:P10-dominated` in applied form: the unweighted modulus is below the weighted one.
- `measurable_wAbs`, `measurable_wAbsTrunc` -- measurability from measurability of the mode slice.
- `Nb_le_NbAll` -- the punctured functional never exceeds the all-modes one; a subsum.
- `NbSqMode_eq_lintegral_sq` -- the integrand is the square of the weighted modulus.
- `eLpNorm_wAbsTrunc` -- **the bridge to `eLpNorm`**: the per-mode functional's square root is the `L^2((0,infinity))` norm of the truncated weighted modulus. Unconditional.
- `memLp_wAbsTrunc` -- the truncated weighted modulus lies in `L^2` exactly when the per-mode functional is finite.
- `NbSqMode_ne_top` -- finiteness of `N_b` is finiteness of every nonzero mode.
- `Nb_le_of_mode_le` -- **the summation device**: a mode-by-mode inequality at a `k`-free constant squares, sums and takes a square root.

## Mathematical role
`N_b` is the functional the whole of Layer C is stated in. Two things are established here and
used everywhere downstream: the identification of the per-mode quantity with an honest
`MeasureTheory.eLpNorm` on `(0,infinity)` -- which is the shape `Volterra.volterra_absorption_Lp`
speaks -- and the summation device.

`Nb_le_of_mode_le` replaces the source's `l^2(kstar; L^2(0,T))` triangle inequality **everywhere**
in this subtree. Because `eq:P10-Cres`'s constant is `k`-free, a mode-by-mode inequality between
`L^2(0,T)` norms squares, sums and takes a square root, so no countable Minkowski inequality is
ever needed -- and in particular `LandauDamping/Base/CountableMinkowskiL2.lean` is not a
dependency of this subtree.

The `[0,infinity]` choice is `run_acceleration.md` section 3.4's rule. It is what lets
`thm:P10-resolvent-bound`(ii) carry no integrability hypothesis at all: finiteness of the right
side *implies* the left side's inner integral converges, and that implication is stated separately
as `thm:P10-resolvent-bound`(i).

## Downstream users
`Bound.lean` (`Nb_resConv_le`, `integrableOn_resolvent_mul`) and `Reduction.lean`
(`Nb_eq_Rho_eps`, `reduction`, `reduction_Rho_eps`).

## Compatibility notes
The landed `LandauDamping.Rho_eps` makes the opposite representation choice --
`Real.sqrt of (lintegral).toReal`, a real with a junk `0` on the divergent branch. That is still
the only representation seam, and `Nb_eq_Rho_eps` is still the bridge.

*This section previously continued: "**and** the opposite index-set choice, summing over all of
`Z^d` including `k = 0`. `NbAll` exists solely so that the bridge `Nb_eq_Rho_eps` can be stated."*
**Obsolete as of 2026-08-15 (P14 repair R2):** `Rho_eps` is now indexed by the punctured lattice,
the same `kstar` as `Nb`, so `Nb_eq_Rho_eps` is stated at `Nb` and `NbAll` is no longer what it
bridges to. `NbAll` and `Nb_le_NbAll` are kept, and their consumers are now
`LandauDamping.Rho_epsAll_le_Rho_eps_add_zeroMode` / `zeroModeRho_le` in `Reduction.lean`, which
record exactly what the pre-repair all-modes quantity was and what the zero mode contributed to
it. See `Reduction.lean`'s page and `_formalization/deferrals.yaml#LBL-P07-F4`.

`Volterra.XnormSq` / `Xnorm` in the adjacent `DensityDecayTransfer` tree also sum over the
punctured lattice, so the Volterra surface is now uniformly punctured; the repository previously
carried both conventions inside it.

## Deferred tasks
None. The index-set convention was `LBL-P07-F4`; its Lean-side half is settled in favour of the
punctured lattice (P14 repair R2) and the entry stays open only for reading the convention off
P01's tex. The `[0,infinity]`-to-real bridge is `MATH-P09-carrier-seam`, partially resolved by
`Nb_eq_Rho_eps`.
