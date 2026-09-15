---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/SymbolDeriv/SigmaDeriv.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.SigmaDeriv
namespace: GaussianSymbol
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: lem:P08-sigma-deriv
    declaration: abs_euclidCoordDerivFamily_sepsSymbol_le
    status: proved
    divergence: `eq:P08-sigma-deriv`, `|d^beta_eta sigma_eps(k,eta)| <= Sigma^{(|beta|)}
      <k,eta>^{-|beta|}` for all `eps > 0`, `k`, `eta`, `beta`. The `eps`-independence of
      `Sigma^{(n)}` that is the point of the lemma and of `rem:P08-P04-gap` is **type-level
      visible**: the constant is `SigmaConst d (sum_j beta_j)`, whose signature takes no `eps`
      argument at all. `d^beta_eta` is said as `CoordSobolev.euclidCoordDerivFamily`, the multi-index
      coordinate derivative read on `EuclideanSpace R (Fin d)`, which is the space `sepsSymbol`'s
      velocity-frequency slot lives on; that is a choice of carrier, not a narrowing.
  - label: eq:P08-sigma-split
    declaration: sepsSymbol_eq_mul_gaussian_smul
    status: proved
    divergence: the splitting `sigma_eps(k,eta) = e^{-eps^2(1+|k|^2)} e^{-|eps*eta|^2}`, stated with
      the second factor exhibited as a **dilation** `(fun z => e^{-|z|^2})(eps . eta)` of one fixed
      Gaussian rather than as `e^{-eps^2|eta|^2}`. That is the shape the chain rule consumes, and it
      is what makes the source's substitution `y = eps*eta` a chain rule rather than a
      reparametrisation. The splitting itself is `FieldTrace.sepsSymbol_factor` and is not re-proved.
  - label: eq:P08-sigma-chain
    declaration: abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian
    status: proved
    divergence: blueprint item 28, Step 4 of `lem:P08-sigma-deriv` -- the modulus of the exact
      identity in the row below, after taking absolute values and peeling half the Gaussian:
      `|d^beta_eta sigma_eps| <= kappa_beta eps^{|beta|} e^{-eps^2(1+|k|^2)/2} e^{-|eps*eta|^2/2}`.
      It is the step `lem:P08-H1` cites, and the citation is real:
      `Nonlinear.abs_mixedBracket_mul_euclidCoordDerivFamily_sepsSymbol_le` in
      `Gevrey/Nonlinear/VelocityNorm.lean` is exactly this bound rescaled to `u = eps<k,eta>`.
  - label: eq:P08-sigma-chain
    declaration: euclidCoordDerivFamily_sepsSymbol
    status: proved
    divergence: the exact identity `d^beta_eta sigma_eps = (-1)^{|beta|} eps^{|beta|}
      e^{-eps^2(1+|k|^2)} H_beta(eps*eta) e^{-|eps*eta|^2}`, an equality and not an estimate. The
      source verified this symbolically at `d = 1`, `|beta| = 3` (its machine-check item S2); here it
      is the composition of three proved identities, so the `eps^{|beta|}` is the dilation chain
      rule's exact factor rather than a computed coincidence.
tags:
  - field-trace
  - gaussian-regularizer
  - bracket-gain
  - multiplier-symbol
  - epsilon-uniform
  - harmonic-analysis
  - landau-damping
---

# `lem:P08-sigma-deriv`: each `eta`-derivative of `sigma_eps` gains a bracket, `eps`-uniformly

The regularizer symbol is the Gaussian `sigma_eps(k,eta) = e^{-eps^2 <k,eta>^2}`
(`FieldTrace.sepsSymbol`, which is `eq:P08-sigmaeps` on the nose), and `eq:P08-sigma-deriv` says
`|d^beta_eta sigma_eps| <= Sigma^{(|beta|)} <k,eta>^{-|beta|}` with `Sigma^{(n)}` depending only on
`(d, n)`.

## Main theorems

- `contDiff_gaussian_euclid` -- the `l^2` Gaussian is `C^inf`; discharges the smoothness side condition of every identity below.
- `sepsSymbol_eq_mul_gaussian_smul` -- **`eq:P08-sigma-split`**, in dilation shape.
- `euclidCoordDerivFamily_sepsSymbol` -- **`eq:P08-sigma-chain`**, the exact `eta`-derivative.
- `abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian` -- **Step 4's Gaussian form**, `|d^beta_eta sigma_eps| <= kappa_beta eps^{|beta|} e^{-eps^2<k,eta>^2/2}`.
- `abs_euclidCoordDerivFamily_sepsSymbol_le` -- **`lem:P08-sigma-deriv` / `eq:P08-sigma-deriv`**.
- `abs_euclidCoordDerivFamily_sepsSymbol_le_one` -- the multiplier-norm form `|d^beta_eta sigma_eps| <= Sigma^{(|beta|)}`.

## Mathematical role

The `eps`-independence is the whole content. `rem:P08-P04-gap`: the `|beta| = 1` case is available
in the weaker `O(eps)` *smallness* form `||[v_j, S_eps]|| <= eps sqrt(2/e)`, and that is worthless
downstream, because the commutator is always composed with `D_t S_eps`, whose norm is `O(eps^{-1})`;
the product is `O(1)` with no structure, and it gives nothing at all when the `eps`-dependence has
to cancel. What is needed is the **bracket gain** `<k,eta>^{-|beta|}` at fixed `eps`, which pays for
`D_t`'s loss `|eta - tk| <= <t><k,eta>` exactly, leaving `<t>` and no `eps`. The two statements are
genuinely different rather than two readings of one estimate: for `|beta| = 1` the symbol is
`-2 i eps^2 eta_j sigma_eps`, whose sup is `O(eps)` while `sup <k,eta> |2 eps^2 eta_j sigma_eps|` is
`O(1)`. Where that cancellation is cashed is `eq:P08-symbol-pays`, which names the packet's own
`jbr` and therefore stays in `Gevrey/Nonlinear/SymbolPays.lean`.

The route is short because three of its four inputs were already in this layer:
`FieldTrace.sepsSymbol_factor` is `eq:P08-sigma-split`;
`CoordSobolev.euclidCoordDerivFamily_comp_smul` (itself the `l^2` reading of
`FieldTrace.iteratedCoordDerivX_scaling`) is the chain rule at `y = eps*eta` and contributes exactly
`eps^{|beta|}`; and `Hermite.euclidCoordDerivFamily_gaussian` is `eq:P08-hermite`. Composing them
gives `eq:P08-sigma-chain` as an identity, after which everything is taking moduli. The rescaling
that produces the bracket gain is Step 4 of the source's proof verbatim: write
`eps^{|beta|} = R^{-|beta|}(eps R)^{|beta|}` at `R = <k,eta> >= 1`, apply
`mu_n = sup_{u>=0} u^n e^{-u^2/2}` at `u = eps R >= 0`, then
`kappa_beta mu_{|beta|} <= Sigma^{(|beta|)}`. The `eps` cancels identically at the first step and
never reaches the constant.

`abs_...le_gaussian` is kept as a named theorem rather than inlined because it, and **not**
`eq:P08-sigma-deriv`, is what `lem:P08-H1` needs: there the surviving `e^{-eps^2<k,eta>^2/2}` is what
absorbs an extra factor of `<k,eta>` at the price of one `eps^{-1}`.

## Downstream users

`Gevrey/Nonlinear/VelocityNorm.lean` (blueprint items 37 and 41), which uses
`abs_euclidCoordDerivFamily_sepsSymbol_le_one` as the multiplier bound `Sigma^{(|beta|)}` of
`lem:P08-vSeps-norm` and `abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian` for `lem:P08-H1`;
`Gevrey/Nonlinear/VelocityWeight.lean`, which uses `contDiff_gaussian_euclid` for the symbol side of
`eq:P08-vSeps`'s induction; `Gevrey/Nonlinear/SymbolPays.lean`, which cashes the bracket gain against
`lem:P08-Dt`; and `Gevrey/Nonlinear/Main/Mismatch/Cores.lean`, which consumes the multiplier-norm
form in `ENNReal`.

**`euclidCoordDerivFamily_sepsSymbol` has a second kind of consumer.**
`Gevrey/Nonlinear/Witness/HermiteNonvanishing.lean` reads `eq:P08-sigma-chain` for **nonvanishing**
rather than for a bound: every factor of the closed form but `H_beta` is an exponential or a power
of `eps`, so `d^beta_eta sigma_eps != 0` reduces to `H_beta != 0`. That is what closed
`MATH-P08-witness-Sin-nondegenerate`.

## Compatibility notes

**Relocated from `LandauDamping/Gevrey/Nonlinear/Regularizer.lean` on 2026-08-10, namespace
`LandauDamping.Nonlinear` -> `GaussianSymbol`** (`PROM-P08-sigmaderiv`, and the P08 source's own
flag F4). Six of that module's seven declarations moved; the seventh, `eq:P08-symbol-pays`, names
`jbr` and calls `Gevrey/Nonlinear/Regions.lean`, so it stayed behind as
`Gevrey/Nonlinear/SymbolPays.lean`. No statement and no proof changed. The namespace is deliberately
**not** `FieldTrace`, so that the whole `SymbolDeriv/` chain reads under one name; the objects are a
Gaussian symbol's derivatives, and only `sepsSymbol` itself is field-trace-owned.

**The derivative is said on the `l^2` carrier, and this is the resolution of the type seam recorded
as `MATH-P08-sigmaderiv-open`.** The P08 blueprint writes items 22, 23 and 28-31 as
`iteratedCoordDerivX beta (fun zeta => sepsSymbol eps k zeta) eta`, which cannot typecheck:
`CoordSobolev.coordDerivX` acts on the sup-normed `Geometry.X d` while `sepsSymbol`'s
velocity-frequency slot is `EuclideanSpace R (Fin d)`. The fix is
`CoordSobolev.euclidCoordDerivFamily` (`Base/CoordSobolev/Separable.lean`), the real-valued twin of
`Background.coordDerivFamily`. The two carriers are the same set with equivalent norms, so this is a
choice of *how to say* `d^beta_eta`, not a change of statement.

Consequently the declaration names here differ from the blueprint's
(`abs_iteratedCoordDerivX_eta_sepsSymbol_le*`): the names state the operator actually used, since
the blueprint's names embed `iteratedCoordDerivX`, which is precisely the operator that does not
apply.

## Deferred tasks

None. The source's own flag F4 -- that `lem:P08-sigma-deriv` belongs in P04 rather than P08 -- is
**paid** by this module's existence; `PROM-P08-sigmaderiv` is closed.

No `sorry`/`admit`/`axiom`.
