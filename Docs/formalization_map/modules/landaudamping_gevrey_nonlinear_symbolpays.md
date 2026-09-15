---
module_path: LandauDamping/Gevrey/Nonlinear/SymbolPays.lean
import_path: LandauDamping.Gevrey.Nonlinear.SymbolPays
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-symbol-pays
    declaration: abs_euclidCoordDerivFamily_sepsSymbol_mul_norm_sub_smul_le
    status: proved
    divergence: `|d^beta_eta sigma_eps(k,eta)| |eta - t k| <= Sigma^{(|beta|)} <t>` for `|beta| >= 1`,
      carrying the source's own restriction as the explicit hypothesis `hbeta : beta != 0`. That
      hypothesis is load-bearing, not decoration -- at `beta = 0` the left side grows like `<k,eta>`
      while the right is constant in `(k,eta)`, so the display is false there, and it is exactly what
      the step `<X>^{1-|beta|} <= 1` needs.
tags:
  - landau-damping
  - gevrey
  - gaussian-regularizer
  - bracket-gain
  - epsilon-uniform
  - asymptotics
---

# P08 slice 3b -- `eq:P08-symbol-pays`: one `eta`-derivative of `sigma_eps` pays for all of `D_t`

The single P08-owned consequence of `lem:P08-sigma-deriv`. The symbol bound itself is
`GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le` on
`landaudamping_base_fieldtrace_fibersobolev_symbolderiv_sigmaderiv.md`, where it belongs: it is a
statement about `FieldTrace.sepsSymbol`, an object the P04 field-trace layer owns. What is stated
here is the one place where the gain is cashed against a P08 object, namely the profile-derivative
loss `|eta - t k| <= jbr t <k,eta>` of `lem:P08-Dt`, whose `jbr` is a Landau-damping quantity of
`LandauDamping/Parameters.lean` and whose bound is `Gevrey/Nonlinear/Regions.lean`'s.

## Main theorems

- `abs_euclidCoordDerivFamily_sepsSymbol_mul_norm_sub_smul_le` -- **`eq:P08-symbol-pays`**: `|d^beta_eta sigma_eps(k,eta)| |eta - t k| <= Sigma^{(|beta|)} <t>` for `beta != 0`.

## Mathematical role

**This is the reason P08's velocity-weight mismatch terms are harmless**: the single bracket gained
from *one* `eta`-derivative of `sigma_eps` pays for the *entire* loss of the profile derivative
`D_t`, at the price of one `<t>` and with **no `eps`**. The two inputs are `eq:P08-sigma-deriv`
(gain `<X>^{-|beta|}`) and `lem:P08-Dt` (loss `|eta - tk| <= <t><X>`), and the residue is
`<X>^{1-|beta|} <= 1`, which is where `beta != 0` is spent.

## Downstream users

`Gevrey/Nonlinear/Main/Mismatch/Cores.lean`, whose `ofReal_abs_sepsDerivSymbol_mul_enorm_le` is
this bound read in `ENNReal` and is one of the four cores of `lem:P08-S`.

## Compatibility notes

**This module is what stayed behind when the rest of
`LandauDamping/Gevrey/Nonlinear/Regularizer.lean` was relocated to
`Base/FieldTrace/FiberSobolev/SymbolDeriv/` on 2026-08-10** (`PROM-P08-sigmaderiv`, and the P08
source's own flag F4). Six of that module's seven declarations moved and this one did not, because
it is the only one that is *not* purely about `sepsSymbol`: it names `jbr` and its proof calls
`norm_sub_smul_le_jbr_mul_mixedBracket` from `Gevrey/Nonlinear/Regions.lean`, and moving either of
those down would pull `LDParameters`-adjacent material into `Base/`'s import closure. The file was
renamed from `Regularizer.lean` to `SymbolPays.lean` in the same move, so that its name states what
it now contains. No statement and no proof changed.

The derivative is said as `CoordSobolev.euclidCoordDerivFamily` on `EuclideanSpace R (Fin d)`, for
the reason recorded on the `SigmaDeriv` page: the blueprint's `iteratedCoordDerivX` acts on the
sup-normed `Geometry.X d` and does not typecheck against `sepsSymbol`'s velocity-frequency slot.
The blueprint's name for this declaration is `sepsSymbol_mul_norm_sub_smul_le`.

## Deferred tasks

None. No `sorry`/`admit`/`axiom`.
