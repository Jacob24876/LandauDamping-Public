---
module_path: LandauDamping/Gevrey/Nonlinear/Main/Mismatch/Summands.lean
import_path: LandauDamping.Gevrey.Nonlinear.Main.Mismatch.Summands
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - gevrey
  - trilinear
  - gaussian-regularizer
  - multi-index
  - fourier-multiplier
  - ennreal
  - asymptotics
---

# P08 slice 11c -- one `beta`-summand of `lem:P08-S`, either half

`Main/Mismatch/Cores.lean` bounds a *single pairing*. `S^out` and `S^in` are sums over the punctured
`{0 /= beta <= alpha}` whose `beta`-summand is **not** a single pairing: `eq:P08-vaLg` splits the
transport image into one transport term and `d` field terms. This module is that splitting and the
two per-`beta` bounds it produces.

It carries **no `alignment:` row of its own.** The labelled statements are `lem:P08-S`
(`eq:P08-Sout`, `eq:P08-Sin`), recorded on
`landaudamping_gevrey_nonlinear_main_mismatch_sums.md`; everything here is interior to that proof,
the same convention `landaudamping_gevrey_nonlinear_decomposition_shearsum.md` follows. The one
labelled fact it *uses* rather than states, `eq:P08-vaLg`, is rowed against
`B_velocityMul_Lg_eq` on `landaudamping_gevrey_nonlinear_algebraic_steps.md`.

## Main theorems

- `Tsymbol_velocityMul_Lg_split` -- `eq:P08-vaLg` with the symbol multiplier `T_{pi_beta}` pushed
  through, `pi_beta = d^beta_eta sigma_eps`.
- `abs_inner_symbol_Sout_summand_le`, `abs_inner_symbol_Sin_summand_le` -- the two per-`beta`
  pairing bounds, one per slot.

## Mathematical role

### Where the two halves differ, and where they do not

`S^out` carries the symbol on the **transport image**, so `T_{pi_beta}` must be pushed *through*
`eq:P08-vaLg`'s splitting -- that is `Tsymbol_velocityMul_Lg_split`, one application of
`IsMultCoeff.sub_finset_sum_smul` after `isMultCoeff_comm` has moved `T_{pi_beta}` past `B`. The
commutation is the source's "`B` is a Fourier multiplier, hence commutes with the symbol",
**proved** rather than absorbed, exactly as `decomposition` proves it for its `beta = 0` term.

`S^in` carries the symbol on the **other** slot, so its splitting is `eq:P08-vaLg` itself with
nothing done to it, and `inner` is linear in slot two, so the Leibniz coefficients pass
unconjugated.

⚠️ **The slot is fixed by which argument of `inner` carries the symbol, never by a flag.** The
moduli agree, so a wrong slot builds clean -- the same hazard `Main/Mismatch/Cores.lean` records for
its four cores, and the reason those four are four theorems rather than one parameterized by a
`Bool`.

### Item 71 enters as its conclusion, and the composition stays checked

`Tsymbol_velocityMul_Lg_split` takes `eq:P08-vaLg`'s **conclusion** as the hypothesis `hstep`,
not item 71's ~30 primitive hypotheses per `beta`, which would be unworkable. That is the
`decomposition`/`hstep4` precedent, and it is safe here for the reason that precedent required:
item 74 produces `hstep` from `B_velocityMul_Lg_eq` itself, so the composition is compiler-checked
rather than asserted in prose. Audit 9's finding F1 was that an unchecked composition claim
survives a signature edit that breaks it; carrying the conclusion keeps this module free of the
`D_t` bundle, which it does not otherwise touch, without re-introducing that failure.

### The unregularized slot costs no `Gamma_m`

`lem:P08-V` pairs two `S_eps`-images, so both factors go through `lem:P08-vSeps-norm`. Each half of
`lem:P08-S` pairs one `S_eps`-image against `B u_gamma` with `u_gamma = v^gamma f_eps(t)`, and for
that slot `B u_gamma-hat` **is** a member of the `E`-family, bounded by `E(t)` with no expansion.
The statements still read `Gamma_m^2`, because `1 <= Gamma_m` and the source's display carries
`Gamma_m^2`; the proof spends the second factor only through `one_le_GammaConst`.

## Downstream users

`Gevrey/Nonlinear/Main/Mismatch/Sums.lean` -- `abs_Sout_le` and `abs_Sin_le` sum these over the
punctured `Finset.Iic alpha`. There is no other consumer.

## Compatibility notes

The `(1 + |.|)` weight is `1` for the transport term and `|.|` for the `d` field terms, of which
only `|.|` many are nonzero -- the Leibniz coefficients `gamma_j` summing to `|gamma|`. The two
summand theorems therefore carry `(1 + |gamma|)` and `(1 + |alpha|)` respectively, and that
asymmetry is the source's; see `Sums.lean` and `Assembly.lean`'s `sum_Sin_add_sum_Sout_eq`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`. Covered transitively by the `#print axioms` probes on
  `abs_Sout_le` and `abs_Sin_le` in `Meta/AxiomsAudit.lean`; this module declares nothing carrying a
  source label, so it has no probe of its own.
- **Conditional in the sense of `MATH-P08-decomp-nonvacuity`**: the naming, coefficient and
  regularity relations are hypotheses, and nothing in either repository exhibits them jointly at
  `f_eps(t)`.
