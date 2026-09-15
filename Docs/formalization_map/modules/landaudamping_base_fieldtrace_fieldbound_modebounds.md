---
module_path: LandauDamping/Base/FieldTrace/FieldBound/ModeBounds.lean
import_path: LandauDamping.Base.FieldTrace.FieldBound.ModeBounds
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
tags:
  - field-trace
  - field-bound
  - field-coefficient
  - kernel-decay
  - summability
  - d1-quarantine
  - landau-damping
---

# The per-mode field-coefficient bound and its summable majorants

P00A's `M010.c`/`M010.d`. Nine declarations, arriving with Phase 4 Stage 5 slice 7. **No P00A
labels**: `M010.c`/`M010.d` are steps inside the proof of `prop:P00A-field-WNinf-x`, which slice 8
carries, and the kernel-decay assumption `eq:P00A-W-assumption` is a *hypothesis* rather than a
theorem, so it gets no `alignment:` row here or anywhere -- as the Stage-5 blueprint's label table
already records.

## Main definitions

- `coeffMajorant` -- the packet's `Phi`, the `k`-dependent factor
  `|k|^{-gamma_W} (1+|k|)^{-q} e^{-c eps^2 |k|^2}`.
- `fieldFrechetMajorant`, `fieldCoordMajorant` -- `Phi` times the single-mode derivative bound of
  order `m`, in the Frechet and coordinate normalizations respectively.

## Main theorems

- `coeffMajorant_def`, `coeffMajorant_nonneg` -- unfolding and positivity.
- `coeffFieldMode_le` -- **`M010.c`**, the per-mode bound from the three inputs.
- `coeffFieldMode_bound` -- the same with the `L3` constants existentially threaded.
- `summable_coeffMajorant_mul_pow` -- **`M010.d` core**, `sum_k Phi(k) |k|^m < infinity` for every
  `m`, over the **full** lattice.
- `summable_fieldFrechetMajorant`, `summable_fieldCoordMajorant` -- the two named majorants are
  summable.

## `M010.c`: three inputs, one product

`Ehat_eps[h](t,k)_j = -i k_j What(k) rhohat_eps[h](t,k)` (`D8`, `fieldCoeff`), so the modulus is a
product of three factors, each bounded separately:

| factor | bound | source |
|---|---|---|
| `\|k_j\|` | `<= \|k\|` | `abs_intCast_le_latticeNorm`, slice 7 |
| `‖What(k)‖` | `<= C_W \|k\|^{-(1+gamma_W)}` | **`eq:P00A-W-assumption`**, the hypothesis `hW` |
| `‖rhohat_eps‖` | `<= C_L3 (1+\|k\|)^{-q} e^{-c eps^2 \|k\|^2} ‖h‖` | **`L3`**, slice 6c |

The only algebra is the weight collapse `|k| . |k|^{-(1+gamma_W)} = |k|^{-gamma_W}`, valid off the
origin where `|k| >= 1` -- which is also the only place `k != 0` is used. `1 <= Cdim d` may then be
inserted for free, because `k != 0` forces `d >= 1`.

**`eq:P00A-W-assumption` stays a hypothesis.** The packet states kernel decay as an assumption;
nothing in this repository constructs a `What` satisfying it, and inventing one would be the wrong
kind of faithfulness. `hW` is kept literal (`Q-LA-4`).

## `M010.d`: the majorant survives any number of derivatives

Differentiating the field series `m` times multiplies the `k`-th term by at most `|k|^m` (coordinate)
or `(sqrt d |k|)^m` (Frechet), so slice 8 needs `sum_k Phi(k) |k|^m < infinity` for every `m`. That
is `L4` at `a = 0`, `b = m - gamma_W`: **the Gaussian does not care how large `m` is**, and the
`(1+|k|)^{-q} <= 1` factor is simply dropped into the comparison.

Note which way the origin goes. `L4` is stated on the **punctured** lattice, because
`|k|^{-gamma_W}` is singular there for positive `gamma_W`; the majorants here are summable over the
**full** lattice, a single point being a finite set (`Set.Finite.summable_compl_iff`). Both are
correct, and the `k = 0` value of `coeffMajorant` is junk (`0^{-gamma_W} = 0` in Mathlib's `rpow`)
and harmless.

## Migration notes

- **`|k| = latticeNorm k`** throughout, and the Gaussian factor is spelled
  `-(c * eps ^ 2) * latticeNorm k ^ 2`, matching `densityTrace_bound` and `L4`. **This removes the
  source's `hExp`/`hrsq` shape conversions from every proof in the file** -- the source pays a `have`
  in `summable_coeffMajorant_mul_pow` purely to move between `-(c eps^2 r^2)` and
  `-(c eps^2) . lfsq`.
- **`coeffFieldMode_bound` carries the `M008.a` data bundle** (fibre measurability and
  `MixedCoeffL2`) because slice 6c's `densityTrace_bound` does; the packet writes only `h in L^2`.
- **`_hk` in `coeffFieldMode_bound` is named with an underscore** even though the proof uses it:
  the binder does not occur in the quantified statement's body, which is what the unused-variable
  linter measures. It is genuinely required by `coeffFieldMode_le`.
- `hε`, `hq` and `T` are consumed only through `densityTrace_bound`, exactly as in the source.

## Downstream users

Slice 8 entirely. `coeffFieldMode_bound` is the per-mode input to the `W^{N,inf}_x` assembly, and
the two summable majorants are the hypotheses of Mathlib's `contDiff_tsum` and `fderiv_tsum_apply`
that make termwise differentiation of the field series legitimate.

## Compatibility notes

- Imports `Mathlib`, slice 7's `LatticeSummability` and `ModeDerivatives`, and slice 6c's
  `DensityTraceBound`.
- **The constant inherits slice 6b's `c_d`-free `CepsHonest`** through `densityTrace_bound`, so a
  reader comparing against the source will find one `(sqrt c_d)^{-1}` fewer. It is `1` in this
  framework, not dropped.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FieldBound.lean` lines 474-724 at
  TestProject tag `phase4-reference` (`d806e17`), modulo the deviations above.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Not a promotion candidate**: every statement mentions `fieldCoeff`, `densityTrace` or the
  packet's kernel-decay assumption.
