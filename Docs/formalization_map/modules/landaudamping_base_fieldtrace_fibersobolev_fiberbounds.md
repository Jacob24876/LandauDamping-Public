---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/FiberBounds.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.FiberBounds
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
alignment:
  - label: lem:P00A-continuous-fibers
    declaration: densityTrace_wellDefined
    status: proved
    divergence: the packet's lemma has two clauses and this row carries only the
      first, the continuity of the fibre. Its quantitative second clause carries its
      own label (the fiber-Wq2 estimate) and is not formalized yet — that arrives with
      M008.g/h. Stated on EuclideanSpace rather than the source's
      sup-normed X n, which is where densityTrace actually evaluates; the transfer is
      legitimate because the re-norming is a homeomorphism, so this is the same fact
      stated where it is usable. The hypotheses are the M008.a data bundle, which adds
      fibre measurability to the packet's bare "h in L2" — a recorded regularity
      hypothesis, since the coefficient field downstream supplies an Lp
      representative. RE-PROVED in the P11 slice-3 repair, statement unchanged: the old
      route was contDiff_Jeps (C-infinity from contDiff_convKernel), which needs the fibre's
      inner factor to be L1; the repaired fibre convolves the bare L2 coefficient, so the new
      route is HeatConv.continuous_convHeat, dominated convergence with a locally uniform
      Gaussian dominator. It yields continuity only. The fibre is still C-infinity in truth;
      that is no longer proved anywhere.
tags:
  - field-trace
  - fiber-bound
  - young-inequality
  - sobolev
  - continuity
  - density-trace
  - d1-quarantine
  - landau-damping
---

# Per-derivative `L²` bounds and the fibre regularity bundle

P00A's `M008.e` and `M008.f`, **as they stand after the P11 slice-3 repair.** Five of the
thirteen declarations that arrived with Phase 4 Stage 5 slice 6 were retired there
(`iteratedCoordDerivX_JepsX_eq_youngConv`, `integrable_iteratedCoordDerivX_JepsX`,
`memLp_iteratedCoordDerivX_JepsX`, `eLpNorm_iteratedCoordDerivX_JepsX_le`,
`regularized_fiber_S3RegX`); the module's own docstring carries the disposal note and the
Tonelli counterexample, and the `superseded` row above carries the summary.

What remains is the pullback vocabulary, the three `S_ε` transfers, and **the closure of debt
`D-2`** — still closed, by a different proof.

## Main definitions

- `JepsX` — the regularized fibre pulled back to `X n`, where the derivative calculus lives.
- `SepsX` — the `S_ε` fibre, likewise.

## Main theorems

- `hemb_xToEuclidean` — the measurable-embedding witness, `private`, used by the transfers below.
- `integrable_SepsX`, `memLp_SepsX`, `eLpNorm_SepsX_eq` — the three transfers of `M008.a`'s
  fibre facts along the measure-preserving re-norming. No new analysis; `eLpNorm_SepsX_eq` is
  what lets the `S1` bound be used verbatim on the `X n` side **with no constant**.
- `densityTrace_wellDefined` — **`lem:P00A-continuous-fibers`, and the closure of `D-2`.**
- `continuous_densityTrace_fiber` — the trace as a continuous function of `t`, naming
  `densityTrace` explicitly so a reader need not reassemble the composition.

## How the four milestones combine

The `S2` bound is a short calculation once the pieces are in place, and that is precisely the
point of the preceding work:

`M008.d` puts the derivative on the kernel · the change of variables puts it in Young form ·
`M008.b` makes the kernel derivative `L¹` with norm `thetaDerivL1 ε α` · `M008.c` turns
`L¹ ∗ L² → L²` · `M008.a`'s `S1` bound supplies the Gaussian lattice factor.

**The Gaussian lattice factor survives every step**, which is the reason the chain was built this
way: it is what will beat the `-i k` prefactor's polynomial growth when the field series is summed
in `M010`.

## What `D-2` closes, and where

Since Stage 4, `densityTrace` has been a definition with **no analytic justification** — nothing
said the fibre `η ↦ Ĵ_ε h_k(η)` was continuous, which is what makes the pointwise evaluation "an
honest pointwise value, not a distributional trace" (the packet's phrase, and its first
substantive claim about the object). `densityTrace_wellDefined` supplies it.

**Stated on `EuclideanSpace`, not the source's `X n`**, because that is where `densityTrace`
actually evaluates: `densityTrace ε a t k = Jeps ε a k (t • latticeToEuclidean k)`, argument in
`E`. The transfer is legitimate because the re-norming is a **homeomorphism**, not merely
measure-preserving — the stronger property, and the one this needs. So this is the same fact,
stated where it is usable, rather than a weakening.

**One clause of two.** `lem:P00A-continuous-fibers` in the packet bundles continuity with a
quantitative `W^{q,2}` estimate. That estimate has its own label, `eq:P00A-fiber-Wq2`, and is
**not** formalized yet — it needs `M008.g`/`M008.h`. This page's row covers continuity only, and
the divergence field says so.

## Downstream users

`M009` (`densityTrace_bound`) — which after the repair does **not** go through this module at
all: it reads `HeatConv.norm_Jeps_le` directly. `M008.g`'s aggregate and `M008.h`'s two-factor
form were retired with the derivative chain.

## Compatibility notes

- Imports `Mathlib` and the slice-5 `ConvSmoothness` and slice-4 `YoungConvolution` modules.
- **`JepsX`/`SepsX` name the pullbacks once**, so the `M008.e` statements read as they do in the
  source rather than carrying `xToEuclidean` inline. This is the vocabulary slices 4–5 established
  and should be reused by `M008.g` onward.
- **`latticeFreqSq k` becomes `latticeNorm k ^ 2`**, per the standing norm trap.
- `memLp_SepsX` uses Mathlib's `MemLp.comp_measurePreserving`; the first hand-rolled attempt
  (measurability plus an `eLpNorm` rewrite) was replaced once that lemma was located.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 2637–2828 at
  TestProject tag `phase4-reference` (`d806e17`), modulo the pullback vocabulary and the move of
  `densityTrace_wellDefined` to `E`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`eq:P00A-fiber-Wq2` is not formalized** — the quantitative half of
  `lem:P00A-continuous-fibers`, needing `M008.g`/`M008.h`. It is the remaining slice-6 work,
  together with `M009`'s `densityTrace_bound` (`cor:P00A-density-trace-bound`) and `M013`'s
  linearity.
- **Not a promotion candidate**: every statement mentions `Jeps` or `Seps`. Logged in the
  promotion ledger's rejected table by implication with `SymbolBound`.
