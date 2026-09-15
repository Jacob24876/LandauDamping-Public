---
module_path: LandauDamping/Limit/DatumMollifier.lean
import_path: LandauDamping.Limit.DatumMollifier
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: datumGevreySSum
    status: partial
    divergence: "Transcribes only the *datum functional* displayed inside `thm:MV`
      (`cleanLD.tex:124-125`), `eps := sum_{|alpha| <= m} ||e^{lam1 <grad_{x,v}>^s}(v^alpha
      h_in)||_{L^2}`, and only on the mixed-coefficient side: the physical `L^2` norm is replaced
      by `sqrt(weightedCoeffSq (sobolevGevreyWeight 0 lam1 s) .)` on a `MixedCoeffField`, the
      velocity moments are the carried family rather than constructed from a physical `h_in`, and
      the index set is the landed `multiIndexLeDeg d (Nat.floor P.m)` rather than the source's
      integer range `|alpha| <= m`. Nothing of `thm:MV`'s conclusion is claimed here."
tags:
  - landau-damping
  - gevrey
  - regularization
  - initial-data
---

# R2 Stage 1 — the datum mollifier and its two norms

## Main definitions

- `mollifyDatum`, `mollifyGevConst` — the mollified datum family `f_in^delta := S_delta f_in` (the landed `FieldTrace.Seps` applied moment-by-moment, at a `delta` unrelated to the equation's `eps`), and the explicit `delta`-dependent envelope constant `G * exp(lam^2/(4 delta^2))`.
- `datumGevreyS`, `datumGevreySSum` — `cleanLD.tex:124-125`'s datum functional on the coefficient side: `sqrt(weightedCoeffSq (sobolevGevreyWeight 0 lam1 s) .)` at one multi-index, and its sum over `multiIndexLeDeg d (Nat.floor P.m)`. At the source's exponent `P.s`, and with **no** Sobolev factor — unlike `gevreyNormSharp`, which is what the construction actually spends.

## Main theorems

- `mollifyDatum_apply`, `norm_Seps_eq`, `norm_Seps_le_self` — the pointwise reading of the mollifier and the two facts every bound below starts from: `|S_delta c| = sigma_delta |c|` and `sigma_delta <= 1`.
- `mollifyGevConst_nonneg`, `mollifyGevConst_pos` — positivity of the envelope constant.
- `exp_rpow_mul_sepsSymbol_le` — **the analytic core of item 1**: `e^{lam <k,eta>^p} sigma_delta(k,eta) <= e^{lam^2/(4 delta^2)}` for `0 <= lam`, `p <= 1`, `delta != 0`. Two steps: `<k,eta> >= 1` with `p <= 1` gives `<k,eta>^p <= <k,eta>`, then `lam r - delta^2 r^2 <= lam^2/(4 delta^2)` is `(2 delta^2 r - lam)^2 >= 0`. This is where `LDParameters.hsstar` (`s_star <= 1`) is spent; the bound is false at `p > 2`.
- `gevBound_Seps_of_norm_le`, `gevBound_sstar_mollifyDatum` — **item 1**: a bare sup bound on `c` already gives `GevBound lam p (mollifyGevConst lam delta G) (Seps delta c)` at the *larger* exponent `p <= 1`; at the datum family this is `GevData.hingev`'s shape, `GevBound P.lam1 P.sstar (Gin * exp(P.lam1^2/(4 delta^2)))`, from the public exponent-`P.s` envelope. The constant is finite for every `delta != 0` and blows up as `delta -> 0`, which is the intended shape.
- `weightedCoeffSq_Seps_le`, `weightedCoeffSq_Seps_antitone`, `weightedCoeffSq_Seps_ne_top` — **item 2, in weight-agnostic form**: `S_delta` is a contraction at *every* weight, with constant `1` and no hypothesis on `delta`; the family is antitone in `delta^2`, so the unmollified quantity is its supremum; and finiteness transfers.
- `datumGevreyS_nonneg`, `datumGevreyS_Seps_le`, `datumGevreySSum_mollifyDatum_le` — **item 2 at the source's own functional**: `eps(f_in^delta) <= eps(f_in)` for every `delta`, with constant `1` and no degradation as `delta -> 0`. This is the load-bearing uniform-in-`delta` fact Stage 1 owed, and it is proved monotonically rather than up to a constant.
- `gevreyNormSharp_Seps_le`, `gevreyNormSharpAt_Seps_le`, `smallData_mollifyDatum` — the same contraction at the fixed or parameterized sharp radius, and hence `SmallDataAt` at the *same* budget `eps0` for every `delta`. True, but see below: it presupposes the unmollified datum already satisfies the corresponding smallness predicate. Both track the 2026-09-04 retype to `P.s`.
- `datumGevreyS_le_gevreyNormSharp` — **the measured obstruction**: `datumGevreyS P a <= gevreyNormSharp P a`, because `<k,eta> >= 1` and `sigma+b+5 >= 0` make the sharp weight pointwise larger. Rewritten 2026-09-04: both sides now sit at the same Gevrey exponent `P.s`, so the whole gap is the Sobolev factor `<k,eta>^{sigma+b+5}` the source's `eps` does not carry, and the proof is `CylinderFourier.sobolevGevreyWeight_mono_sigma` alone. The comparison exists and still runs the wrong way for the route.

## Mathematical role

Stage 1 of `_formalization/r2_datum_mollification.blueprint.md`. The public datum of `thm:MV` is
measured at Gevrey exponent `s`; the landed construction wants it at `s_star > s`. The blueprint's
plan was to mollify the datum into an `s_star`-regular family `f_in^delta`, run the unmodified
construction at each `delta`, and pass `delta -> 0`. This module builds that family out of the
existing `FieldTrace.Seps` machinery — no new multiplier was needed — and proves the two facts
Stage 1 owed: the manufactured `s_star` envelope at an explicit finite constant, and the
uniform-in-`delta` (indeed monotone, constant `1`) bound on the Gevrey-`s` norm.

## Downstream users

None yet. Stage 2 of the R2 blueprint was to consume `gevBound_sstar_mollifyDatum` at
`Limit.GevData.hingev` and `datumGevreySSum_mollifyDatum_le` as the uniform bound; see the
compatibility note before doing so.

## Compatibility notes

**2026-09-04: the datum-threshold gap this file was built for was closed elsewhere, and the reason
this file could not close it is sharper than the norm-direction obstruction below.** R2 Stage A went
looking for the mollified datum to supply `Limit.InitialClass`'s `s*`-typed fields to
`Density.Nb_Hin_le`. Item 11b (`FieldTrace.tsum_fiber_sup_le`) consumes `hvelin`, `hregin` and
`hL2in` — no `GevBound`-shaped field at all, so `gevBound_sstar_mollifyDatum` supplies nothing that
consumer needs. `hvelin`/`hL2in`/`hbddin` do transfer to `S_delta c` for free by
`norm_Seps_le_self`; `hregin` does not, because `FieldTrace.S3RegX q g` bundles `Integrable`/`MemLp`
of every iterated coordinate derivative of order `<= q`, and multiplying by the Gaussian symbol (or
by any weight ratio) changes those through Leibniz — a Faa-di-Bruno development, not a free
domination, in either direction. The gap was closed instead by running the whole `N_b[H^in]` chain
at `P.s` and moving `InitialClass.hregin` with it, which needs no mollifier and no constant; see
`landaudamping_gevrey_density_initialnb.md`. Nothing in this file is retracted — its statements are
true and are the datum-side half of any regularize-construct-limit argument — but a future packet
should not re-attempt the mollifier for *this* consumer.

**What Stage 1 measured about Stage 2 — the exponent half of this is now HISTORY, the Sobolev half
is not.** As recorded on 2026-09-03, the blueprint's premise was that the construction's
*quantitative* datum input is the Gevrey-`s` norm, and it was not: `SmallData`'s norm
`LandauDamping.gevreyNormSharp` sat at `s_star`. It no longer does — the 2026-09-04 retype
(`Gevrey/InitialBounds.lean`) moved it to `P.s`, and this module's `gevreyNormSharp_Seps_le`,
`smallData_mollifyDatum` and `datumGevreyS_le_gevreyNormSharp` were repaired to match (they had been
left broken by that retype).

What remains is narrower and still blocks the blueprinted route: the source's displayed `eps`
carries **no Sobolev factor** and `gevreyNormSharp` carries `<k,eta>^{sigma+b+5}`, so
`datumGevreyS_le_gevreyNormSharp` still points the wrong way, and `eps0` is still both compared to
`epsStarAt` and returned in the conclusion `Rho_eps <= 2 K_rho eps0`. Mollification cannot repair
the direction, for the reason it never could: `weightedCoeffSq_Seps_le` bounds the mollified
quantity by the *unmollified* one and `weightedCoeffSq_Seps_antitone` says that is exactly the
supremum of the mollified family, so no multiplier tending pointwise to `1` can manufacture decay
the datum does not have. Recorded on `MATH-MAIN-same-exponent`.

## Deferred tasks

None owed by this module. `MATH-MAIN-same-exponent` was **closed 2026-09-04**, and not by this
route: the mollification blueprint's Stages 2-3 were never reachable (see the obstruction above),
and the repair that landed was the same-exponent radius-gap machinery plus a retype of the whole
datum-seeded carrier chain. The two lemmas here survive as the datum-side half of any
regularize-construct-limit argument, and as the recorded certificate that this route was measured
rather than assumed away.

## R12 Packet B closure note (2026-09-13)

The sharp-weight obstruction described above is historical for the final public path. SourceSmallData measures the source at polynomial order zero and the advertised radius; SharpRadius spends the strict surplus to datumRadius to absorb the polynomial factor, and SmallDataAt feeds the existing construction there. GlobalFourClause and PhysicalDatum use that route. The scattering rate is unchanged because only the datum radius was lowered; the evolution and scattering radii remain the existing public parameters. Higher equilibrium constants and the physical finite-data migration remain the separately recorded C/D work.
