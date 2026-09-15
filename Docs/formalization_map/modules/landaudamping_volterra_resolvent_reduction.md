---
module_path: LandauDamping/Volterra/Resolvent/Reduction.lean
import_path: LandauDamping.Volterra.Resolvent.Reduction
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: p10-density-volterra-reduction
alignment:
  - label: eq:P10-Nb-P01
    declaration: Nb_eq_Rho_eps
    status: proved
  - label: rem:P10-tonelli
    declaration: Nb_eq_Rho_eps
    status: proved
    divergence: the interchange of the mode sum with the time integral, which is the whole
      content of the identity — `lintegral_tsum` on a nonnegative integrand, plus distribution of
      `ENNReal.ofReal` over the product and the square-root/`toReal` commutation.
  - label: ass:P10-resolvent
    declaration: ResIdent
    status: proved
    divergence: clause (ii) only, the resolvent identity `eq:P10-resolvent-identity`, stated a.e.
      on `(0,infinity)` and only at nonzero modes. Clause (i) is `Volterra.Resolvent.ResDecay` in
      `Transfer.lean`. The mirrored form `R = K + K * R` is equivalent by `causalConv_comm` and is
      deliberately not a second hypothesis (`rem:P10-mirror`).
  - label: prop:P10-volterra
    declaration: volterra_solve
    status: proved
    divergence: measurability of each resolvent mode slice is an added hypothesis, which the
      source leaves implicit and without which `IntegrableOn` — and hence the Lean statement —
      cannot hold. The a-priori hypothesis that each density mode slice is `L^1((0,T])` is
      **retained** as the source states it (`rem:P10-circularity`); it is not derivable from
      finiteness of the datum's functional.
  - label: cor:P10-reduction
    declaration: reduction
    status: proved
  - label: cor:P10-reduction
    declaration: reduction_Rho_eps
    status: proved
  - label: def:P10-Kern
    status: not-formalized
    divergence: the linear Volterra kernel and its bounded-on-`[0,T]` corollary are blueprint
      items 15-16, an optional second slice that is usable now and blocked by nothing; they were
      not landed in this packet. Every Layer-A and Layer-C statement carries the kernel as a
      hypothesis rather than as this definition, so nothing here depends on it.
  - label: prop:P10-volterra-exact
    status: not-formalized
    divergence: Layer D of the source (the derivation of the Volterra equation from the
      regularized profile equation) is **refused, not deferred for convenience**: the equation it
      integrates has no concrete Lean realization, since `RegularizedVP.NLeps` is an abstract
      Banach-space vector field over opaque structure fields and nothing instantiates
      `RegularizedVP.ImportedRegularizedEstimates`. Register entry `MATH-P10-regprofile` carries
      the search that established this.
tags:
  - landau-damping
  - volterra
  - resolvent
  - bootstrap-quantities
  - harmonic-analysis
---

# The density reduction `cor:P10-reduction` (P10 Layer C.2)

## Main definitions
- `ResIdent` -- **`ass:P10-resolvent`(ii)**: the resolvent identity `R = K + R * K`, a.e. on `(0,infinity)` and per nonzero mode.
- `zeroModeRho` (namespace `LandauDamping`) -- `sqrt((NbSqMode P T rhohat 0).toReal)`, the zero mode's own contribution to the pre-2026-08-15 all-modes density quantity. It exists so that re-indexing `Rho_eps` loses nothing on the record.

## Main theorems
- `Nb_eq_Rho_eps` -- **`eq:P10-Nb-P01` / `rem:P10-tonelli`**: the repository's `LandauDamping.Rho_eps` is the `toReal` of the source's punctured functional `N_b`. Tonelli and nothing else.
- `integrableOn_resolvent_slice` -- `ass:P10-resolvent`(i) puts every mode slice of the resolvent in `L^1((0,T))`, the only property of the resolvent `prop:P10-volterra` consumes.
- `volterra_solve` -- **`prop:P10-volterra` / `eq:P10-C-solve`**: the Volterra equation is solved by the resolvent, per nonzero mode, a.e. on `(0,T]`.
- `NbAll_eq_Nb_of_zero_mode` -- a datum whose zero mode vanishes has `NbAll = Nb`.
- `reduction` -- **`cor:P10-reduction` / `eq:P10-reduction`**: `N_b[rho] <= (1 + C_res) N_b[H]`.
- `reduction_Rho_eps` -- **`cor:P10-reduction` at `Rho_eps`**: the same bound for the repository's landed bootstrap quantity. Unconditional as of 2026-08-15; it used to need an added `hzero : forall t, rho t 0 = 0`.
- `zeroModeRho_nonneg`, `Rho_epsAll_le_Rho_eps_add_zeroMode`, `zeroModeRho_le` -- all in namespace `LandauDamping`; the accounting for the discarded mode. `Rho_epsAll_le_Rho_eps_add_zeroMode` bounds the all-modes functional by `Rho_eps` plus `zeroModeRho`, and `zeroModeRho_le` bounds `zeroModeRho` by `e^{lambda(0)}` times the plain `<t>^b`-weighted `L^2((0,T])` norm of the zero mode.

## Mathematical role
Layer C's conclusion, and the packet's interface with P01. `reduction` is a pointwise triangle
inequality after multiplying by the nonnegative weight, then one `L^2(0,T)` triangle inequality
against the **majorant** `m_k * (weighted datum)` -- not against `R * H`, whose measurability is
never established and never needed -- then the mode-by-mode summation device of `Functional.lean`.
No countable Minkowski inequality is used anywhere.

`volterra_solve` is `Solve.lean` applied per mode after a single transport of the domain from the
half-open `(0,T]` to the open `(0,T)`; the two restricted measures are equal.

## Downstream users
None yet in this repository. P13's density bootstrap improvement is the intended consumer: its
constant `1 + C_res` depends only on `(C_R, gamma, s, sigma, b, lambda(0))`, so it is free of the
energy constant `K_Ener` and is compatible with the two-constant repair recorded as
`_formalization/deferrals.yaml#DEC-P09-twoK`.

## Compatibility notes
**The index-set seam was the substantive fidelity issue in this module, and it is now closed on
the Lean side.** *This section previously read: "The source's `N_b` sums over the punctured
lattice; the landed `LandauDamping.Rho_eps` sums over all of `Z^d`. For P07 and P08 that
divergence was a fortiori in the repository's favour. Here it is not: `cor:P10-reduction` bounds
its functional from above, and enlarging the index set enlarges the left-hand side, so
`Nb <= NbAll` is the wrong inequality and no `partial` row can repair it. ... Hence the two-branch
design: `reduction` at `Nb`, and `reduction_Rho_eps` at `Rho_eps` under one added hypothesis."*
That diagnosis was right and the repair follows from it. On **2026-08-15 (P14 repair R2)**
`LandauDamping.Rho_eps` was re-indexed to `{k : LatticeVec d // k /= 0}`, so `Rho_eps` and the
source's `N_b` are the same object, `Nb_eq_Rho_eps` lands on `Nb` directly, and
`reduction_Rho_eps` carries no added hypothesis. Two rows on this page moved from `partial` to
`proved` and their `divergence:` text was deleted rather than reworded. Register entry
`LBL-P07-F4`, narrowed to its tex-side half.

**What the old convention recorded, and where it went.** `NbAll` is still here and still means
what it meant; `Nb_le_NbAll` and `NbAll_eq_Nb_of_zero_mode` still hold. What was lost by shrinking
`Rho_eps` is exactly the zero mode, and that is now itemized:
`Rho_epsAll_le_Rho_eps_add_zeroMode` bounds `(NbAll).toReal` by `Rho_eps + zeroModeRho`, and
`zeroModeRho_le` bounds `zeroModeRho` by `e^{lambda(0)}` times the plain `<t>^b`-weighted
`L^2((0,T])` norm of `rhohat(.,0)` -- using `streamSymbolA P t 0 = e^{lambda(t)}` (the on-line
bracket at the zero mode is `1`) and `lambda(t) <= lambda(0)`.

**Signature note.** `Rho_epsAll_le_Rho_eps_add_zeroMode` carries a per-mode measurability
hypothesis `hmeas` that the blueprint's sketch did not list; it is not optional, since the
statement routes through `Nb_eq_Rho_eps`, i.e. through Tonelli.

`Nb_eq_Rho_eps` **partially resolves** `MATH-P09-carrier-seam`, which explicitly defers the
`[0,infinity]`-to-real bridge for `Rho_eps` and `Diss_eps`; the entry's `gevreyNormB`-versus-
`mixedL2` half is untouched and the entry stays open.

## Deferred tasks
- ~~`reduction_Rho_eps`'s `hzero` has **no witness in this repository**.~~ **Discharged by removal, 2026-08-15:** `hzero` was dropped from the statement when `Rho_eps` was re-indexed to the punctured lattice, so no zero-mean normalization is owed by anyone. The entry is kept struck through rather than deleted because four other pages cited it.
- Layer D (tex items 18-21) is refused: `_formalization/deferrals.yaml#MATH-P10-regprofile`.
- The linear kernel `def:P10-Kern` and the reduction instantiated at it (blueprint items 15-16) are an optional second slice, usable now and blocked by nothing.
- The index-set convention: `LBL-P07-F4` is **narrowed, not closed**. Its Lean-side half is executed here; what remains is that P01's tex still writes `ell^2_k` without naming a lattice, so the convention has not been read off the source. If P01 turns out to mean the full lattice, the Lean is what must change.
