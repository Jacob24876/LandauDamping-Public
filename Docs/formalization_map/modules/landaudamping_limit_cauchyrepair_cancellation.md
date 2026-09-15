---
module_path: LandauDamping/Limit/CauchyRepair/Cancellation.lean
import_path: LandauDamping.Limit.CauchyRepair.Cancellation
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15a-cauchy-repair
alignment:
  - label: eq:P15a-first-term-zero
    declaration: re_tsum_integral_shear_pairing_eq_zero
    status: partial
    divergence: "The source proves this by integrating `Phi . D_t |g|^2` by parts against the
      divergence-free identity, which on this carrier is unavailable -- no integration-by-parts
      lemma exists in either repository, and `RegularizedVP.ShiftedDivIBP` is a hypothesis rather
      than a theorem outside the P08 witness packet. The Lean proof is the equivalent Fourier-side
      involution argument: the map `(k,l) |-> (k-l,-l)` is an involution that fixes the streaming
      symbol (`Nonlinear.dtSymbol_shift`) and sends each pairing to minus its own conjugate, so
      every orbit contributes a purely imaginary number. It additionally carries absolute-convergence
      hypotheses that the source's `g, D_t g in L^2` supplies but does not state -- `hmeas`/`hint`
      licensing the `integral_tsum` exchange of the velocity integral with the lattice sum, and
      `habs` licensing the product-lattice reindex. All are simultaneously satisfiable (at `E = 0`
      every hypothesis holds and both sides are `0`), so the statement is not vacuous."
  - label: eq:P15a-exact-cancel
    declaration: re_inner_sobolev_shear_eq_re_inner_comm
    status: partial
    divergence: "The IDENTITY is the source's exactly -- nothing is estimated and no strength is
      lost -- but it is stated under nine hypotheses `lem:P15a-exact-cancel` does not carry, and one
      of them is mathematical rather than a convergence licence. (i) `hconj`, conjugate symmetry of
      the field coefficient, is the Lean form of the source's assertion that `Phi` is REAL-VALUED --
      which the source states as a fact, not a hypothesis. This repository cannot derive it
      (`MATH-P08-Wreal`: realness and evenness of `W-hat` are not carried by `ass:P00-potential`;
      `MATH-P08-conjsym-open`: a.e.-realness is not tied to conjugate symmetry), so GATE-B branch
      (beta) supplies it from two source-level facts via `bareFieldCoeff_conj`, and every consumer
      inherits it. (ii) Eight analytic licences the source's standing `g, D_t g in L^2` supplies but
      never states: `h1`, `h2` (item 6's pointwise summability at every `(k, eta)`, needed because
      Mathlib's `tsum` is the junk value `0` on the divergent branch, so splitting one `tsum` into
      two is FALSE without them, not merely unproved); `hmeas`, `hint`, `habs` (item 11's licences,
      at the rescaled field `sobolevMulCoeff q g`); and `hIA`, `hIC`, `hSC` (integrability of each
      half of the `eta`-integral and summability of the `k`-sum of the commutator half). The last
      three appear in NO blueprint item and arose in elaboration. All nine are simultaneously
      satisfiable -- at `E = 0` every hypothesis holds and both sides are `0` -- so the statement is
      not vacuous."
tags:
  - landau-damping
  - p15a
  - cancellation
  - conjugate-symmetry
---

# `LandauDamping/Limit/CauchyRepair/Cancellation.lean`

P15a Layer B: the **exact** cancellation of the top-order self-paired term. This is finding
`find:I`'s repair — the quantity the source feared was a derivative loss is exactly zero, and what
survives is only the commutator.

## Main definitions

- `shearPairingIntegrand`, `shearPairing` — the velocity integrand and its integral, the pairing
  `<g, E . D_t g>` at one pair of lattice modes `(k, l)`.
- `shearOrbit` — the involution `(k,l) |-> (k-l, -l)` on `LatticeVec d x LatticeVec d`, as an
  `Equiv`; it is its own inverse.
- `sobolevMulCoeff` — `<grad_z, grad_v>^q` on the coefficient carrier, i.e. the tex's substitution
  `g := <grad>^q w`.

## Main theorems

- `bareFieldCoeff_conj` — the field coefficient is conjugate-symmetric, `E(-l) = conj(E(l))`,
  derived from conjugate symmetry of the potential and of the datum. This is GATE-B branch (beta).
- `conj_dtSymbol` — `conj(p_j) = -p_j`: the streaming operator is anti-selfadjoint, because its
  symbol is `i` times a real number. One of the two signs the involution turns on.
- `shearPairingIntegrand_apply`, `shearPairing_apply`, `shearOrbit_apply`, `sobolevMulCoeff_apply` —
  unfolding lemmas.
- `shearPairing_orbit` — **the mathematical content**: `S(k-l, -l) = -conj(S(k,l))`. The shear
  translation is absorbed by `integral_sub_right_eq_self`, the streaming symbol is fixed by
  `Nonlinear.dtSymbol_shift` (the divergence-free identity), and the two sign flips come from
  `hconj` and `conj_dtSymbol`.
- `summable_tsum_shearPairing` — the row sums are summable, from the product-lattice majorant.
- `re_tsum_integral_shear_pairing_eq_zero` — `eq:P15a-first-term-zero`: the real part of the total
  pairing vanishes. Since the total equals minus its own conjugate, `x = -x`.
- `re_inner_sobolev_shear_eq_re_inner_comm` — `eq:P15a-exact-cancel`: after the split of
  `sobolevWeight_shearDot_dt_eq`, the only surviving quantity is the commutator.

## Mathematical role

`prop:P15-cauchy`'s Grönwall needs the top-order term `Re <(<grad>^q w), <grad>^q(Phi . D_t w)>` to
be controlled. Naively it loses a derivative. The repair is that it is **exactly zero**: the
`<grad>^q` symbol commutes past the shear up to the commutator (`sobolevWeight_shearDot_dt_eq`), and
the remaining self-paired term is purely imaginary by the involution above. So the derivative loss
of `find:I` is not merely bounded, it is absent — which is why the packet's headline estimate is a
commutator bound and nothing more.

The involution replaces an integration by parts. That substitution is the module's one recorded
divergence, and it is forced: `lem:P00-L2` (the source's integration-by-parts lemma) resolves to
nothing in this repository (blueprint finding M4), and `RegularizedVP.ShiftedDivIBP` is a hypothesis
outside the P08 witness packet. The landed `RegularizedVP.l2_skew_cancellation` is cited by the
blueprint's reuse table but deliberately **not used**: it is the `q = 0` physical-side statement,
and the coefficient-carrier argument does not go through it.

## Downstream users

Blueprint item 29 (`lin_xlowNorm_le`, the `Lin(t)[h]` bound) and through it
`prop:P15a-cauchy-repaired`, both in the gated Layer H range that waits on `MATH-P10-regprofile`.

## Compatibility notes

- **Sesquilinearity**: Mathlib conjugates the **first** slot of `inner`. Both headline statements are
  written with `conj` on the left factor to match, which is the same convention as the tex's
  `<w, <grad>^q(Phi . D_t w)>`. Do not "fix" it.
- `bareFieldCoeff_conj`'s two hypotheses (`hWconj`, `hbconj`) are added rather than derived, and
  that is GATE-B branch (beta) rather than an oversight: register entry `MATH-P08-Wreal` records
  that realness and evenness of `W-hat` are hypotheses `ass:P00-potential` does not carry, and
  `MATH-P08-conjsym-open` that a.e.-realness is not tied to conjugate symmetry. **This is that
  entry's first live consumer**, which its trigger asks for. Item 10 carries no source `label:`, so
  it takes no `alignment:` row; the `weaker` note lives in its docstring.
- Item 11's hypotheses are stated in the exact shape `MeasureTheory.integral_tsum` and
  `Summable.tsum_prod` consume, rather than in the blueprint's placeholder shape
  (`hE : Summable fun l => sum_j ||E l j||`, `hg : forall k, MemLp (g k) 2`). That is deliberate:
  `MemLp (g k) 2` says nothing about the *shifted* fibres the sum ranges over, and the exchange needs
  `sum'_l int^- ||.||_e != top` rather than an `l^1` bound on `E`. `hE` and `hg` are not carried,
  being unnecessary once the three licenses are held.
- **Item 12 carries three licenses that appear in no blueprint item**: `hIA`, `hIC`, `hSC`. They
  arose in elaboration and are what splits the `eta`-integral and the `k`-sum into their two halves
  (integrability of each half, then summability of the commutator half's `k`-series). They are now
  in the declaration's divergence row rather than only in its docstring; the row previously read
  `status: proved`, which was wrong on nine counts and is corrected here. **The mathematical one is
  `hconj`** — the source asserts realness of `Phi` as a fact, this repository takes it as a
  hypothesis, and every consumer of item 12 inherits it.
- Nothing here is routed through `RegularizedVP.ShiftedDivIBP` or
  `Gevrey/Nonlinear/Witness/Drift.lean`'s `shiftedDivIBP_packet`, per the blueprint's Risks section:
  that packet discharges the IBP gate only for the finite-mode Schwartz datum at `P = 2 pi` and
  carries `0 < d`.

## Deferred tasks

None in this module.
