---
module_path: LandauDamping/Limit/Forcing/Commutator.lean
import_path: LandauDamping.Limit.Forcing.Commutator
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15a-cauchy-repair
alignment:
  - label: eq:P15a-exact-cancel
    declaration: re_inner_weight_shear_eq_re_inner_comm
    status: partial
    divergence: "The label's exact cancellation, stated at an ARBITRARY REAL WEIGHT `Psi` rather
      than at the Sobolev symbol `<k,eta>^q` the label fixes -- a strict generalization of the
      landed `Limit.re_inner_sobolev_shear_eq_re_inner_comm`, which is this statement at
      `Psi = <.,.>^q` (`Limit.weightMulCoeff_bracket_rpow` and `Limit.commCoeffW_bracket_rpow`
      record that identification by `rfl`). The IDENTITY is the source's exactly -- nothing is
      estimated and no strength is lost -- but it is stated under NINE hypotheses
      `lem:P15a-exact-cancel` does not carry, inherited verbatim from the order-`q` form and
      neither added to nor removed by the generalization. One is mathematical: `hconj`, conjugate
      symmetry of the field coefficient, is the Lean form of the source's assertion that `Phi` is
      REAL-VALUED, which the source states as a fact rather than a hypothesis; this repository
      cannot derive it (`MATH-P08-Wreal`, `MATH-P08-conjsym-open`) and `Limit.bareFieldCoeff_conj`
      supplies it from two source-level facts. The other eight are analytic licences the source's
      standing `g, D_t g in L^2` supplies but never states: `h1`, `h2` (pointwise summability of
      the split, needed because Mathlib's `tsum` is the junk value `0` on the divergent branch, so
      splitting one `tsum` into two is FALSE without them); `hmeas`, `hint`, `habs` (the licences
      of `Limit.re_tsum_integral_shear_pairing_eq_zero` at the weighted field
      `Limit.weightMulCoeff Psi g`); and `hIA`, `hIC`, `hSC` (integrability of each half of the
      `eta`-integral and summability of the `k`-sum of the commutator half). All nine are
      simultaneously satisfiable -- at `E = 0` every hypothesis holds and both sides are `0`, at
      every `Psi` -- so the statement is not vacuous. Additionally, the source argues on the
      physical side by integrating `Phi . D_t |g|^2` by parts against the divergence-free identity;
      that route is unavailable on this carrier and the Lean proof is the equivalent Fourier-side
      `shearOrbit` involution argument."
  - label: eq:P08-drift
    declaration: re_inner_symbolB_shear_eq_re_inner_comm
    source: p08-energy-nonlinear-commutator
    status: partial
    divergence: "The label's top-order transport cancellation at the Gevrey symbol `symbolB P t`,
      on the coefficient carrier -- the replacement for `Nonlinear.MainData`'s H7/H8/H10 block
      under GATE P21-A branch (beta) (`DEC-P21-forcing-carrier`). Narrower and differently shaped
      than the displayed label in three recorded ways. (i) The label is clause (ii) of
      `lem:P08-drift`, `<u, F . D_t u> = 0` for REAL-valued `u`; the Lean statement is the
      REAL-PART form -- the content of clause (i), `the pairing is purely imaginary` -- so it
      asserts `Re` of the top-order term vanishes and says nothing about its imaginary part. In
      exchange it needs NO realness of the paired function, i.e. the source's hypothesis
      `it:Ra`/`lem:P08-real`(iii) and the `MainData` field `hureal` (`MATH-P08-conjsym-open`) are
      removed by construction rather than discharged; `rem:P08-why-real` records that the source
      needs clause (ii) only because it bounds the MODULUS of the pairing, where the energy
      identity this feeds sees the real part alone. (ii) The identity carries an EXACT commutator
      remainder `Limit.commCoeffW (symbolB P t) t E g`, because the weight does not commute with
      the shear; the source's display has no remainder because it is stated before the weight is
      applied. (iii) It inherits verbatim the nine hypotheses of
      `Limit.re_inner_weight_shear_eq_re_inner_comm` -- one mathematical (`hconj`, the field's
      conjugate symmetry, `MATH-P08-Wreal`) and eight analytic licences -- which
      `lem:P08-drift` does not carry, and it is proved by the Fourier-side `shearOrbit` involution
      rather than by the source's integration by parts against `D_t . F = 0`."
tags:
  - landau-damping
  - p21
  - p15a
  - p08
  - commutator
  - cancellation
  - gevrey
  - coefficient-carrier
  - forcing
---

# `LandauDamping/Limit/Forcing/Commutator.lean`

P21 Part B, branch (beta), items Bbeta1–Bbeta5: the exact skew cancellation of
`Limit/CauchyRepair/Cancellation.lean` generalized off the Sobolev weight onto an **arbitrary real
weight function**, and specialized to the Gevrey symbol `symbolB`.

## Main definitions

- `weightMulCoeff` — multiplication of a coefficient field by a real weight `Psi`, generalizing
  `Limit.sobolevMulCoeff`.
- `commCoeffW` — the commutator coefficient `C_Psi[w]` at a real weight, generalizing
  `Limit.commCoeff`.

## Main theorems

- `weightMulCoeff_apply`, `commCoeffW_apply` — the defining equations, both `rfl`.
- `weightMulCoeff_bracket_rpow`, `commCoeffW_bracket_rpow` — the landed order-`q` objects ARE the
  `Psi`-forms at `Psi = <.,.>^q`, by `rfl`, so the two developments cannot drift apart.
- `weight_shearDot_dt_eq` — the bookkeeping split at a real weight: moving `Psi` inside the shear
  costs exactly the commutator. Generalizes `Limit.sobolevWeight_shearDot_dt_eq`.
- `re_inner_weight_shear_eq_re_inner_comm` — **`eq:P15a-exact-cancel` at an arbitrary real
  weight**: pairing `Psi g` against `Psi (Phi . D_t g)` leaves exactly the commutator, the
  top-order self-paired term having real part not merely bounded but ZERO.
- `re_inner_symbolB_shear_eq_re_inner_comm` — the same at `Psi := symbolB P t`, i.e.
  `lem:P08-drift` on the coefficient carrier.

## Mathematical role

GATE P21-A resolved to branch (beta): `eq:P08-main`'s bound is proved directly on the coefficient
carrier and `Nonlinear.MainData` is NOT inhabited. The only thing P08's `CylinderL2` apparatus --
the box lift `ulift`, the descent, and the drift gates `hIBP`, `hdecay`, `hper`, `hureal`,
`htransport` -- exists to produce is the exact skew cancellation of `lem:P08-drift`.
`re_inner_symbolB_shear_eq_re_inner_comm` is that cancellation at the Gevrey weight, obtained with
no integration by parts, no smooth `2pi`-periodic representative, no box lift and no descent. It is
the coefficient-carrier replacement for the whole of `MainData`'s H7/H8/H10 block, and landing it
is what makes branch (beta)'s case.

The route is the `shearOrbit` involution of `Limit/CauchyRepair/Cancellation.lean`: the map
`(k, l) |-> (k - l, -l)` is an involution of the index lattice sending each pairing term to minus
its own conjugate, so every orbit contributes a purely imaginary number and the total has real part
zero.

## Compatibility notes

- **The generalization cost zero new proof lines, and that was measured before it was written.**
  Blueprint risk 2 (`run_acceleration.md` section 8.1 -- "binder churn" is a claim about someone
  else's proof body) asked whether the two landed proofs inspect the weight beyond realness. Both
  bodies were read in full first. `sobolevWeight_shearDot_dt_eq` touches the weight in exactly two
  places, `Complex.ofReal_sub` (the ONLY use of realness -- it is how "add and subtract the shifted
  weight" is spelled) and `ring`; the `rpow` is an atom throughout.
  `re_inner_sobolev_shear_eq_re_inner_comm` reaches the weight only through that lemma and through
  `Limit.re_tsum_integral_shear_pairing_eq_zero`, which is stated at an ARBITRARY coefficient field
  and whose involution argument turns on `E(-l) = conj(E(l))` and `conj(p_j) = -p_j` alone. So the
  proofs below are the landed ones with `mixedBracket k eta ^ q` replaced by `Psi k eta`.
- **Positivity of the weight is not used.** `LandauDamping.symbolB_pos` says `0 < B`, and the
  cancellation holds at every real-valued `Psi`, sign-changing or vanishing. Positivity is what
  makes `B` a Gevrey symbol for the ESTIMATES downstream (Bbeta6–Bbeta8, where `B` is divided by),
  not what makes the cancellation work.
- **⚠ The blueprint's Bbeta5 label is `eq:P08-drift`(ii); the Lean statement is clause (i)'s
  content.** Resolved against the tex rather than transcribed. `eq:P08-drift` is the display
  INSIDE clause (ii), `<u, F . D_t u> = 0` for real-valued `u`; clause (i) is the purely-imaginary
  statement for general complex `u`. The Lean theorem asserts vanishing of the REAL PART and needs
  no realness of `g`, so it is (i) at the weighted field, not (ii). `rem:P08-why-real` records why
  the source needs (ii) -- it bounds the MODULUS of the pairing -- while the energy identity this
  feeds sees the real part alone. This is why branch (beta) removes the `hureal` gap
  (`MATH-P08-conjsym-open`) by construction, and the alignment row states it.
- **Nothing in `Limit/CauchyRepair/` was edited.** The landed order-`q` declarations stand
  unchanged; `weightMulCoeff_bracket_rpow` and `commCoeffW_bracket_rpow` exhibit them as `rfl`
  instances of the general forms, which is the re-pointing the blueprint asks for without touching
  a landed file.

## Downstream users

Bbeta6–Bbeta10 of P21 Part B (the commutator bound at the Gevrey weight, `eq:P08-main`, and
`GlobalData09.forcingPre`) are the planned consumers. Nothing consumes this module yet.

## Page status

`partial`, on the criterion of `scripts/check_page_status.py` and for the same reason as the direct
parent `Limit/CauchyRepair/Cancellation.lean`, which is also `partial`: both theorems here take
nine hypotheses as arguments, of which eight are analytic licences with no concrete discharge in
this repository beyond the degenerate `E = 0` witness. `hconj` is the exception -- it IS discharged
at concrete data by `Limit.bareFieldCoeff_conj` under GATE-B branch (beta) -- but the eight
licences are not, and the criterion asks about the module's own theorems, not about the identity's
correctness. The mathematics is complete and the module carries no `sorry`; what is conditional is
the *applicability* of the identity, and that stays conditional until the Bbeta6–Bbeta8 estimates
supply the majorants.

## Deferred tasks

- The commutator ESTIMATE at the Gevrey weight (Bbeta6/Bbeta7, the high-low and low-high regions)
  and the assembly `eq:P08-main` (Bbeta8) are NOT here; they are later items of the same Part B.
- `Limit/CauchyRepair/Cancellation.lean`'s order-`q` declarations are not re-pointed THROUGH the
  general forms (they remain independently proved); the two are tied together only by the two
  `rfl` bridge lemmas. Re-pointing would edit a landed file and is deliberately not done here.
