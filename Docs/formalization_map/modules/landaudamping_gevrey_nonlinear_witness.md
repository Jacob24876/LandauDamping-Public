---
module_path: LandauDamping/Gevrey/Nonlinear/Witness.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: thm:P08-main
    declaration: witnessMainData
    status: partial
    divergence: >-
      The datum bundle is inhabited on the parameter range `0 <= s < 2` and at positive dimension
      `0 < d`; every other parameter, including the Gevrey radius `lam`, the Sobolev exponent
      `sigma`, the regularization `eps`, the order `m`, the Gaussian width `tau > 0`, the field
      mode `l0` and the time `t`, is arbitrary. The `s` restriction is because the construction
      puts the Sobolev-Gevrey weight on a Gaussian velocity profile and `AnalysisBase`'s Schwartz
      membership for that product is proved exactly on `0 <= s < 2`; the `0 < d` is because
      `RegularizedVP.fundamentalDomain` is a `Pi`-order `Set.Ico`, empty at `d = 0`, so the
      transport and integration-by-parts gates are false there. The approved blueprint's V59 has
      neither restriction on `d`.
  - label: prop:P08-decomp
    declaration: witness_decomposition
    status: partial
    divergence: >-
      The four-term decomposition is stated **at the one exhibited datum** and under the added
      hypothesis `0 < d`, not for a general profile; the general statement is
      `Nonlinear.MainData.decomposition_eq`, whose own row carries the disclosure that its
      hypothesis bundle was, until this module, satisfied by no datum. The approved blueprint's
      V60 records `faithfulness: exact` and carries no `0 < d`.
  - label: thm:P08-main
    declaration: witness_main_estimate
    status: partial
    divergence: >-
      The estimate is stated **at the one exhibited datum**, under the added hypotheses `0 < d`
      and `1 <= C_W * latticeNorm l0 ^ (-(1 + gamma_W))`. The second is the instantiation of
      `thm:P08-main`'s own potential-decay hypothesis at the witness's single field mode, and it
      is satisfiable (`l0` is fixed and `C_W` is free); it is needed because a potential that is
      constant in the mode -- slice S8's `witW` -- satisfies no uniform decay bound at all. The
      approved blueprint's V61 records `faithfulness: exact` and carries neither hypothesis.
tags:
  - landau-damping
  - nonvacuity
  - gaussian
  - transport
  - sobolev-gevrey-weight
  - gevrey
---

# P08 Stage C -- the nonvacuity witness for `Nonlinear.MainData`

`Nonlinear.MainData` (`Gevrey/Nonlinear/Main/Data.lean`) is the datum bundle `thm:P08-main` is
conditional on: about a hundred fields tying forty-five elements of `CylinderL2 d d` by naming
equations, coefficient relations, regularity classes, and the four gated structures of
`RegularizedVP.l2_skew_cancellation`. Until this module, **nothing in either repository
constructed a term of it**, and `MATH-P08-decomp-nonvacuity` recorded, through six successive
moves, that its hypothesis bundle was satisfied by no datum.

`witnessMainData` is such a term.

## Main definitions

- `witnessMainData` -- **the datum**: a term of `Nonlinear.MainData`.

## Main theorems

- `witness_decomposition` -- `prop:P08-decomp` at the datum.
- `witness_main_estimate` -- **`thm:P08-main` at the datum**: the declaration that makes "P08's headline is proved" say something.
- `witness_nondegenerate` -- **the datum is nondegenerate**: every named object nonzero, `B` not the identity, `S_eps` acting nontrivially, `B L w_alpha != L B w_alpha`, and both `V` and `S^in` with content.
- `exists_mainData_nondegenerate` -- the register-facing existential form.

## Mathematical role

**The parameter range, stated once.** `0 <= s < 2` and `0 < d`. Everything else is free: the
Gevrey radius `lam`, the Sobolev exponent `sigma`, the regularization `eps`, the order `m`, the
time `t`, the Gaussian width `tau > 0` and the field mode `l0` are arbitrary and of either sign.

Freedom in `lam` is what makes the construction cover the whole Gevrey range rather than one point
of it.

**Correction, 2026-08-10 (P08 `calC != 0`).** Until this date this paragraph read:

> "Freedom in `lam` is the entire point of the construction, and it is why the earlier degenerate
> witness was declined: at `lam = 0` the weight `B` is the identity, so `B L w = L B w` and the
> commutator term of `eq:P08-decomp` is forced to `0`."

That is **false for the `B` this module builds**. `witBW` applies `sobolevGevreyWeight (sigma + 1)
lam s`, which at `lam = 0` is `<k,eta>^{sigma+1}` -- the identity only at `sigma + 1 = 0`, excluded
by the `0 < sigma + 1` every weight clause carries. And `witBLw_elt_ne_witLBW_elt` in this very
module assumes only `0 < sigma + 1` and `0 <= lam`, so it holds **at** `lam = 0` and proves
`B L w_alpha != L B w_alpha` there -- the exact negation of the deleted sentence. The sentence was a
leftover from the superseded design in which `B` was the pure Gevrey multiplier
`sobolevGevreyWeight sigma lam s`, where `sigma = lam = 0` genuinely did switch it off; the earlier
degenerate witness was declined at `sigma = lam = 0`, not at `lam = 0`. The correction is
load-bearing: `Witness/CalCKernel.lean` and `Witness/CalC.lean` evaluate the commutator pairing
**at** `lam = 0` and get a nonzero answer for every `t != 0`
(`Witness.calC_witnessMainData_ne_zero`). The same sentence has been corrected in
`Gevrey/Nonlinear/Witness.lean` and on the register entries `MATH-P08-gevrey-schwartz-multiplier`
and `MATH-P08-decomp-nonvacuity`.

`0 <= s < 2` is `AnalysisBase`'s
Schwartz-membership range for the Sobolev-Gevrey weight times a Gaussian, and it strictly contains
`thm:P08-main`'s own `0 < s < 1` -- so the composition in `witness_main_estimate` is **not**
vacuous, which is the one place the two parameter ranges could have failed to meet.

**Where the two ranges meet, checked rather than assumed.** `witness_main_estimate` takes
`0 < s` and `s < 1` and supplies `0 <= s` and `s < 2` to the datum. Both implications are
immediate and both are used, so the theorem is a statement about a nonempty set of parameters.

**What the datum is.** The profile is the finite-mode Gaussian packet of `Witness/Data.lean`, on
the mode set `{0, +-l0, +-2 l0}`; the field is `E(x)_j = 2 l0_j sin<l0,x>`; the lift is the
packet's pullback to the `2 pi` cover rescaled by the forced `(2 pi)^{-d/2}`; and the descent is
the constructed `Witness.descend`, the first such map in either repository.

## Downstream users

None yet. `Book/MainResults.lean` carries no alias, on the standing precedent recorded in
`MATH-P08-main-conditional`.

## Compatibility notes

**The datum's Fourier potential is `witWdecay l0`, not slice S8's `witW`.** `thm:P08-main`
requires uniform decay of the potential in the mode, which a constant potential does not have.
The correction generates the identical field, so no landed Lean statement was edited; the
measurement is on `Witness/Data.lean`'s page.

**`witnessMainData` carries `0 < d`**, which the approved blueprint's V59 does not; see
`MATH-P08-witness-dim-positive`, whose consequence clause names exactly this.

**`witness_decomposition` and `witness_main_estimate` state the datum through a typed `letI`.**
The type ascription is load-bearing: without it the implicit time parameter of `witnessMainData`
cannot be synthesized from the statement, and the elaborator times out in `whnf`.

## Deferred tasks

- **CLOSED 2026-08-09: the nondegeneracy conclusion is complete, and both entries closed with
  it.** The bullet that stood here read "**The nondegeneracy conclusion is built, with one clause
  of it missing.** ... The approved blueprint's V62 also asks for the `S^in` clause
  `for all beta != 0 with beta <= alpha, TinB beta (alpha - beta) != 0`, which is **not** proved:
  its coefficient is a product of two derivatives of Gaussians in the frequency, and neither
  factor's zero set is available without Hermite-polynomial root counting.
  `MATH-P08-decomp-nonvacuity` is therefore **restated, not closed**, and its restated trigger
  asks for exactly the `S^in` clause." That clause landed 2026-08-09 as slice S13c
  (`Witness/HermiteNonvanishing.lean`, `witTinB_elt_ne_zero`), so `witness_nondegenerate` now
  carries **all eleven** of V62's conjuncts and both `MATH-P08-decomp-nonvacuity` and
  `MATH-P08-witness-Sin-nondegenerate` are closed. The landed statement still drops the
  blueprint's `alpha in multiIndexLeDeg d m` hypothesis, which is a *strengthening*.
  <!-- MATH-P08-decomp-nonvacuity --> <!-- MATH-P08-witness-Sin-nondegenerate -->
- `MATH-P08-main-conditional` is restated: its clause (i) -- "its hypothesis bundle is satisfied
  by no datum in either repository" -- is now **false**, and the entry names `witnessMainData`.
  Its clauses (ii) and (iii) are untouched and keep it open. <!-- MATH-P08-main-conditional -->
- `MATH-P08-witness-calC-nonzero` is untouched and remains the record that the *pairing*
  `calC = <B w_alpha, [B,L] w_alpha>` is not proved nonzero. <!-- MATH-P08-witness-calC-nonzero -->
