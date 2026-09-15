---
module_path: LandauDamping/Gevrey/Nonlinear/Commutator.lean
import_path: LandauDamping.Gevrey.Nonlinear.Commutator
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-commfourier
    declaration: commutator_coeff
    status: partial
    divergence: the identity itself, pointwise in `(k, eta)` -- the mixed coefficient of `[B,L]w` is
      the lattice sum of the transport factor against the **difference of weights**
      `B(t,X) - B(t,Y)`. Four things to know, and the first is the one that matters.
      **(a) It is stated against `PacketCFourier d`, which is now provably inhabited.** That
      structure carries `eq:P08-prodfourier` as a hypothesis, and all three of its fields were
      discharged in `Interface/Discharge.lean`, which also exhibits the term
      `packetCFourier_of_shear` at every dimension. So the hypothesis is satisfiable and this theorem
      is no longer conditional on a structure with no term -- the exposure filed as
      `MATH-P08-PacketC-nonvacuity` is closed by that witness. The structure is still an *argument*
      here rather than an inlined instance, since this declaration has not been re-pointed at the
      witness, so a caller must still supply one.
      **(b) The operators are characterized, not applied.** `Lw`, `BLw`, `LBw`, `Bw` and the
      derivative images `Dtw`/`DtBw` enter as given objects pinned by hypotheses (`IsDtCoeff`,
      `IsWeightCoeff`, and two a.e. equalities) rather than as `L` and `B` applied to `w`. **Updated
      2026-08-07:** the reason given here used to be that "the profile derivative has no carrier the
      mixed transform can see"; that is no longer the reason, since
      `Nonlinear.isDtCoeff_of_shiftedVelocityDeriv` now derives `IsDtCoeff` from
      `CoordSobolev.shiftedVelocityDeriv`. The reason is now only that this declaration has not been
      re-pointed at that bridge, and that the bridge itself takes the `L^2` classes from its caller.
      So the Lean says "any objects standing in these relations
      satisfy the display", where the source says "the commutator of these two operators is".
      **(c) `E` is an abstract summable field family, not `E_eps`** -- a generalization, and the
      packet's field is one such family.
      **(d) The source's `t >= 0` and `||B what w|| < infinity` are not assumed.** The statement is
      pointwise in `(k, eta)` and holds for every real `t`, so it is stronger on both counts.
      **NOT a narrowing, though it looks like one:** the sum runs over the whole lattice where the
      source writes the punctured `kstar`. Here that is an *equality* rather than the safe direction
      of an inequality, so it was checked rather than waved at -- the `ell = 0` summand contains the
      factor `B(t,k,eta) - B(t,k-0,eta - t.latticeToEuclidean 0)`, which is identically zero, so the
      two sums agree term for term. Verified in Lean, not argued.
      Finally, `B(t,.)` is `sobolevGevreyWeight` at bare `(sigma, lam, s)` rather than
      `Gevrey.symbolB`, since `symbolB` is stated over `LDParameters`, which bundles `m > d/2` that
      `rem:P08-unused` forbids importing here.
  - label: cor:P08-maincomm
    declaration: abs_inner_commutator_le
    status: partial
    divergence: the corollary's **estimate** half. The bound itself is the source's, constants and
      all -- `M_1 <t>^2 ||A rho_eps(t)|| ||B what w||^2 + M_2 lam <t>^{2-kappa} ||A rho_eps(t)||
      ||<.>^{s/2} B what w||^2`, with `M_1` and `M_2` the closed forms of `eq:P08-M` at signature
      `(d : Nat) (s sigma C_W : Real)`. Four disclosed narrowings, in decreasing order of how much
      they matter.
      **(a) The operators are characterized, not applied** -- inherited verbatim from the identity
      row above. `Bw`, `BLw`, `LBw`, `Lw` and the derivative images enter as given objects pinned by
      `IsDtCoeff`, `IsWeightCoeff` and two a.e. realizations, for the reason stated in the identity
      row above - not, since 2026-08-07, because the two carriers are unrelated. So the Lean says "any objects
      standing in these relations satisfy the bound", where the source says "the commutator of these
      two operators does".
      **(b) Both weighted norms are assumed finite, where the source assumes one.** The source's
      hypothesis is `||B what w|| < infinity`; the Lean additionally assumes that the
      half-bracket-weighted norm is finite, and that the density is square-summable, each as a
      `MemLp` family plus a summability hypothesis. This is forced rather than chosen: the real
      `mixedL2` and `streamNormA` are a square root of a real `tsum`, which is `0` off its domain
      rather than infinite, so without those hypotheses the right-hand side would read `0` and the
      statement would be false rather than vacuous. Where the source's display is vacuous, the Lean
      statement is silent. The three finiteness facts are **also in the conclusion**, which is the
      other half of the same discipline.
      **(c) The pairing is source-normalized, with the constant explicit.** The left-hand side is
      `(2 pi)^d` times the repository's mass-one-torus inner product, which **is** the source's
      `L^2(Q_d x R^d)` pairing rather than an approximation of it: the box norm squared is `(2 pi)^d`
      times the repository's, and the corresponding pairing identity is proved as
      `plancherel_inner_sourceNormalized` rather than asserted. Both sides of the display are
      therefore in one normalization, since the norms on the right are the coefficient norms of
      `eq:P08-normnotation`. Nothing is hidden and nothing is lost, but the factor is visible in the
      statement and a reader expecting a bare inner product should know why.
      **(d) Measurability of the coefficient family is a hypothesis**, as it is throughout
      `sec:P08-tri`, whose own preamble assumes it.
      **NOT a narrowing, checked rather than waved at -- but only for the `ell`-sum.** The
      **`ell`-sum** runs over all of `Z^d` where the source writes the punctured set, and there that is
      again an equality: the `ell = 0` summand carries the weight difference `B(t,X) - B(t,X)`,
      identically zero, exactly as in the identity row. **The right-hand side's density norm is a
      different matter and IS a narrowing:** `streamNormA` and `ennStreamNormA` sum over all of `Z^d`
      where `eq:P08-Arho` writes the punctured `kstar`, which makes `||A rho_eps(t)||` larger and so
      the bound weaker. That is the inherited convention tracked as `LBL-P07-F4`, and both those
      declarations carry `partial` rows for it; it is recorded rather than lost, but it must not be
      read as acquitted by the sentence above. Two lattice sums, two different verdicts.
  - label: eq:P08-normnotation
    declaration: ennMixedL2_ennGevreyMajorant_ne_top_and_eq
    status: proved
    divergence: the bridge from the extended-nonnegative mixed norm the trilinear layer is stated in
      to the real norm the display uses, at either Sobolev exponent. Finiteness is in **conclusion**
      position, conjoined with the identity, because the real norm is a `toReal` of a square root of
      a real `tsum` and a consumer has to rule out infinity from the same lemma.
  - label: lem:P08-isometry
    declaration: ennGevreyMajorant_eq_enorm_weightMul
    status: proved
    divergence: the identification, used by the display's right-hand side, of the Gevrey majorant
      with the modulus of the weighted coefficient field; it is what makes the second identification
      of `eq:P08-normnotation` (coefficient norm equals physical norm) available at this call site.
tags:
  - landau-damping
  - gevrey
  - commutator
  - shifted-convolution
  - shear-sign
  - packet-c-conditional
  - asymptotics
---

# P08 slice 9, items 65-66 -- `cor:P08-maincomm`, both halves

`eq:P08-commfourier`: the mixed coefficient of `[B,L]w = B(Lw) - L(Bw)`, with `L = F_eps(t).D_t`,
is a lattice sum whose summand is the transport factor times a **difference of weights**. That the
commutator is a weight difference rather than a new operator is what makes it estimable at all, and
the difference `B(t,X) - B(t,Y)` is exactly the object slice 1's region geometry was built for.

`eq:P08-maincomm`: that difference, estimated. It is the packet's **single** conversion point from
the extended nonnegatives to the reals, so the finiteness of every factor of the right-hand side is
asserted here, in conclusion position.

## Main definitions

- `IsWeightCoeff` -- `Bw` is the weighted profile, said on the coefficient side: its mixed coefficients are the profile's times `sobolevGevreyWeight`.

## Main theorems

- `summable_transport_weighted` -- absolute convergence of the transported `ell`-sum against any `ell`-independent scalar family, which is the source's "in the sense of absolutely convergent sums-integrals".
- `commutator_coeff` -- **item 65, `eq:P08-commfourier`**: the commutator's coefficient as a lattice sum against `B(t,X) - B(t,Y)`.
- `ennGevreyMajorant_eq_ofReal_weight`, `ennGevreyMajorant_eq_enorm_weightMul` -- the Gevrey majorant as a nonnegative scalar times the fibre modulus at **every** Sobolev exponent, and hence as the modulus of the weighted coefficient field.
- `ennMixedL2_ennGevreyMajorant_ne_top_and_eq` -- the bridge from the extended-nonnegative mixed norm to the real norm of `eq:P08-normnotation`, with finiteness in conclusion position.
- `abs_inner_commutator_le` -- **item 66, `eq:P08-maincomm`**: the commutator pairing bounded by `M_1 <t>^2 ||A rho_eps|| ||B what w||^2 + M_2 lam <t>^{2-kappa} ||A rho_eps|| ||<.>^{s/2} B what w||^2`, together with the three finiteness clauses that make that bound a statement about genuine values.

## Mathematical role

### Why a difference of weights

The two `ell`-sums produced by `eq:P08-prodfourier`, one for `B(Lw)` and one for `L(Bw)`, share
their summand index **and** their transport factor `sum_j E_j(ell) . i(eta - tk)`. They differ only
in where the weight is read: at `X = (k, eta)` for the first, at `Y = (k-ell, eta - t.ell)` for the
second. Subtracting therefore collapses them into a single sum over the weight difference. Nothing
survives except `B(t,X) - B(t,Y)`, which is the display.

The transport factor being `ell`-independent is not automatic -- it is `dtSymbol_shift`, the one
step the source's own proof stops to record: `(eta - t.ell) - t(k - ell) = eta - tk`. If the `D_t`
symbol were read at `Y` instead of `X` it would depend on `ell`, could not be pulled out, and the
two sums would not share a summand.

### The second shear-sign check

The blueprint requires the sign checked **twice**, independently, and this is the second. The first
(`Interface/Discharge.lean`) confirmed the *convention* against P07's pinned `shearMap_neg_apply`.
This module confirms the *composition*: the frequency at which the weight is read must be the same
`Y = (k - ell, eta - t.ell)` at which the profile coefficient is read, and the `D_t` factor must be
`i(eta - tk)`, at `X` and not at `Y`. Had either shift been `+t`, the two `ell`-sums would not have
shared a summand index and the subtraction would not have collapsed. It went through, so the sign
is confirmed from the composition as well as from the base library. **The two-check requirement of
the blueprint is now discharged.**

### The one conversion point, and what is in the conclusion because of it

Slices 5 to 8 live in `[0,infinity]`: every trilinear estimate is unconditional there, and infinity
is a legitimate value of every norm. `eq:P08-maincomm` is an inequality between real numbers, so the
conversion has to happen somewhere, and gate G6 puts it here and nowhere else. Two *different*
silent-zero traps meet at that point -- `toReal` of infinity is zero on the way down, and a real
`tsum` of a non-summable family is zero on the way up -- so `abs_inner_commutator_le` concludes a
**conjunction**: the density norm, the weighted norm and the half-bracket-weighted norm are each
finite, and only then the inequality. An inequality-only statement would be true of junk values for
every profile whose weighted norms are infinite, and no consumer could use it. The three clauses are
discharged from the three summability hypotheses, which together are the source's own finiteness
assumption on the profile.

### Where the constants come from, and where the inequality is spent

`M_1` is three summands added: the Region-I estimate at the unshifted frequency contributes
`9^{sigma+1}` at weight `<t>^2`, the Region-I estimate at the shifted frequency contributes `8`, and
the Region-II estimate contributes `C_{s,sigma}`, the last two at the sharper weight
`<t>^{2-kappa}`. Since `kappa = sigma - q >= 0` and `<t> >= 1`, that sharper weight is at most
`<t>^2`; **that single comparison is the only inequality spent in the collection**, and it is the
source's own last step. `M_2` is exact: the `lam`-carrying summand of the Region-II estimate keeps
`<t>^{2-kappa}`, and `(8 sqrt 2/7) S_q C_W C_{s,sigma}` is literally `sqrt 2 S_q C_W C_{s,sigma}`
times `8/7`.

## Deferred tasks

- **`PacketCFourier` now has a term** -- `packetCFourier_of_shear` in `Interface/Discharge.lean`, at
  every dimension. This was the module's headline caveat, filed as `MATH-P08-PacketC-nonvacuity`, and
  it is discharged: the `PacketCFourier` argument of `commutator_coeff` is now a satisfiable
  hypothesis rather than an unexhibited one. Register entry `MATH-P08-PacketC-nonvacuity` is closed.
  **Claim the narrow thing only.** What is closed is that *one* argument. `commutator_coeff` still
  carries `IsDtCoeff` twice, `IsWeightCoeff` twice, `ProfileSliceRegular` four times and two
  a.e.-realization hypotheses, and **none of those is exhibited satisfiable anywhere in the tree**.
  Producing an `IsDtCoeff` at nonzero data is *no longer blocked by the carrier seam* -- that seam is
  bridged by `Gevrey/Nonlinear/DtBridge.lean` -- but it is still not done: the bridge takes `h` and
  `Dth` as `CylinderL2` classes and nothing proves the `MemLp` for a shifted velocity derivative. So it
  is wrong to say this declaration or its consequences are "no longer vacuous by construction"; the
  accurate statement is the one above. What is still owed is cosmetic by comparison -- re-pointing
  this declaration and items 66, 69, 72 at the witness rather than at the interface.
  **Updated 2026-08-07 (the synthesis bridge).** The two sentences above are now out of date in one
  direction and unchanged in another, and both halves matter. `Gevrey/Nonlinear/DtWitness.lean`
  proves that `MemLp` (`Nonlinear.memLp_dtField`) and exhibits an `IsDtCoeff` at every `t`, every
  `d`, an arbitrary lattice mode and an arbitrary Schwartz profile
  (`exists_isDtCoeff_of_mFourier_mul_schwartz`), together with `ProfileSliceRegular`
  (`profileSliceRegular_dtField`). So of the hypotheses listed above, `IsDtCoeff` and
  `ProfileSliceRegular` are each exhibited somewhere. **What is NOT true, and must not be read
  in:** `IsWeightCoeff` is still exhibited nowhere; nothing exhibits `IsDtCoeff` and `IsWeightCoeff`
  **jointly at one datum**, which is what this declaration consumes; and nothing derives the
  envelope bundle for `S_eps f_eps` itself (`MATH-P08-Seps-dtbundle`). So `commutator_coeff` and
  `abs_inner_commutator_le` are still not exhibited satisfiable, and "no longer vacuous by
  construction" remains the wrong sentence.
  **`abs_inner_commutator_le` inherits every word of this**, and adds nothing to it: it carries the
  same `PacketCFourier`, the same two `IsDtCoeff`, the same two `IsWeightCoeff` and now
  `ProfileSliceRegular` six times.
- **Nothing here is the nonlinear energy estimate.** `thm:P08-main` (`eq:P08-main`) is blueprint item
  74 and is **not** stated anywhere in the tree; items 69-75 are not done. Items 67 and 68 landed
  2026-08-07 in `Gevrey/Nonlinear/Decomposition.lean` and its submodules: item 67
  (`lem:P08-leibniz`) is a differentiation identity that bounds nothing, and item 68
  (`lem:P08-L2`) is four `L^2` memberships whose constants are `eps`-dependent and appear in no
  constant of `eq:P08-Csharp`. `abs_inner_commutator_le`
  is one of that theorem's six inputs, and on its own it bounds a single commutator pairing -- not a
  sum over multi-indices, and not the energy functional.
- The profile derivative is still symbol-side only **here**, which is why (b) above characterizes
  the operators instead of applying them. That is now a wiring gap rather than a mathematical one:
  `Nonlinear.isDtCoeff_of_shiftedVelocityDeriv` (`Gevrey/Nonlinear/DtBridge.lean`) supplies
  `IsDtCoeff` from the differential operator, and re-pointing this declaration at it is owed. The
  mathematical residual is only the `L^2` obligation (`MATH-P08-Dth-memLp`).
- **Delivered 2026-08-10.** This bullet read: "`plancherel_inner_sourceNormalized` and
  `srcCoeff_sub` (in `Commutator/Pairing.lean`) are base-library shaped -- they mention nothing
  Landau-damping-specific and belong beside `AnalysisBase`'s own source-normalized Plancherel layer.
  They are landed here, in the `CylinderFourier` namespace, on the `Trilinear/EnnCore.lean`
  precedent; promotion is owed." Both, together with `integral_conj_srcCoeff_slice` and
  `twoPiPow_mul_enorm_inner_le_tsum_lintegral`, are now
  `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Pairing.lean`, unchanged and under the
  same names; register `PROM-P08-srcplancherel`, closed. The `Trilinear/EnnCore.lean` precedent it
  cites went in the same round trip, as
  `AnalysisBase/HarmonicAnalysis/Cylinder/Trilinear/EnnEstimate.lean` (`PROM-P08-enncore`, closed).
  **This page's own `alignment:` row against `lem:P08-isometry`** --
  `ennGevreyMajorant_eq_enorm_weightMul` -- is untouched, and it is now the only row in this
  repository claiming that label, the two rows on
  `landaudamping_gevrey_nonlinear_commutator_pairing.md` having gone with the code.
- No `sorry`, no `admit`, no custom `axiom`.
