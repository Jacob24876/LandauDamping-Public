---
module_path: LandauDamping/Gevrey/Nonlinear/Algebraic.lean
import_path: LandauDamping.Gevrey.Nonlinear.Algebraic
namespace: LandauDamping.Nonlinear
dependency_layer: Kinetic
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-Talpha
    declaration: calT
    status: proved
    divergence: recorded although the row is `proved`. `T_alpha = <B u_alpha, B v^alpha S_eps(Lg)>`
      is a *definition*, and both arguments are free variables of type `CylinderL2 d d` rather than
      the packet's `B v^alpha f_eps(t)` and `B v^alpha S_eps(F_eps . D_t S_eps f_eps)`: nothing in
      either repository constructs those two elements at `f_eps` (`MATH-P08-decomp-nonvacuity`).
      The pairing is the repository's mass-one-torus inner product, unnormalized; the source's
      `L^2(Q_d x R^d)` pairing is `(2pi)^d` times it, and item 66 carries that factor explicitly on
      the estimate side. Item 69 is an **identity**, so no normalization constant appears here and
      none is hidden.
  - label: eq:P08-Cdef
    declaration: calC
    status: proved
    divergence: recorded although the row is `proved`. `[B, L] = B L - L B` is spelled as the
      difference `BLwalpha - LBwalpha` of two named free elements rather than as a commutator of
      operators, because `L` has no operator form on `CylinderL2 d d` in this repository. The
      spelling is chosen to match `abs_inner_commutator_le`'s
      `inner C Bw BLw - inner C Bw LBw` by `inner_sub_right`, so item 74 composes items 69 and 66
      by unification. **The two transport fields are independent binders, so `calC` is the paper's
      commutator only when they coincide.** In `decomposition_composed`, `BLwalpha` is reached
      through the coefficient field `E : (Fin d -> Z) -> EuclideanSpace C (Fin d)` that defines `L`
      in Step 4 (`hLg`, `hLwalpha`, `hFw`), while `LBwalpha` is reached through the drift field
      `F : X d -> X d -> (Fin d -> R)` of Step 5
      (`hLBw : descend (skewIntegrand t F ulift) = LBwalpha`); nothing in the signature ties `F` to
      `E`. The source uses one and the same field `F_eps(t)` for both, so the Lean identity holds
      for **any** pair of fields and is strictly more general than the tex (the safe direction),
      but `calC Bwalpha BLwalpha LBwalpha` is the source's `<B w_alpha, [B, L] w_alpha>` **exactly
      when `E` and `F` are the same field**. Item 74 will instantiate `E := F`; until it does, this
      row must not be read as claiming that `calC` is a commutator of one operator with itself.
  - label: eq:P08-Vdef
    declaration: calV
    status: proved
    divergence: recorded although the row is `proved`. The sum runs over all of `Fin d` where the
      tex writes `sum_{j : alpha_j >= 1}`; `calV_eq_filter` proves the two are the same number,
      since at `alpha_j = 0` the coefficient `(alpha j : C)` is `0` and multiplies away the junk
      value truncated `N` subtraction gives `w_{alpha - e_j}`. `BFw j` is the free element standing
      for `B(F_{eps,j} w_{alpha-e_j})`; it is *named*, not constructed.
  - label: eq:P08-Sindef
    declaration: calSin
    status: proved
    divergence: recorded although the row is `proved`, because one coefficient in it is the
      packet's sharpest sign hazard. The factor is `starRingEnd C (I ^ |beta|)`, **not** `I ^
      |beta|`: `S^in` is produced by `inner_smul_left` out of Step 3's substitution in slot **one**,
      and Mathlib's `inner` is conjugate-linear in slot one -- the same convention the source states
      at tex 1794, so the two agree and no sign is being fixed up. `calSin_coeff` records
      `conj(i^n) = (-i)^n` beside the definition. The two are **different numbers**, and
      `lem:P08-S` (item 73) reads the modulus, where they agree, which is exactly how a wrong sign
      here would survive to `thm:P08-main`. The index set is `(Finset.Iic alpha).erase 0`;
      `mem_erase_Iic_iff` proves it **is** the tex's `{beta : 0 /= beta <= alpha}`, as an `Iff`,
      hence in both directions. `calSin_eq_sum_ne_zero` only moves the sum onto the filtered set
      and, being a filter by a predicate that holds everywhere on the base set, supplies the
      forward containment alone -- it is the `Iff` that carries the fidelity claim. `TinB beta`
      stands for `T_{d^beta_eta sigma_eps} B u_{alpha-beta}` and is a free element.
  - label: eq:P08-Soutdef
    declaration: calSout
    status: proved
    divergence: recorded although the row is `proved`. The mirror image of the `eq:P08-Sindef` row:
      the factor here is the bare `I ^ |beta|` because `S^out` is produced by `inner_smul_right` out
      of Step 1's substitution in slot **two**. The index set claim is `mem_erase_Iic_iff`, an
      `Iff`; `calSout_eq_sum_ne_zero` only restates the sum over it. `ToutB beta` stands for
      `T_{d^beta_eta sigma_eps} B(v^{alpha-beta} Lg)` and is a free element.
  - label: eq:P08-decomp
    declaration: decomposition
    status: partial
    divergence: the identity is proved for any objects satisfying the stated coefficient and
      representative relations rather than for `f_eps(t)` itself, and real-valuedness of
      `B v^alpha S_eps f_eps(t)` is carried as an explicit hypothesis on the lift rather than
      derived from real-valuedness of `f_eps`, because the equivalence between a.e. real-valuedness
      and conjugate symmetry of the mixed transform is not formalized. Three further things this
      row must not be read as claiming. **(a) `ass:P08-W`, `ass:P08-S` and `ass:P08-R` are not
      assumed**; instead the consequences the proof spends appear as hypotheses in the exact shape
      the cited lemmas produce them -- `IsMultCoeff sigma_eps` for `def:P08-Seps`, `IsWeightCoeff`
      for `B`, `ProfileSliceRegular` for `ass:P08-S`, and the a.e. naming equations for `v^gamma h`
      and `F_{eps,j} h`. Weaker hypotheses are a generalization, but the consequence is that **no
      declaration instantiates `prop:P08-decomp` at the packet's own profile**
      (`MATH-P08-decomp-nonvacuity`, whose H1-H10 enumerate the ten classes). **(b) `halpha : sum_j
      alpha j <= m` is formally unused** and is kept because it is `prop:P08-decomp`'s stated regime
      and item 74 supplies it; `linter.unusedVariables` is disabled for that declaration and the
      docstring says so. This is the `l2_skew_cancellation` precedent. **(c) `m` and `eps` appear
      only inside hypotheses**, which is `rem:P08-quantifiers` made type-level: no `LDParameters`,
      no `s > 1/3`, no `m > d/2`. The five steps enter as `hstep1`-`hstep5` and are landed
      separately in `Gevrey/Nonlinear/Algebraic/Steps.lean`; **`decomposition_composed` discharges
      all five from those lemmas**, so that the two halves meet is checked by the compiler rather
      than asserted in prose -- it does not change what is claimed here, and in particular does not
      make the statement unconditional, since (a) still stands. Applying `B` to Steps 1 and 3 is done
      here, by `IsMultCoeff.finset_sum_smul` and `IsMultCoeff.sub_finset_sum_smul`, and the
      `beta = 0` identification `B S_eps(v^alpha Lg) = S_eps B(v^alpha Lg)` is the tex's "`B`
      commutes with `S_eps`", proved here by `isMultCoeff_comm` and `IsMultCoeff.unique`.
      **(d) The transport operator of Step 4 and the drift field of Step 5 are independent free
      variables.** `L` is defined by the coefficient field `E` through `hLg`, `hLwalpha` and
      `hFw`, while Step 5's drift is the separate field `F` of
      `hLBw : descend (skewIntegrand t F ulift) = LBwalpha`, and nothing ties the two together;
      `prop:P08-decomp` uses one field `F_eps(t)` for both. The identity therefore holds for any
      pair of fields -- more general than the tex, the safe direction -- and the term `calC` is the
      source's commutator `<B w_alpha, [B, L] w_alpha>` exactly when the two coincide. Item 74 will
      instantiate `E := F`. **(e) The bundle is satisfiable by junk**, which is why the
      generality above is not the only thing this row withholds: the all-zero datum (with
      `descend := fun _ => 0`) satisfies every hypothesis and degenerates the conclusion to
      `0 = 0`, so no witness closes anything without an explicit nondegeneracy conclusion; that is
      recorded in `MATH-P08-decomp-nonvacuity`.
tags:
  - landau-damping
  - gevrey
  - decomposition
  - energy-estimate
  - inner-product
  - conjugate-linearity
  - multi-index
  - fourier-multiplier
  - kinetic
---

# P08 slice 10, item 69 -- `prop:P08-decomp`, the exact algebraic decomposition

    T_alpha = C_alpha - V_alpha - S^in_alpha + S^out_alpha .

Tex 1717-1810. The five steps of the source's proof are
`Gevrey/Nonlinear/Algebraic/Steps.lean`; this module holds the four quantities the statement is
phrased in, and the assembly.

## Main definitions

- `calT`, `calC`, `calV`, `calSin`, `calSout` -- `eq:P08-Talpha`, `eq:P08-Cdef`, `eq:P08-Vdef`,
  `eq:P08-Sindef`, `eq:P08-Soutdef`.

## Main theorems

- `calSin_coeff` -- `conj(i^n) = (-i)^n`, so `eq:P08-Sindef`'s coefficient can be read against the
  source's display without unfolding `starRingEnd`.
- `calV_eq_filter` -- `calV` in the tex's own `sum_{j : alpha_j >= 1}` spelling; re-indexes onto a
  genuinely different `Finset` and does real work.
- `mem_erase_Iic_iff` -- `(Finset.Iic alpha).erase 0` **is** the tex's
  `{beta : 0 /= beta <= alpha}`, as an `Iff`, hence in both directions.
- `calSin_eq_sum_ne_zero`, `calSout_eq_sum_ne_zero` -- the two `S`-sums restated over the tex's
  spelling. Each is a filter by a predicate holding everywhere on the base set, so **on its own it
  gives only the forward containment**; `mem_erase_Iic_iff` is what makes the set equality a
  theorem.
- `decomposition` -- **item 69**, `prop:P08-decomp` (`eq:P08-decomp`), with the five steps as
  hypotheses `hstep1`-`hstep5`.
- `decomposition_composed` -- the same identity from **primitive data only**, discharging all five
  steps from `Gevrey/Nonlinear/Algebraic/Steps.lean`. That the two halves meet was for one revision
  a claim made only in prose and checked by nothing in the repository; this makes it a theorem, and
  puts the five step lemmas on the capstone's proof term.

## Mathematical role

The assembly is algebra and nothing else: `inner_add_right`, `inner_sub_left`, `inner_sub_right`,
`inner_sum`, `sum_inner`, `inner_smul_left`, `inner_smul_right` and `ring`. **No estimate, no norm,
no `[0,infinity]`, no `toReal`, no summability and no Fubini** -- see
`Gevrey/Nonlinear/Decomposition/Extensionality.lean` for why the last two are absent.

**The conjugation asymmetry is the thing to get right, and it is proved rather than asserted.**
`S^in` carries `conj(i^{|beta|})` because it is produced by `inner_smul_left` out of Step 3's
substitution in slot **one**; `S^out` carries the bare `i^{|beta|}` because it is produced by
`inner_smul_right` out of Step 1's substitution in slot **two**. Mathlib's `inner` is
conjugate-linear in slot one, which is the convention tex 1794 names, so the two agree and nothing
is being fixed up. **Do not "simplify" `conj (I^{|beta|})` to `I^{|beta|}`**: they differ, and item
73 takes the modulus, where they agree.

The three fidelity twins are what make "the sums are the tex's sums" a theorem rather than a
docstring claim -- the `velocityMul_transport_leibniz_filter` precedent.

## Downstream users

Item 72 (`lem:P08-V`) and item 73 (`lem:P08-S`) estimate `calV` and `calSin`/`calSout`; item 74
(`thm:P08-main`) is the first consumer that must supply `decomposition`'s full hypothesis bundle at
one datum, and item 74 composes it with item 66's `abs_inner_commutator_le` at `calC`. Nothing
consumes this module yet.

## Compatibility notes

`decomposition` deliberately takes the five steps as hypotheses rather than bundling their inputs
into a structure. A new uninhabited structure is what cost this packet gate G2-B, and
`MATH-P08-decomp-nonvacuity` is the honest record of the same fact without one.

The blueprint's signature for item 69 lists an implicit `t : R`; it is dropped here, because no part
of the *statement* mentions `t` (the `t`-dependence lives entirely inside the providers of `hstep4`
and `hstep5`) and an implicit that never appears in the type cannot be inferred at a use site.

**`decomposition_composed`'s drift gates are instantiated at the `2pi` cover, and that is a
repair.** `hDt`/`hDtw` read position through `dtLift`, hence through
`Internal.TorusBox.boxToTorus` (`x |-> x / (2pi)`), so the lift is `2pi`-periodic; but
`ZPeriodicLift`, `fundamentalDomain`, `ShiftedDivIBP` and `LiftL2Transport` were fixed at the unit
cell. A continuous function periodic in both `1` and `2pi` is constant in `z`, so the bundle as
first landed was nonvacuous only on `z`-trivial data. The four drift-layer objects in
`RegularizedVP/SkewCancellation.lean` now carry a period `P : R`, and this module instantiates
`P = 2 * Real.pi`; every `RegularizedVP` consumer instantiates `P = 1` and is unchanged. **No
rescaling enters `shiftedVelocityDeriv`** -- the `z` variable is untouched, only the periodicity
requirement and the integration domain move -- and the generalization was measured to be inert:
zero proof lines changed. `MATH-P08-drift-period-cover`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`. `decomposition` carries a `#print axioms` probe in
  `Meta/AxiomsAudit.lean`; it transitively covers the four quantities, both multiplier-linearity
  lemmas and the whole coefficient-extensionality layer, but **not** Steps 2 and 5, which enter as
  hypotheses and are probed separately.
- **`MATH-P08-decomp-nonvacuity` -- CLOSED 2026-08-09.** `prop:P08-decomp` is where the packet's
  five standing "the repository has the relation but not an object satisfying it at the packet's
  own data" obligations came due together -- H1 (twice), H3, H4, H6 and the new H10, the descent
  map. This bullet said H10's descent map "is exhibited **nowhere**", and that the mitigation was
  "a downstream witness construction, not more proving inside item 69". The mitigation is the one
  that happened, and it is now landed: `Nonlinear.Witness.descend` is the descent map,
  `Nonlinear.Witness.witnessMainData` exhibits all ten classes at one profile, and
  `Witness.witness_nondegenerate` proves the exhibited objects are not the trivial ones. What
  stands unchanged is the reading rule: this page must not be read as
  `T_alpha = C - V - S^in + S^out` **for `f_eps(t)`**; it is that identity for any datum meeting
  the inputs, and the datum that meets them is a finite-mode Gaussian packet.
- **`MATH-P08-conjsym-open`** is the second disclosed weakening (`hureal`), carried into
  `inner_Bw_BLw_eq_commutator`. It was restated on 2026-08-07 with the finding that blueprint item
  52 would not have removed it: item 57 wants realness of the **lift on `X d x X d`** w.r.t.
  `volume`, item 52 speaks about a `CylinderL2` class w.r.t. `cylinderMeasure`, and the descent
  between them is formalized nowhere.
- **`MATH-P08-drift-period-cover` -- CLOSED 2026-08-09.** It records the covering seam and the
  repair above. This bullet read "Closed by the period parameterization; the entry keeps what
  remains, namely that `P = 2 * Real.pi` is chosen by *this* module rather than derived from
  `dtLift`, so a future edit of `dtLift`'s cover would have to be mirrored here", and that is
  wrong on both halves. The period parameterization did **not** close the entry -- the entry
  stayed open precisely because the choice was underived. And the residue it kept is gone:
  `Nonlinear.Witness.zPeriodicLift_dtLift` (`Gevrey/Nonlinear/Witness/Lift.lean`) proves
  `ZPeriodicLift (2 * Real.pi) (dtLift G)` for an **arbitrary** profile `G`, from
  `Internal.TorusBox.boxToTorus`'s own normalization, so this module's `P = 2 * Real.pi` is
  derived rather than asserted and a future edit of the cover now breaks a build instead of
  drifting silently. What `MainData` still carries as a hypothesis is `hper` itself, because it
  quantifies over lifts that need not be `dtLift`s.
- **Finding F-A (`E` and `F` are independent binders) is disclosed, not fixed.** The extra
  generality is genuine and item 74 can instantiate `E := F`, so the statements are unchanged;
  what the two `divergence:` rows above add is that `calC` must not be called the paper's
  commutator until that instantiation happens.
