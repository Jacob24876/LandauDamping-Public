---
module_path: LandauDamping/Gevrey/Nonlinear/VelocityWeight.lean
import_path: LandauDamping.Gevrey.Nonlinear.VelocityWeight
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-calculus
    declaration: srcFourier_velocityMul_eq_deriv
    status: partial
    divergence: proved at `|delta| = 1` only -- `widehat{v_j u} = i d_{eta_j} widehat{u}` -- which is
      the only instance gate G4-A consumes; the source states it at a general multi-index `delta`.
      The integrability hypothesis is the repository's disclosed form
      `forall p <= 1, Integrable (|v|^p |phi v|)` plus `AEStronglyMeasurable`, rather than the
      source's single `<v>^{|delta|} u in L^1`; the two are equivalent but the equivalence is not in
      Mathlib and is not proved here (inherited verbatim from
      `Background.calculus_deriv_fourier`). `d_{eta_j}` is `CoordSobolev.euclidCoordDerivX`, the
      coordinate derivative on the `l^2` frequency space where `eta` lives.
      **FOURTH NARROWING, ADDED AT THE R1/R2 AUDIT, and it is the load-bearing one.** The statement
      is fibrewise on `srcFourier`, not on the mixed coefficient `srcCoeff`. The run's report said
      this avoided an `MemLp` obligation "the source never incurs", with the bridge
      `srcCoeffIntegral_eq_srcFourier_fiberCoeff` "definitional". **Half of that is right and the
      half that fails is the half that matters.** The bridge is genuinely definitional (`funext` +
      `rfl`), but it applies to a `CylinderL2` element -- i.e. only to the RIGHT-hand side `u-hat`.
      Reaching the LEFT-hand side `widehat{v_j u}` needs
      `fiberCoeff (v_j . F) k = v_j . fiberCoeff F k`, which requires `v_j . F` to be an `L^2` term
      -- **precisely the `MemLp` obligation said to be avoided**, and it is proved nowhere: no lemma
      in this repository commutes `v_j` past `fiberCoeff`. So **no mixed-coefficient form of
      `eq:P08-calculus` exists here**, only the fibrewise one. The analytic content is faithful --
      the mode `k` genuinely is a spectator -- but a consumer wanting the identity on `srcCoeff`
      must first prove that commutation.
  - label: lem:P08-vSeps
    declaration: velocityMul_sepsSymbol_single
    status: partial
    divergence: the `|gamma| = 1` case of `eq:P08-vSeps` only, in the derivative spelling
      `i d_{eta_j}(sigma_eps . h-hat) = sigma_eps . (i d_{eta_j} h-hat) + i (d_{eta_j} sigma_eps)
      . h-hat` -- one product rule, which read through `eq:P08-calculus` is the commutator
      `[v_j, S_eps] = i T_{d_{eta_j} sigma_eps}`. The multi-index expansion of `eq:P08-vSeps`
      itself (blueprint item 34) is **not** in this module; it is
      `Nonlinear.srcFourierVelocityMul_sepsSymbol_expand` in
      `Gevrey/Nonlinear/VelocityExpansion.lean`, and that page carries its row. What is here is the
      base case that expansion inducts from.
  - label: def:P08-mult
    declaration: memLp_and_fiberL2_weightMul_le
    status: proved
    divergence: the operator-norm clause of `def:P08-mult`, fibrewise:
      `||T_mu u||_{L^2_eta} <= (sup|mu|) ||u||_{L^2_eta}` at each mode, **with `MemLp` of the image
      in conclusion position** rather than only the inequality. That is not decoration: `fiberL2` is
      `(eLpNorm .).toReal`, so on a non-`L^2` fiber it silently returns `0`, and a version
      concluding only the bound would be a true statement about a junk value that nothing downstream
      could use to discharge the finiteness it exists to supply.
  - label: def:P08-mult
    declaration: summable_and_mixedL2_weightMul_le
    status: proved
    divergence: the same operator-norm clause on the mixed `l^2_k L^2_eta` norm, with the
      summability of the image in conclusion position. Carries the hypothesis
      `Summable (fiberL2 a . ^2)`, which is **necessary rather than a narrowing**: a real `tsum` of a
      non-summable family is `0` by convention, so without it the right-hand side can read `0` while
      the left does not. Together with the fibrewise `MemLp` that hypothesis is exactly the source's
      `u in L^2(T^d x R^d)`, i.e. the finiteness `ass:P08-R`(Rb) already asserts.
  - label: eq:P08-Efunctional
    declaration: sumMixedL2
    status: partial
    divergence: `E(t) = sum_{|beta| <= m} ||B v^beta f_eps(t)||` is realized as the sum of mixed
      norms over an **abstract family of coefficient fields** indexed by `multiIndexLeDeg d m`,
      not over the specific family `beta |-> B v^beta f_eps(t)`. The generality is deliberate and
      is now also *used*: the source applies one functional to two families (`E` and `D_1`), and
      `Gevrey/Nonlinear/VelocityNorm.lean` instantiates it at
      `beta |-> weightedVelocityField W beta phi`, which is the source's family written on the
      coefficient side. So the abstraction is a shape choice, not a gap. What remains narrower than
      the source is that the instantiating family is supplied by the consumer rather than fixed in
      this definition.
  - label: eq:P08-Dfunctional
    declaration: sumMixedL2Sq
    status: partial
    divergence: `D(t) = sum_{|beta| <= m} ||<grad>^{s/2} B v^beta f_eps(t)||^2`, realized over the
      same abstract family and narrowed in the same way as `sumMixedL2`. Note the source's
      `D_1(t)` of `eq:P08-D1` is **not** a third definition: it is `sumMixedL2` applied to the
      `<grad>^{s/2}`-weighted family, which is recorded in that declaration's docstring rather than
      duplicated.
  - label: lem:P09-QE
    declaration: sumMixedL2Sq_le_sumMixedL2_sq
    status: proved
    source: p09-energy-bootstrap-improvement
    divergence: the LEFT half of `eq:P09-QE`, `Q <= E^2`, at the `mixedL2` carrier. The row carries
      a per-row `source:` override because this declaration formalizes a P09 statement in a module
      whose primary source is P08; its companion `sumMixedL2_sq_le` (the right half, `E^2 <= N_m Q`)
      is P08's `eq:P08-D1` and keeps that label. `lem:P09-QE` at the **coefficient** carrier is a
      genuinely different Lean statement and lives in
      `Gevrey/EnergyBootstrap/Scalars.lean`; neither implies the other (register entry
      `MATH-P09-carrier-seam`).
  - label: eq:P08-D1
    declaration: sumMixedL2_sq_le
    status: proved
    divergence: `(sum_{|beta| <= m} ||.||)^2 <= N_m sum_{|beta| <= m} ||.||^2`, which is
      `eq:P08-D1`'s `D_1(t)^2 <= N_m D(t)` at the `<grad>^{s/2}`-weighted family **and** Step 5 of
      `thm:P08-main` at the unweighted family. The source states the two separately; they are one
      Cauchy-Schwarz on the counting measure of `{|beta| <= m}`, and `N_m` enters only as the
      cardinality of that set -- the sole property of `N_m` that `thm:P08-main` uses.
tags:
  - landau-damping
  - gevrey
  - gaussian-regularizer
  - velocity-moment
  - multiplier-bound
  - fourier-coefficient
  - toreal-top-trap
  - asymptotics
---

# P08 slice 4 -- the velocity weight against the regularizer

`S_eps` commutes with `B`, with `D_t` and with every Fourier multiplier, but **not** with
multiplication by `v^gamma`. This module is where that mismatch is set up on the coefficient side:
the `|gamma| = 1` base case, `def:P08-mult`'s two multiplier bounds, and the two functionals with
their Cauchy-Schwarz step.

The general-multi-index half of slice 4 lives in two sibling modules, which import this one:
`Gevrey/Nonlinear/VelocityExpansion.lean` (`eq:P08-vSeps`, `eq:P08-vSeps-comm`) and
`Gevrey/Nonlinear/VelocityNorm.lean` (`eq:P08-vSeps-norm`, `lem:P08-H1`). The split is at the
`~300`-line seam; this module stays the base-case and definitions layer.

## Main definitions

- `fiberCoeff` -- the `k`-th torus-Fourier fiber `f_k(v)` of a cylinder field, the inner leg of `def:P08-fourier`.
- `weightMul` -- multiplication of a coefficient field by a real symbol, `T_mu` on the coefficient side.
- `sumMixedL2` -- **`eq:P08-Efunctional`'s `E(t)`**, and `eq:P08-D1`'s `D_1(t)` at a different family.
- `sumMixedL2Sq` -- **`eq:P08-Dfunctional`'s `D(t)`**.

## Main theorems

- `srcCoeffIntegral_eq_srcFourier_fiberCoeff` -- **the transform bridge**: the mixed coefficient at mode `k` *is* the velocity transform of the `k`-th fiber.
- `contDiff_sepsSymbol` -- the regularizer symbol is `C^inf` in the velocity frequency.
- `differentiable_ofReal_sepsSymbol` -- its complex reading is differentiable; the form the product rule consumes.
- `srcFourier_velocityMul_eq_deriv` -- **`eq:P08-calculus` at `|delta| = 1`**.
- `velocityMul_sepsSymbol_single` -- **`lem:P08-vSeps` at `|gamma| = 1`**.
- `weightMul_apply` -- unfolding.
- `memLp_and_fiberL2_weightMul_le` -- **`def:P08-mult`'s operator-norm clause, fibrewise**, with `MemLp` in conclusion position.
- `summable_and_mixedL2_weightMul_le` -- the same on the mixed norm, with `Summable` in conclusion position.
- `sumMixedL2_nonneg`, `sumMixedL2Sq_nonneg` -- nonnegativity.
- `sumMixedL2_sq_le` -- **`eq:P08-D1` and Step 5 of `thm:P08-main`, one inequality**.
- `sumMixedL2Sq_le_sumMixedL2_sq` -- **`lem:P09-QE`'s left half at this carrier**, `Q <= E^2`: the companion direction, which carries no `N_m`.

## Mathematical role

### The transform bridge is free, and it reaches one side

`CylinderFourier.srcCoeffIntegral d n F k eta` is *by definition*
`int_v e^{-i<v,eta>} (mFourierCoeff (F(.,v)) k) dv`, and `Background.srcFourier phi eta` is by
definition (`srcFourier_apply`) `int_v e^{-i<v,eta>} phi(v) dv`. So the mixed coefficient at mode
`k` **is** the velocity transform of the `k`-th torus-Fourier fiber, and the bridge costs a `funext`
and nothing else. This is why `def:P08-mult`'s velocity leg needs no new integration theory.

**CORRECTED AT THE R1/R2 AUDIT, and the correction is the whole content of finding B5.** This
section previously continued "... and why `eq:P08-calculus` -- a statement about the velocity
transform -- applies to the mixed coefficient one mode at a time", and said of item 32 that stating
it fibrewise "avoids that entirely and is the same mathematics". **Neither survives.** The bridge
applies to a `CylinderL2` element, so it reaches only the RIGHT-hand side `u-hat`. The left-hand
side `widehat{v_j u}` needs `fiberCoeff (v_j . F) k = v_j . fiberCoeff F k`, which requires
`v_j . F` to be an `L^2` element -- **precisely the `MemLp` obligation the fibrewise statement was
chosen to avoid** -- and no lemma in this repository commutes `v_j` past `fiberCoeff`. The
obligation is therefore deferred, not discharged, and **no mixed-coefficient form of
`eq:P08-calculus` exists here**.

What remains true, and is what the `|gamma| = 1` route actually consumes: the analytic content is
faithful, the mode `k` genuinely being a spectator, and every `eta`-derivative statement can be
*made* fibrewise. The blueprint's item 32 writes the statement about
`srcCoeff (fun z v => (v j) * h z v)`; stating it fibrewise on `srcFourier` is a narrowing that the
`alignment:` row records as its fourth, load-bearing divergence. A consumer wanting the identity on
`srcCoeff` must prove the commutation first.

### Gate G4-A, and where the tripwire is

`eq:P08-calculus` is reached **only at `N = 1`**, where `Background.calculus_fourier_velocityMonomial`
needs a word `jw : Fin 1 -> Fin d` and `fun _ => j` is one for free. So the frequency-derivative rule
is never invoked at a bare multi-index with no word given, and neither `MATH-P07-wordindex` nor
`MATH-P07-normseam` fires.

**G4-B was measured and rejected; do not re-derive it.** The tex's own route -- prove
`widehat{v^gamma u} = i^{|gamma|} d^gamma_eta u-hat` at a bare multi-index, then apply a multi-index
Leibniz rule to `d^gamma_eta(sigma_eps . u-hat)` -- costs two things this repository does not have.
`exists_word_of_multiIndex` **is** `MATH-P07-wordindex` and its trigger fires verbatim. The Leibniz
rule is the expensive half: a `loogle` for `iteratedFDeriv _ _ (fun x => _ * _)` returns **only**
`norm_iteratedFDeriv_mul_le`, a norm bound, so there is no multivariate Leibniz *identity* in
Mathlib to reuse; and proving one at finite order runs into `MATH-P07-normseam`'s residue --
permutation symmetry of `iteratedFDeriv` exists only for analytic functions
(`ContDiffAt.domDomCongr_iteratedFDeriv`) -- which would force the profile hypothesis up to
`ContDiff R inf`. Priced at +250-400 lines, with one open register entry needing an amendment.

What G4-A does instead, and why it dodges exactly that: the induction of
`Gevrey/Nonlinear/VelocityExpansion.lean` peels one derivative per step on **two different sides**.
On the symbol side it uses `euclidCoordDerivFamily_add_single`, which *is* Clairaut, and can afford
it because `sigma_eps` is a Gaussian and so `C^inf` for free. On the profile side it uses
`eq:P08-calculus` at order one -- `i d_{eta_i} widehat{v^delta h} = widehat{v^{delta+e_i} h}` --
which needs no Clairaut and no smoothness of `h-hat` beyond the velocity moments of `h`. G4-B has to
peel the profile side too, at finite order, which is the seam.

The choice also buys regularity: at `N = 1` the conversion `iteratedFDeriv R 1 -> fderiv` is
`iteratedFDeriv_one_apply` and needs no permutation symmetry, so everything here runs at
`DifferentiableAt` rather than `ContDiff R inf`. The two lemmas added to
`Base/CoordSobolev/Separable.lean` for it (`euclidCoordDerivX_eq_fderiv`, `euclidCoordDerivX_mul`)
are both stated at `DifferentiableAt` for that reason.

### Two shapes of the same silent-zero trap

`memLp_and_fiberL2_weightMul_le` and `summable_and_mixedL2_weightMul_le` are the same estimate at
two levels, and each meets a different silent zero: `(eLpNorm = top).toReal = 0` fibrewise, and
`(non-summable).tsum = 0` across modes. In both, **the inequality alone would be a true statement
about a junk value**, and in the mixed case it would be outright false without the summability
hypothesis (take `mu` supported on finitely many modes and `a` not in `l^2_k`). Both therefore put
the finiteness in conclusion position, which is what lets a consumer discharge it.

### One functional, two symbols

The source writes `E(t)`, `D_1(t)` and `D(t)`. Only two functionals are involved: `D_1` is `E`
applied to the `<grad>^{s/2}`-weighted family. This module defines `sumMixedL2` and `sumMixedL2Sq`
and records that identification rather than duplicating a definition, which is also why
`sumMixedL2_sq_le` discharges blueprint items 39 and 40 together.

## Downstream users

`Gevrey/Nonlinear/VelocityExpansion.lean` (blueprint items 34, 35) consumes
`srcFourier_velocityMul_eq_deriv` and `contDiff_sepsSymbol`;
`Gevrey/Nonlinear/VelocityNorm.lean` (items 37, 41) consumes both multiplier bounds and both
functionals. The remaining intended consumers are the items of blueprint SS8.5 that need
`lem:P08-vSeps-norm` -- now available as
`Nonlinear.memLp_summable_and_mixedL2_velocityField_sepsSymbol_le`. Item 65 has landed and item 67
landed 2026-08-07 as `lem:P08-leibniz` (`Gevrey/Nonlinear/Decomposition.lean`) with `deps: []`, so
neither is the consumer the blueprint's item 37 note names.

## Compatibility notes

Declaration names differ from the blueprint's (`coeff_velocityMul_eq_deriv`,
`velocityMul_Seps_single`, `mixedL2_multiplier_le`, `Dfun1`/`Efun`/`Dfun`, `Dfun1_sq_le`,
`Efun_sq_le`). Each rename states what the declaration is actually about: the transform is
`srcFourier` and not `srcCoeff` (see above), the multiplier bounds name the finiteness they conclude,
and `Dfun1_sq_le`/`Efun_sq_le` are one lemma rather than two.

`sumMixedL2` and `sumMixedL2Sq` take the family of coefficient fields as an argument instead of
being tied to `B v^beta f_eps(t)`. It is the more useful shape, since the source applies the same
functional to two different families, and `Gevrey/Nonlinear/VelocityNorm.lean` now supplies the
source's own family (`weightedVelocityField W beta phi`) to it.

## Deferred tasks

**`sumMixedL2Sq` is real-valued where the source's `D(t)` is `[0,infinity]`** -- register id
`MATH-P08-sumMixedL2Sq-real`. Harmless at its only current consumer `eq:P08-D1`, where both readings
are true, and a live hazard at the next one: item 74 puts this functional on the right-hand side of
`thm:P08-main`, where a real `tsum` returning `0` on divergence turns a vacuously true tex statement
into a false-or-trivial Lean one. Decide the carrier before stating item 74, not after.


<a id="MATH-P08-vSeps-multiindex"></a>

**DISCHARGED. All four items are landed and sorry-free.** This section is the prose channel for the
register entry `MATH-P08-vSeps-multiindex`, and it is kept, not deleted, because the entry points
here: the historical statement of what was missing is below the line, and what replaced it is
above it.

- **blueprint item 34, `eq:P08-vSeps` at a general `gamma`** -- proved as
  `Nonlinear.srcFourierVelocityMul_sepsSymbol_expand` in
  `Gevrey/Nonlinear/VelocityExpansion.lean`, by induction on `|gamma|` from
  `velocityMul_sepsSymbol_single`'s case, i.e. **gate G4-A as decided**. The combinatorial half was
  isolated in `Base/MultiIndex.lean` (`prod_choose_add_single`, `sum_Iic_add_single`, over an
  opaque `AddCommMonoid`), which is what made the truncated-`N`-subtraction bookkeeping tractable;
  the blueprint's risk 5 was right that this is where the day goes.
- **item 35, `eq:P08-vSeps-comm`** -- `Nonlinear.sepsSymbol_mul_srcFourierVelocityMul`, same module.
- **item 37, `lem:P08-vSeps-norm`** -- `Nonlinear.memLp_summable_and_mixedL2_velocityField_sepsSymbol_le` in
  `Gevrey/Nonlinear/VelocityNorm.lean`, via `summable_and_mixedL2_weightMul_le` at
  `C = C(gamma,beta) Sigma^{(|beta|)}` and `Finset.le_fold_max` against `GammaConst`.
- **item 41, `lem:P08-H1`** -- `Nonlinear.exists_memLp_summable_and_mixedL2_bracket_velocityField_le`,
  same module, via `abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian` and `muConst 1`. Its
  constant depends on `(gamma, eps)` and blows up as `eps -> 0`; that is `rem:P08-eps-dep` and the
  row on that page says so in prose.

**What the discharge needed that was not anticipated**, and is the part worth carrying forward: a
triangle inequality for `CylinderFourier.mixedL2` over a finite sum. `AnalysisBase`'s
`Trilinear/FiberNorm.lean` defines the norm but proves no norm arithmetic, so it was built as
`Base/MixedL2Sum.lean` -- a scalar pulling out, countable `l^2` Minkowski, and the `Finset`
triangle inequality, all with the two finiteness clauses in conclusion position. It is a promotion
candidate on the same footing as `Base/CountableMinkowskiL2.lean`.

No `sorry`/`admit`/`axiom`.

---

*Historical, for the register:* what this section said while the four items were open was that the
route is induction from the `|gamma| = 1` case, that a bare-multi-index frequency-derivative rule
would be gate G4-B and a human decision, and that item 41's constant would legitimately blow up as
`eps -> 0`. All three held.
