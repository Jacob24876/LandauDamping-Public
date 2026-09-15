---
module_path: LandauDamping/Gevrey/Nonlinear/VelocityNorm.lean
import_path: LandauDamping.Gevrey.Nonlinear.VelocityNorm
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-vSeps-norm
    declaration: memLp_summable_and_mixedL2_velocityField_sepsSymbol_le
    status: partial
    divergence: the estimate is `eq:P08-vSeps-norm` exactly --
      `||M B v^gamma S_eps f|| <= Gamma_m sum_{|beta| <= m} ||M B v^beta f||` for `|gamma| <= m`,
      with `B = sobolevGevreyWeight (sigma+1) lam s` and `Gamma_m` the `eq:P08-Gamma` constant,
      **and with no `eps` on the right** -- and the conclusion additionally carries, in conclusion
      position, that the left-hand field is in the space: `MemLp` of every fibre and `Summable` of
      the squared fibre norms. That is required rather than optional, per blueprint item 36's stated
      rule, because `mixedL2` returns `0` on either of its two junk branches, so an
      inequality-only conclusion would be satisfiable with the field outside the space. It is a
      strengthening relative to the item text, not a narrowing.
      The narrowings are three. **First**, the coefficient
      fields are built from the mode-`k` fibers `phi`, `psi` of `f_eps` and `S_eps f_eps`, supplied
      as separate functions linked by `hSeps`, because `eq:P08-vSeps` is fibrewise; see the row for
      `eq:P08-vSeps` on `landaudamping_gevrey_nonlinear_velocityexpansion.md` for why, and note that
      `fiberL2` depends only on `F k` so nothing downstream is affected. **Second**, the velocity
      moments are hypothesized at every order `p <= m` in the repository's disclosed form
      `Integrable (|v|^p |phi k v|)` plus `AEStronglyMeasurable`, not as the source's single
      `<v>^m u in L^1`. **Third**, the `MemLp`/`Summable` finiteness of the family
      `beta |-> M B v^beta f` is a **hypothesis**, and it is not removable: `mixedL2` is
      `sqrt(sum' k, (eLpNorm .).toReal^2)`, so a non-`L^2` fiber and a non-summable family both read
      `0`, and the triangle inequality over the `beta`-sum is false without it. That finiteness is
      exactly `ass:P08-R`(Rb) and nothing more. **Not a narrowing, and recorded because the
      blueprint lists it:** the hypothesis `0 <= M` is absent, because the proof does not use it --
      `M` enters only inside the field being multiplied, never as the multiplier whose modulus is
      bounded -- so the Lean statement holds for every real `M` and is *stronger* than the item text
      in that one respect. Both instances used downstream (`M = 1`, `M = <k,eta>^{s/2}`) are
      nonnegative anyway. **Fourth, recorded for the consumer rather than as a narrowing:** `hSeps`
      is **now dischargeable**, as of 2026-08-07:
      `Nonlinear.srcFourier_fiberCoeff_of_srcRealizes` (`Gevrey/Nonlinear/SepsWitness.lean`) produces
      `hSeps` for the pair `(fiberCoeff h k, fiberCoeff Psi k)`, where `Psi` is the `L^2` element the
      bounded-multiplier theorem gives at the dilated symbol. Neither a physical-space `S_eps` nor a
      velocity-side inverse transform turned out to be needed. The statement is still universally
      quantified over `psi`, and two hypotheses stand between the construction and an instance at
      `f_eps`: `Integrable (fiberCoeff h k)` and `Integrable (fiberCoeff Psi k)`, the second of which
      is not provable from the construction (register entry `MATH-P08-Seps-fibre-L1`). So a consumer
      must still supply the triple `(phi, psi, hSeps)`, but can now get it from
      `Nonlinear.exists_seps_fibre_pair` rather than assume it.
  - label: lem:P08-H1
    declaration: exists_memLp_summable_and_mixedL2_bracket_velocityField_le
    status: partial
    divergence: >-
      the source's conclusion is a MEMBERSHIP -- `B w_gamma = B v^gamma S_eps f_eps(t)` lies in
      `H^1(T^d x R^d)` (tex 1819-1824) -- and the `C E(t)` bound is a step in its proof. The Lean
      conclusion carries both: `exists C, 0 <= C and (MemLp of every fibre) and (Summable of the
      squared fibre norms) and ||<k,eta> B v^gamma S_eps f|| <= C E(t)`, with
      `E(t) = sum_{|beta| <= m} ||B v^beta f||` and the constant bound **outside** `phi`, `psi`, `k`
      and `eta`, depending only on `(d, m, gamma, eps)`. The two finiteness clauses are the
      load-bearing half and are not optional: `mixedL2` is `sqrt(sum' k, (eLpNorm .).toReal^2)` and
      returns `0` on either of two junk branches, so `mixedL2 X <= C E` is satisfiable with `X`
      outside the space, and slices 6 and 10 cite this lemma precisely for the membership. Blueprint
      item 36 states the rule ("do not state the inequality alone").
      WHAT REMAINS NARROWER THAN THE SOURCE is that the membership is the mixed-`l^2_k L^2_eta` one
      on the coefficient side, not literally `H^1(T^d x R^d)` on the physical side. Precisely: the
      Lean states the coefficient-side finiteness that the tex's own proof (tex 1826-1830) reduces
      `H^1` membership to, and **the reduction itself is unformalized**. It has TWO missing halves,
      and only the first is a missing carrier. FIRST, there is no physical-space `S_eps` to state the
      membership about. SECOND, and this is the one an auditor should not have to rediscover, **there
      is no coefficient-side characterization of `H^1` in either repository at all** -- and
      `parseval_mixed` is the *unweighted* `L^2` Parseval only -- so the step in which `<k,eta>`
      dominates the symbols `1, i k_j, i eta_j` is not available as a lemma. **Updated 2026-08-07:**
      the clause "nothing computes the mixed coefficient of `d_{z_j} u` or `d_{v_j} u`" was true when
      written and is not any more. `CylinderFourier.mFourierCoeff_lineDeriv` and
      `CylinderFourier.mFourierCoeff_coordDerivX_lift` compute the position one and
      `CylinderFourier.srcFtCLM_lineDerivOp` the velocity one, and
      `Nonlinear.isDtCoeff_of_shiftedVelocityDeriv` assembles both. **What is still missing is the
      domination step itself** -- no lemma says `<k,eta>` dominates the three symbols, and nothing
      identifies the bracket-weighted mixed norm with an `H^1` norm. So this row must still NOT be
      read as "the identification is available and applied";
      it is "the coefficient-side half is proved and the identification is not formalized".
      THE WEIGHT ITSELF IS EXACT, checked convention by convention at the re-audit, which is why
      items 68 and 69 will consume the right object: `mixedBracket k eta` is
      `sqrt(1 + |k|^2 + ||eta||^2)` with `latticeToEuclidean` carrying no `2 pi`, matching the source's
      `R^2 = 1 + |k|^2 + |eta|^2` (tex 967-968); `mFourierCoeff` is against integer characters on the
      `2 pi`-box, so position differentiation corresponds to `i k_j` with no factor of `2 pi` left
      over; `srcFourier`'s kernel is `e^{-i<v,eta>}`, so velocity differentiation corresponds to
      `i eta_j`; and `parseval_mixed` is constant-free in this normalization. The bracket is the `H^1`
      weight, not a proxy for it.
      THE EPS-DEPENDENCE IS THE POINT AND IS LEGITIMATE, and this sentence exists so that no auditor
      reads it as an eps-uniformity failure. The witness is
      `sum_{beta <= gamma} C(gamma,beta) H1Const eps beta` with
      `H1Const eps beta = kappa_beta eps^{|beta|} mu_1 / eps`, which carries a factor `eps^{-1}` and
      therefore **blows up as eps decreases to 0**. That is `rem:P08-eps-dep`: `lem:P08-H1` exists
      only to license an identity -- that the bracket-weighted field lies in the mixed `L^2` space at
      all, at fixed eps -- and it appears in **no** constant of `eq:P08-Csharp`, both of whose
      constants come from `eq:P08-sigma-deriv`'s eps-free `Sigma^{(n)}` through `Gamma_m`. No
      eps-uniform bound of this shape can exist, because the bracket is unbounded while `sigma_eps`
      does not decay in `(k,eta)` at fixed eps. The remaining narrowings are the same three as the
      row above and are inherited from it, since this is the same shared estimate at a different
      multiplier bound: fibrewise coefficient fields with the two fibers supplied separately, the
      disclosed integrability form at every order `p <= m`, and the `MemLp`/`Summable` finiteness of
      the `E`-family as a hypothesis. As in the row above, `psi` is still universally quantified, but
      `hSeps` is no longer undischargeable: `Nonlinear.exists_seps_fibre_pair` constructs the pair
      from any `L^2` profile, up to the two `L^1` fibre hypotheses recorded there. A consumer must
      still instantiate it at `f_eps`.
tags:
  - landau-damping
  - gevrey
  - gaussian-regularizer
  - velocity-moment
  - multiplier-bound
  - mixed-l2
  - eps-dependence
  - toreal-top-trap
  - asymptotics
---

# P08 slice 4 -- the norms of the velocity mismatch

`eq:P08-vSeps` is an exact identity; this module is where it becomes an estimate. Taking mixed
`l^2_k L^2_eta` norms turns it into a multiplier bound per term, and the two labelled consequences
differ **only in which multiplier bound is used**.

## Main definitions

- `weightedVelocityField` -- `W . widehat{v^beta h}`, one member of the family that
  `eq:P08-Efunctional` and `eq:P08-Dfunctional` sum over.
- `vSepsTermSymbol` -- the symbol of the `beta`-th term of `eq:P08-vSeps` once the left-hand weight
  has been split as `Theta . W`: `C(gamma,beta) . Theta(k,eta) . d^beta_eta sigma_eps(k,eta)`.
- `H1Const` -- **`lem:P08-H1`'s per-`beta` constant** `kappa_beta eps^{|beta|} mu_1 / eps`.

## Main theorems

- `weightedVelocityField_apply` -- unfolding.
- `abs_vSepsTermSymbol_le`, `aestronglyMeasurable_vSepsTermSymbol` -- the term symbol's bound and measurability.
- `memLp_summable_and_mixedL2_velocityField_mul_le` -- **the shared estimate**: what `eq:P08-vSeps` becomes once any multiplier bound `|Theta . d^beta_eta sigma_eps| <= K_beta` is supplied.
- `sum_multiChoose_mul_SigmaConst_le_GammaConst` -- **`eq:P08-Gamma` dominates each of its own brackets**, one `Finset.le_fold_max`.
- `memLp_summable_and_mixedL2_velocityField_sepsSymbol_le` -- **`lem:P08-vSeps-norm` / `eq:P08-vSeps-norm`**.
- `H1Const_nonneg`, `abs_mixedBracket_mul_euclidCoordDerivFamily_sepsSymbol_le` -- the bracket-weighted multiplier bound of `lem:P08-H1`.
- `exists_memLp_summable_and_mixedL2_bracket_velocityField_le` -- **`lem:P08-H1`**.

## Mathematical role

### Two labelled results, one estimate, two multiplier bounds

`memLp_summable_and_mixedL2_velocityField_mul_le` takes a real left factor `Theta` and a per-`beta`
bound on `|Theta . d^beta_eta sigma_eps|`, and returns three things: `MemLp` of every fibre of
`Theta W v^gamma S_eps f`, `Summable` of its squared fibre norms, and
`||Theta W v^gamma S_eps f|| <= (sum_{beta <= gamma} C(gamma,beta) K_beta) sum_{|beta| <= m} ||W v^beta f||`.
Nothing about `sigma_eps` beyond the supplied bound is used. The two consequences:

* **`lem:P08-vSeps-norm`** at `Theta = 1`, `K_beta = Sigma^{(|beta|)}`
  (`abs_euclidCoordDerivFamily_sepsSymbol_le_one`, which is `eq:P08-sigma-deriv`'s **eps-uniform**
  form). The `beta`-sum is then `<= Gamma_m` by one `Finset.le_fold_max`, because `eq:P08-Gamma`
  *defines* `Gamma_m` as `max_{|gamma| <= m} sum_{beta <= gamma} C(gamma,beta)Sigma^{(|beta|)}` --
  i.e. the bookkeeping shape is already the definition's shape, which is the whole reason that step
  is one line.
* **`lem:P08-H1`** at `Theta = <k,eta>`, `K_beta = H1Const eps beta`. The extra bracket is absorbed
  by rescaling `eq:P08-sigma-deriv`'s Gaussian form to `u = eps<k,eta>` and applying
  `mu_1 = sup_{u >= 0} u e^{-u^2/2}` (`pow_mul_gaussian_le_muConst` at `n = 1`), which costs exactly
  one factor of `eps^{-1}`.

### The `eps^{-1}` of `lem:P08-H1`, and why it is not a defect

`H1Const eps beta` is written `kappa_beta eps^{|beta|} mu_1 / eps` and **not** `eps^{|beta|-1}`: in
truncated `N` subtraction the latter reads `eps^0 = 1` at `|beta| = 0`, which is a different and
false constant. So the `eps^{-1}` is visible in the definition, and it does blow up as `eps`
decreases to 0.

`rem:P08-eps-dep` is the licence. `lem:P08-H1` is used to establish that
`<grad> B v^gamma S_eps f_eps` lies in the space at all, at fixed `eps`, so that the identities of
slice 6 can be written down; it enters no constant of `eq:P08-Csharp`. The constants that must be
eps-uniform -- `C_sharp` and `C_flat` -- come from `Sigma^{(n)}` through `Gamma_m`, and
`Gamma_m`'s signature `(d m : N)` is the mechanical certificate that they do not see `eps`. An
eps-uniform version of `lem:P08-H1` is moreover impossible: `<k,eta>` is unbounded and `sigma_eps`
does not decay in `(k,eta)` at fixed `eps`.

### The finiteness is in BOTH positions, and both junk branches are why

`mixedL2 F = sqrt(sum' k, fiberL2 F k ^ 2)` with `fiberL2 = (eLpNorm .).toReal` has **two** silent
zeros: a fiber outside `L^2` reads `0` because `(top).toReal = 0`, and a non-summable family reads
`0` because a real `tsum` of a non-summable family is `0`.

**In hypothesis position**, on the input family: the triangle inequality over the finite `beta`-sum
is false without finiteness of the summands, so the module hypothesizes it for
`beta |-> W v^beta f` and re-derives it for each term through `def:P08-mult`'s two forms.

**In conclusion position**, on the output field: every estimate here concludes `MemLp` of each fibre
and `Summable` of the squared fibre norms *beside* the bound. This is not decoration and it is what
the audit of the first landing caught. `lem:P08-H1`'s conclusion in the source is a **membership**
(`B w_gamma in H^1`, tex 1819-1824) and the `C E(t)` estimate is a step in its proof; because
`mixedL2` returns `0` on either junk branch, `mixedL2 X <= C E` is satisfiable with `X` outside the
space, so an inequality-only statement does not deliver the thing slices 6 and 10 cite the lemma
for. Blueprint item 36 states the rule in so many words -- *do not state the inequality alone* -- and
`memLp_and_fiberL2_weightMul_le` / `summable_and_mixedL2_weightMul_le` in
`Nonlinear/VelocityWeight.lean` already obeyed it. The clauses cost nothing: they are two of the
three components `Base/MixedL2Sum.lean`'s `memLp_summable_and_mixedL2_sum_le` already returns, and
the pointwise expansion identifies the left-hand field with the sum they are about. Finiteness in,
finiteness out -- which is what lets several of these compose.

`Base/MixedL2Sum.lean` carries the same discipline.

## Downstream users

None yet. `eq:P08-vSeps-norm` is intended at `M = 1` in the commutator assembly (item 65) and at
`M = <k,eta>^{s/2}` in the dissipation term; `lem:P08-H1` is consumed by the slice-6 identities.
The blueprint's item 37 attributes the second instance to "item 67", which is a wrong
cross-reference: item 67 landed 2026-08-07 as `lem:P08-leibniz` in
`Gevrey/Nonlinear/Decomposition.lean`, carries `deps: []`, and consumes nothing here.

## Compatibility notes

Declaration names differ from the blueprint's `mixedL2_weighted_velocityMul_Seps_le` and
`memHone_sobolevGevreyWeight_velocityMul_Seps`. The renames name the coefficient-side objects the
statements are actually about (`weightedVelocityField`) and, for `lem:P08-H1`, the `exists C` shape.

The blueprint states items 37 and 41 as two independent theorems. They are proved here as two
instances of `memLp_summable_and_mixedL2_velocityField_mul_le`, which is *not* a weakening of either: the shared
lemma's conclusion is the `sum_{beta <= gamma} C(gamma,beta)K_beta` form, and each item's own
constant (`Gamma_m`, resp. the `exists C` witness) is derived from it separately. Factoring them was
the alternative to duplicating seventy lines.

`0 <= M` is absent from item 37's signature; see that row's `divergence:`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- <a id="MATH-P08-cylinder-H1-char"></a>**`MATH-P08-cylinder-H1-char` -- the `H^1` clause of
  `lem:P08-H1`'s divergence, and what would delete it.** The row above records that no coefficient-side
  characterization of `H^1` exists in either repository. A plan for one exists and was costed at 11
  declarations / ~260 lines (`_formalization/p08_h1_synthesis_bridge.blueprint.md`, its Deliverable B,
  items 7-17); it was **deliberately deferred at the 2026-08-07 gate**, and the reason is worth knowing
  before anyone re-funds it. It was proposed on the ground that it would also unblock blueprint item
  69 -- **and that was false.** Item 69's `H^1` need routes through item 57, whose Lean form
  `Nonlinear.drift_pairing_eq_zero_of_real` has **no `H^1` hypothesis**: `ContDiff R top` plus six
  gated hypotheses, no `mixedBracket`, no `MemLp`, and its own row says smoothness replaces `H^1`.
  So this work is a **fidelity** improvement to the row above and not an unblocking of anything.
  Note also what it would *not* reach: the literal `H^1(T^d x R^d)` of tex 1819-1824 needs a
  weak-derivative theory that exists in neither repository nor Mathlib, so items 7-17 would
  characterize the *Fourier-defined* `H^1` by Fourier-defined derivatives, and this row stays
  `partial` either way.
- **The `mixedL2` norm arithmetic this module needs is not in `AnalysisBase`.** The triangle
  inequality over a `Finset`, countable `l^2` Minkowski, and "a scalar pulls out" were built as
  `Base/MixedL2Sum.lean`, a quarantined promotion candidate on the same footing as
  `Base/CountableMinkowskiL2.lean`. `AnalysisBase`'s `Trilinear/FiberNorm.lean` defines `fiberL2`
  and `mixedL2` and proves nonnegativity, the Bochner reconciliation, shift invariance and the two
  `CoeffL2` certificates -- but no norm arithmetic. Promotion is a file move.
