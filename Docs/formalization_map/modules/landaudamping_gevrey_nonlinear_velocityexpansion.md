---
module_path: LandauDamping/Gevrey/Nonlinear/VelocityExpansion.lean
import_path: LandauDamping.Gevrey.Nonlinear.VelocityExpansion
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-vSeps
    declaration: srcFourierVelocityMul_sepsSymbol_expand
    status: partial
    divergence: the analytic content is `eq:P08-vSeps` at a general multi-index exactly --
      `widehat{v^gamma S_eps h} = sum_{beta <= gamma} C(gamma,beta) i^{|beta|} (d^beta_eta sigma_eps)
      . widehat{v^{gamma-beta} h}` with `C(gamma,beta) = multiChoose gamma beta` -- and the
      narrowings are two, both inherited rather than new. **First**, the statement is **fibrewise**:
      it is an identity between velocity transforms `Background.srcFourier` of the mode-`k` fibers,
      not between mixed coefficient fields `srcCoeff`, and the two fibers of `h` and of `S_eps h`
      are supplied as separate functions `phi`, `psi` linked by the hypothesis
      `hSeps : widehat{psi} = sigma_eps(k,.) widehat{phi}` rather than derived from a single `h`.
      This is forced by exactly the seam recorded on
      `landaudamping_gevrey_nonlinear_velocityweight.md`: no mixed-coefficient form of
      `eq:P08-calculus` exists in this repository, because commuting `v_j` past `fiberCoeff` needs
      `v_j . F` to be `L^2`. It costs nothing downstream -- `fiberL2` depends only on `F k`, so the
      mixed statement follows by `funext k` at the point of use -- but it is a narrowing of the
      display. **Second**, the velocity-moment hypothesis is the repository's disclosed form
      `forall p <= |gamma|, Integrable (|v|^p |phi v|)` plus `AEStronglyMeasurable`, rather than the
      source's single `<v>^{|gamma|} u in L^1`; the two are equivalent but the equivalence is not in
      Mathlib and is not proved here. It is required at **every** order `p <= |gamma|`, which is
      what licenses each inductive step. Inherited verbatim from
      `Background.calculus_deriv_fourier` via `srcFourier_velocityMul_eq_deriv`.
      **Third, recorded for the consumer rather than as a narrowing:** the statement is universally
      quantified over a witness `psi` satisfying `hSeps`, which is **more general** than the source's
      determined `S_eps h` and is not a weakening. **Updated 2026-08-07.** This clause used to add
      that `hSeps` "is not dischargeable from anything in this repository", because
      `FieldTrace.Seps` is coefficient-side only, because there is no physical-space `S_eps`, and
      because there is no velocity-side inverse transform. The last two were not needed:
      `Nonlinear.srcFourier_fiberCoeff_of_srcRealizes` (`Gevrey/Nonlinear/SepsWitness.lean`)
      discharges `hSeps` from the `L^2` element the bounded-multiplier theorem produces at the
      dilated symbol, using only `sigma_eps <= 1`. Two `L^1` hypotheses on the two fibres remain,
      the second of which the construction cannot supply (`MATH-P08-Seps-fibre-L1`), and a consumer
      must still instantiate the triple at `f_eps`.
  - label: eq:P08-vSeps-comm
    declaration: sepsSymbol_mul_srcFourierVelocityMul
    status: partial
    divergence: `widehat{S_eps(v^gamma h)} = widehat{v^gamma S_eps h} - sum_{0 != beta <= gamma}
      C(gamma,beta) i^{|beta|} (d^beta_eta sigma_eps) . widehat{v^{gamma-beta} h}` -- the punctured
      sum being over `(Finset.Iic gamma).erase 0`. Exactly `eq:P08-vSeps` rearranged, so it carries
      the **same two narrowings** as the row above and no others: fibrewise on `srcFourier` with the
      two fibers supplied separately, and the disclosed integrability form. The left-hand side is
      spelled `sigma_eps(k,eta) . widehat{v^gamma h}(k,eta)`, which is `widehat{S_eps(v^gamma h)}`
      by `def:P08-Seps` -- the same reading `hSeps` gives, applied at the multi-index `gamma`
      instead of at `0`. `psi` is still universally quantified, but as of 2026-08-07 `hSeps` can be
      discharged, by `Nonlinear.exists_seps_fibre_pair` (`Gevrey/Nonlinear/SepsWitness.lean`), which
      constructs the pair from any `L^2` profile up to the two `L^1` fibre hypotheses recorded
      there. A consumer must still instantiate it.
tags:
  - landau-damping
  - gevrey
  - gaussian-regularizer
  - velocity-moment
  - multi-index
  - leibniz
  - fourier-coefficient
  - asymptotics
---

# P08 slice 4 -- `eq:P08-vSeps` at a general multi-index, and its commutator form

`S_eps` does not commute with multiplication by `v^gamma`. `eq:P08-vSeps` is the exact expansion of
the mismatch, and `eq:P08-vSeps-comm` is the same identity with the `beta = 0` term -- the one that
*is* `S_eps(v^gamma h)` -- moved to the other side.

## Main definitions

- `velocityMonomial` -- `v^gamma = prod_j v_j^{gamma_j}`, complex-valued; the exact term
  `Background.calculus_deriv_fourier_multiIndex` already carries.
- `srcFourierVelocityMul` -- `widehat{v^delta u}`, the velocity transform of the monomial-weighted
  profile: the object the multiplier `d^beta_eta sigma_eps` is applied to on the right of
  `eq:P08-vSeps`.

## Main theorems

- `velocityMonomial_zero`, `velocityMonomial_add_single` -- `v^0 = 1` and `v^{gamma+e_i} = v_i v^gamma`, the only algebraic facts the induction uses.
- `continuous_velocityMonomial`, `norm_velocityMonomial_le` -- continuity, and `|v^gamma| <= |v|^{|gamma|}`.
- `aestronglyMeasurable_velocityMonomial_mul`, `integrable_norm_pow_mul_velocityMonomial_mul` -- **the velocity-moment budget**: the monomial costs exactly `|delta|` moments and nothing else.
- `srcFourierVelocityMul_apply`, `srcFourierVelocityMul_zero` -- unfolding, and the `delta = 0` case.
- `differentiableAt_srcFourierVelocityMul` -- `widehat{v^delta u}` is differentiable from one moment above `|delta|`.
- `srcFourierVelocityMul_add_single` -- **`eq:P08-calculus` at `|delta| = 1` applied to a monomial-weighted profile**, the only Fourier-side input of the whole expansion.
- `srcFourierVelocityMul_sepsSymbol_expand` -- **`lem:P08-vSeps` / `eq:P08-vSeps`** at a general multi-index.
- `sepsSymbol_mul_srcFourierVelocityMul` -- **`eq:P08-vSeps-comm`**.

## Mathematical role

### Gate G4-A: the two peels happen on opposite sides

This is the whole design of the module. One step of the induction on `n = |gamma|` needs two
different "peel one derivative" facts, and they are peeled on **different sides of the transform**:

* on the symbol side, `d_{eta_i}(d^beta_eta sigma_eps) = d^{beta+e_i}_eta sigma_eps`
  (`CoordSobolev.euclidCoordDerivFamily_add_single`). This **is** Clairaut, and it is affordable
  only because `sigma_eps` is a Gaussian and so `C^inf` for free (`contDiff_sepsSymbol`);
* on the profile side, `i d_{eta_i} widehat{v^delta h} = widehat{v^{delta+e_i} h}`, which is
  `eq:P08-calculus` at order one. It needs **no** Clairaut and no smoothness of `h-hat` beyond what
  the velocity moments of `h` already give.

G4-B, the tex's own route, would prove `widehat{v^gamma u} = i^{|gamma|} d^gamma_eta u-hat` at a bare
multi-index and then apply a multi-index Leibniz rule -- which has to peel the profile side too, at
finite order, where Mathlib has permutation symmetry of `iteratedFDeriv` only for analytic
functions. It was measured and rejected; the full pricing is on
`landaudamping_gevrey_nonlinear_velocityweight.md`. **Nothing here proves the bare-multi-index
frequency-derivative rule, and nothing here builds a general multi-index Leibniz rule.**

### The combinatorics is in the base layer, on purpose

Pascal's rule for `C(gamma,beta) = prod_j C(gamma_j, beta_j)` and the reindexing of
`sum_{beta <= gamma+e_i}` into two sums over `Finset.Iic gamma` are
`MultiIndex.prod_choose_add_single` and `MultiIndex.sum_Iic_add_single`, in `Base/MultiIndex.lean`,
stated over an opaque `AddCommMonoid` so that no derivative, transform or norm can appear in them.
The reason is that **truncated `N` subtraction is the one hazard of this induction**: `beta - e_i` is
`beta` again when `beta_i = 0` (so the naive Pascal rule is false there), and
`(gamma+e_i) - beta != (gamma-beta)+e_i` when `beta_i > gamma_i` (so the reindexing needs
`beta <= gamma`). Both are `Base/MultiIndex.lean`'s `prod_choose_add_single`'s guard and
`add_single_sub_of_le`'s hypothesis. Splitting the two failure modes into separate files is what made
them debuggable separately.

`multiChoose` stays in `Nonlinear/Constants.lean` where `eq:P08-Gamma` needs it; the base-layer
lemmas write `prod_j Nat.choose (gamma j) (beta j)` out, which is `multiChoose`'s definitional body,
so the P08 site closes the gap by `rfl`.

### The velocity-moment budget

`integrable_norm_pow_mul_velocityMonomial_mul` is the bookkeeping that makes the induction descend:
from `|v|^p |u| in L^1` for all `p <= N` it gives `|v|^p |v^delta u| in L^1` whenever
`p + |delta| <= N`, by dominating `|v^delta| <= |v|^{|delta|}`. Every application of
`eq:P08-calculus` in the step is at order one, so the step consumes exactly one moment, and the
hypothesis is inherited at one lower order.

## Downstream users

`Gevrey/Nonlinear/VelocityNorm.lean` (blueprint items 37, 41). The intended further consumers are
blueprint item 69, which landed 2026-08-07 still carrying `hSeps` as a hypothesis (twice --
Steps 1 and 3 each need one instance), and blueprint item 68, which landed 2026-08-07
(`Gevrey/Nonlinear/Decomposition/L2.lean`) and consumes `srcFourierVelocityMul` through the two
reuse certificates `symbolBMul_velocityMul` / `bracketSymbolBMul_velocityMul`. **Not** items 65 or
67: both have landed and neither consumes this expansion -- item 65 takes a `PacketCFourier`, and item 67
(`lem:P08-leibniz`, `Gevrey/Nonlinear/Decomposition.lean`) is a physical-space differentiation
identity with `deps: []`.

## Compatibility notes

Declaration names differ from the blueprint's `velocityMul_Seps_expand` and
`Seps_velocityMul_expand`. Each rename states what the declaration is actually about: the transform
is `srcFourier` on a fiber and not `srcCoeff` on the mixed field, and the direction of
`eq:P08-vSeps-comm` is spelled as the identity for `sigma_eps . widehat{v^gamma h}` rather than as
an operator equation.

`srcFourierVelocityMul` is a named `def` rather than an inline expression because it appears eight
times in the statement of `eq:P08-vSeps` and because it is the source's own object
(`widehat{v^delta h}`), not an abbreviation for convenience.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- <a id="MATH-P08-Seps-witness"></a>**`MATH-P08-Seps-witness` -- the `S_eps` fibre pair these
  statements quantify over is now constructed, up to one `L^1` hypothesis.** Every declaration here
  takes the profile fibre `phi` and the regularized fibre `psi` as separate arguments linked by
  `hSeps`. **Updated 2026-08-07.** This entry previously said the hypothesis "is not dischargeable
  from anything in either repository", and gave as reasons that `FieldTrace.Seps` is coefficient-side
  only, that there is no physical-space `S_eps`, and that there is no velocity-side inverse transform.
  The last two turned out not to be needed: `Nonlinear.srcFourier_fiberCoeff_of_srcRealizes`
  (`Gevrey/Nonlinear/SepsWitness.lean`) discharges `hSeps` from the `L^2` element the
  bounded-multiplier theorem produces at the dilated symbol, using only that `sigma_eps <= 1`, and
  `Nonlinear.exists_seps_fibre_pair` packages it. What is left is one hypothesis the construction
  cannot supply, `Integrable (fiberCoeff Psi k)` -- needed because `srcRealizes` is a.e. and `hSeps`
  is pointwise, so the upgrade goes through continuity -- filed as `MATH-P08-Seps-fibre-L1`, plus the
  consumer obligation of instantiating at `f_eps`. This is **not** a weakening: it generalizes the
  source, whose `S_eps h` is a determined object. Filed because it is the same class as the closed
  `MATH-P08-PacketC-nonvacuity` one level down -- a statement quantified over a witness nothing
  constructs, which **no gate here can see**, `check_axioms` inspecting the proof term rather than
  whether the hypotheses are meetable. The difference is that this is a hypothesis on *data* rather
  than a structure needing a term, so the fix is a construction or a coefficient-side restatement of
  the consumers, and it should be decided while planning item 69. **Updated 2026-08-07:** it
  is *not* owed by item 67, which landed as `lem:P08-leibniz` in
  `Gevrey/Nonlinear/Decomposition.lean` and mentions no `S_eps` at all; item 68 landed the same day
  and did **not** decide it either -- `B_velocityMul_Seps_Lg_memL2` carries the same `(phi, psi,
  hSeps)` triple as item 37 rather than constructing it.
- `velocityMonomial` is plausibly `AnalysisBase` material -- it is the multi-index, complex-valued
  twin of `CylinderFourier.wordMonomial` (word form, real-valued) and of
  `RegularizedVP.Carrier.vMonomial` (multi-index, real-valued). Three spellings of one object across
  two repositories is a drift surface. Not promoted here because the P08 statements need exactly the
  spelling `Background.calculus_deriv_fourier_multiIndex` already uses, and because a promotion
  should unify all three at once rather than add a fourth.
