---
module_path: LandauDamping/Gevrey/Nonlinear/Main.lean
import_path: LandauDamping.Gevrey.Nonlinear.Main
namespace: LandauDamping.Nonlinear
dependency_layer: Kinetic
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: thm:P08-main
    declaration: nonlinear_commutator_estimate
    status: partial
    divergence: The estimate is proved for any datum satisfying `Nonlinear.MainData` -- the
      reified form of `ass:P08-S` and `ass:P08-R` together with the coefficient relations for
      `S_eps`, `d^beta_eta sigma_eps` and the transport image, the four drift gates of
      `lem:P08-drift`, real-valuedness of the lift, and a descent map identified at `B w_alpha`
      and `L B w_alpha` -- rather than for `f_eps(t)` itself. Until 2026-08-09 this row read
      "because nothing in either repository jointly exhibits those relations at one profile";
      that is now false and the narrowing is different. The bundle **is** inhabited, by
      `Nonlinear.Witness.witnessMainData` and nondegenerately (`witness_nondegenerate`, eleven
      conjuncts including `BLw alpha /= LBW alpha`), and `Witness.witness_main_estimate` is this
      estimate read there; but that datum is a finite-mode Gaussian packet, not a solution of the
      regularized Vlasov-Poisson system, so the estimate is still not a statement about
      `f_eps(t)`. Further: `D(t)` is the real functional
      `sumMixedL2Sq` with its finiteness hypothesized and re-exported in conclusion position,
      where `eq:P08-Dfunctional` is `[0,infinity]`-valued and permits both sides to be `+infinity`;
      the left-hand side carries `(2 * Real.pi) ^ d`, the repository-to-source pairing
      normalization, whose exponent is `n` and equals `d` only because P08 runs at `n = d`; and
      `streamNormA` is the full-lattice density norm (`LBL-P07-F4`).
  - label: eq:P08-step2C
    declaration: abs_T_le_of_mainData
    status: partial
    divergence: Step 4's per-multi-index bound at the bundle: `prop:P08-decomp`'s identity and the
      four term bounds, converted through `lem:P08-vSeps-norm` and assembled by
      `abs_T_le_of_terms`. Same conditionality and same `(2 * Real.pi) ^ d` normalization as the
      `thm:P08-main` row; nothing is narrower about the arithmetic.
  - label: cor:P08-verbatim
    declaration: nonlinear_commutator_estimate_absorbed
    status: partial
    divergence: Carries `thm:P08-main`'s conditionality on `Nonlinear.MainData` and its
      `(2 * Real.pi) ^ d` normalization. Two further deliberate departures from the source's own
      text, both required by `\formal` item 8: the absorption hypothesis (D) of `eq:P08-D` is an
      **explicit hypothesis** and is not discharged, and `dotlam_neg` is a **free real** rather
      than `-deriv (lam P) t`, so the corollary imports neither P01's `lambda` nor
      `LDParameters`. The unconditional `prop:P08-verbatim` is not stated anywhere -- it is false
      at `t = 0` (`prop:P08-t0-failure`).
tags:
  - landau-damping
  - gevrey
  - kinetic
  - estimates
  - asymptotics
---

# P08 slice 11f -- `thm:P08-main` and `cor:P08-verbatim`

    (2pi)^d |sum_{|a| <= m} T_a|
      <= C_sharp <t>^2 ||A rho_eps(t)|| sum_{|b| <= m} ||F_b||^2
         + C_flat lambda <t>^{2-kappa} ||A rho_eps(t)|| D(t) ,

`kappa = sigma - q`, with `C_sharp = N_m^2 Gamma_m^2 (M_1 + P Omega_m)` and
`C_flat = N_m^2 Gamma_m^2 M_2`, exactly as `Nonlinear/Constants.lean` defines them.

## Read this first, and never one half of it

**`nonlinear_commutator_estimate` is a real theorem with a real proof, and its hypothesis bundle is
satisfied by no datum in either repository.** Both halves are true and neither may be dropped.

*The theorem half.* Every constant is `eq:P08-Csharp`'s, character for character; the parameters
`(s, sigma, C_W, gamma_W, lambda, eps, t)` are free reals; the proof is `prop:P08-decomp` composed
with `cor:P08-maincomm`, `lem:P08-V` and `lem:P08-S`, summed over `{|alpha| <= m}` by `eq:P08-D1`.
Nothing is axiomatized. In particular **this is the declaration that sums the per-`alpha` bounds
and asserts the result about `T_alpha`** -- the thing `MATH-P08-slices4to11` correctly said did not
exist until 2026-08-08, and the reason that entry is now closed.

*The conditional half.* It is proved for any datum satisfying `Nonlinear.MainData`. That bundle is
exhibited nowhere, and the all-zero datum satisfies it. So **"P08's headline is proved" must not
stand unqualified**: a citation of this declaration has to carry the bundle with it.
`MATH-P08-decomp-nonvacuity` and `MATH-P08-main-conditional`.

## Main theorems

- `abs_T_le_of_mainData` -- the per-multi-index bound of Step 4, at the bundle.
- `nonlinear_commutator_estimate` -- **item 74**, `thm:P08-main` (`eq:P08-main`).
- `nonlinear_commutator_estimate_absorbed` -- **item 75**, `cor:P08-verbatim` (`eq:P08-verbatim-proved`).

## Mathematical role

Step 5 is where `N_m` enters twice, which is why `C_sharp` carries `N_m^2`: once as the cardinality
of `{|alpha| <= m}` (`Finset.sum_le_card_nsmul`), once through `eq:P08-D1`'s Cauchy-Schwarz
(`Efun_sq_le`, `Dfun1_sq_le`). `Gamma_m` likewise enters squared, in `abs_T_le_of_mainData`, where
`cor:P08-maincomm`'s carrier norms `||B w_a^||` and `||<.>^{s/2} B w_a^||` are converted into
`Gamma_m E(t)` and `Gamma_m D_1(t)` by `lem:P08-vSeps-norm`.

## The hypothesis audit: six side conditions plus `0 < eps`

`0 < s`, `s < 1`, `q <= sigma`, `0 <= lambda`, `0 < C_W`, `1 <= gamma_W`, plus `0 < eps` and
`0 <= t`. All are inside `ass:P08-params`, `ass:P08-W`, `def:P08-Seps` and `ass:P08-R`. The
approved blueprint's enumeration said "exactly five" and omitted `0 <= lambda` and `0 < eps`; both
are needed (`abs_inner_commutator_le` and `trilinear_T0` take the first, items 31 and 37 the
second) and neither is a forbidden parameter.

**There is no `LDParameters` on this path**, transitively: `Csharp`, `Cflat`, `M1`, `M2`, `Pconst`,
`GammaConst`, `OmegaConst`, `Nm`, `Sq` and `qOrder` are all `(d m : N) (s sigma C_W : R)` or less,
and `abs_inner_commutator_le`, `trilinear_T0`..`T4`,
`memLp_summable_and_mixedL2_velocityField_sepsSymbol_le` and `decomposition_composed` take none. So
**`m > d/2` never enters**, and neither does `s > 1/3`, `s < s_*`, `b > 6`, `sigma > b + d + 10`,
`0 < a < 1`, the Penrose condition, any smallness hypothesis, any property of `theta_eps`, or (T).
That is `rem:P08-unused` realized at type level and it is why `\formal` item 9 exists.

`hWre` and `hWev` are threaded and **not used by either proof**. They are what makes
`MainData.hEfield` satisfiable at all: `lem:P08-drift`'s field is real by type, while
`E_eps(t, .)` is real only when `W-hat` is real and even (`lem:P08-real`(ii)). `MATH-P08-Wreal`,
whose trigger names exactly this second consumer.

## `D(t)`'s carrier, and why the decision was forced

`eq:P08-Dfunctional` is `[0,infinity]`-valued and `rem:P08-R-is-rhs` lets `thm:P08-main` hold
vacuously with `D(t) = +infinity`. The Lean `D(t)` is the real `sumMixedL2Sq`, and that is forced
rather than chosen: `abs_inner_commutator_le` already requires `hmemD`/`hsumD` at `w_alpha`, which
this theorem can only obtain from `D(t) < infinity` at `f` through item 37. Every finiteness the
`[0,infinity]` reading would permit to be `+infinity` is therefore a **conjunct of the
conclusion** -- `ennStreamNormA ... /= top` and, for every `alpha` of degree `<= m`, the two
`ennMixedL2 ... /= top` -- so nothing can satisfy the bound through `toReal top = 0` or a
non-summable real `tsum`. The `[0,infinity]` alternative was priced at +250 lines and declined
(gate G74-D-B). `MATH-P08-sumMixedL2Sq-real`, closed in the commit that landed this page.

## `prop:P08-verbatim` is not stated, here or anywhere

`cor:P08-verbatim` takes (D) explicitly and `dotlam_neg` is a free real, so it imports neither
P01's `lambda` nor `LDParameters`. The unconditional `prop:P08-verbatim` is **false at `t = 0`**
(`prop:P08-t0-failure`); `\formal` item 8 forbids stating it and gate G5-A refused formalizing the
counterexample. `MATH-P08-t0` and `DEC-10` are untouched.

## Downstream users

None yet. P09 does not exist.

## Compatibility notes

**No `main_...` alias in `Book/MainResults.lean`, deliberately**, on the precedent that module
records for P07: the public surface is for results a downstream consumer could cite, and this one
cannot be cited without carrying `MainData`. The `#print axioms` lines for both headlines **are**
in `Meta/AxiomsAudit.lean`, so the audit does not shrink while the alias waits, and
`MATH-P08-main-conditional`'s trigger fires when an alias is added.

## Deferred tasks

`MATH-P08-main-conditional` -- what this module's rows disclose, in one place: conditionality on
`MainData`, the `(2 * Real.pi) ^ d` normalization with Audit 6's `n`-versus-`d` caveat, the
full-lattice `streamNormA`, and the alias decision above. `MATH-P08-decomp-nonvacuity` remains
open and is now the whole residual of P08's item list.
