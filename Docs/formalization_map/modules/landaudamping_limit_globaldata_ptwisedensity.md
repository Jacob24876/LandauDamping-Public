---
module_path: LandauDamping/Limit/GlobalData/PtwiseDensity.lean
import_path: LandauDamping.Limit.GlobalData.PtwiseDensity
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: partial
tags:
  - density
  - pointwise-estimate
  - schur-test
  - gevrey
  - r6r7
---

# Pointwise-in-time density bound (BMM `lem:Ptwise`) — the assembly

## Main definitions

- `K4Pt` — BMM's `K4 ~ 1 + K3 + K2 K3 + K3 K1`, with this repository's fifth
  (regularization-defect) slot and the explicit `5` of the five-term Cauchy-Schwarz.

## Main theorems

- `ptwise_density_bound` — Checkpoint A: `norm(A rho-hat(t))^2 <= K4 * <t> * eps0^2`.

## The three layers

This page covers the **assembly only**. The three seams of the argument were split out at R11,
when the module reached 836 lines and crossed this repository's 800-line hard cap; they are
re-exported through this module's imports, so every former importer still sees all of them:

| layer | module | page |
| --- | --- | --- |
| item 1 — the quantity and the five-term split | `Limit/GlobalData/PtwiseSplit.lean` | `landaudamping_limit_globaldata_ptwisesplit.md` |
| item 2 — the initial-data term | `Limit/GlobalData/PtwiseInitial.lean` | `landaudamping_limit_globaldata_ptwiseinitial.md` |
| item 3 — the causal-convolution machinery and the linear/background term | `Limit/GlobalData/PtwiseBackground.lean` | `landaudamping_limit_globaldata_ptwisebackground.md` |

No declaration was renamed and no statement changed in the split; it is pure relocation.

## Mathematical role

This is the replacement input for R6 (scattering) and R7 (field estimate). The landed route
through `Limit.damping_modewise` reaches a pointwise-in-time bound from an `L^2`-in-time one via
`FunctionSpaces.lipschitz_tail_decay_weighted`, a generic Lipschitz-plus-weighted-`L^2` fact whose
cube-root exponent is sharp for that hypothesis pair (twice confirmed,
`_formalization/r7_scoping.md`); the cost is a rate of `(2/3)lam_inf` and hence a
`lam1 > (3/2) lam2` constraint on the public theorem's parameters. BMM never pays that: their
`lem:Ptwise` substitutes the density's own Duhamel decomposition and estimates the five terms at
each fixed time, consuming the `L^2`-in-time bound only through Cauchy-Schwarz in `tau`. The
polynomial loss is then linear in `t`, and no relation between `lam1` and `lam2` appears anywhere.

This module ports that argument. The decomposition it uses is this repository's own:
`Limit.hvolt_of_solution` (`eq:P11-D-exact-flat`) gives
`rho-hat = H^in + T_HL + T_nl + H^def + Kern * rho-hat`, and
`Volterra.Resolvent.volterra_solve` (`prop:P10-volterra`) converts the Volterra form into the
resolvent form `rho-hat = H + R*H`. Two of the five terms are proved here:

* the initial-data term, by `Density.jbr_rpow_mul_streamSymbolA_le_sharp_time` (the "lambda(t) is
  decreasing" step) and `Density.sup_conv_le_of_symbol_le` plus
  `FieldTrace.tsum_fiber_sup_le` (the `H^{d/2+}` embedding into `C^0`, summed over modes) — the
  same two steps `Density.Nb_Hin_le` runs, stopping before the time integral;
* the linear/background term, by `Volterra.Resolvent.wAbsTrunc_resConv_le`
  (`lem:P10-kernel-major`, which turns the weighted resolvent operator into a causal convolution
  against a kernel of `t - tau` alone) followed by Cauchy-Schwarz in `tau` against `N_b[H]`. The
  kernel's `L^2(0,infinity)` mass is `4C0^2/(gamma |k|^3)`, computed in closed form here; the
  landed `Volterra.Resolvent.Cres = 8C0/gamma` is the same kernel's `L^1` mass.

## Source correspondence (prose, not an `alignment:` block — see below)

BMM, *Landau damping: paraproducts and Gevrey regularity*, arXiv:1311.2870, `lem:Ptwise`
(`:1802-1807`) and its proof (`:1808-1912`), every label below resolved against the arXiv source
with `mcp__arxiv-tex__get_environment_by_label`, not read from a secondary account.

| BMM label | line | Lean declaration | how the Lean statement differs |
| --- | --- | --- | --- |
| `lem:Ptwise` / `ctrl:MidPt` | 1802, 1805 | `ptwise_density_bound` | three of the five terms enter as explicit hypotheses (`hreac`, `htr`, `hdef`) in exactly the source's own `<= K*<t>*eps^2` shape; the source's `ctrl:Mid` input enters as `hNbH`; the conclusion is measured at this repository's heavier `<t>^{2b}`-weighted symbol |
| `ineq:RhoPtwiseBd` | 1813 | `rhoPtSq_le_five` | the decomposition is a hypothesis `hsplit`, not a derived paraproduct identity, and its five terms are `H^in`, `T_HL`, `T_nl`, `H^def`, `R*H`; the source's `<~` is pinned to the Cauchy-Schwarz constant `5` |
| `ineq:rhoPtID` | 1817 | `rhoPtSq_Hin_le` | stated at the REGULARIZED source term `H^in_eps` (a `Theta_eps` heat average against a bounded symbol) and the `<t>^b`-weighted streaming symbol, with the explicit constant `CinPt` |
| `ineq:rhoPtBackground` | 1830 | `rhoPtSq_resConv_le` | stated for the RESOLVENT convolution `R*H` — the solved form of the source's homogeneous-background Duhamel term — and bounded by `N_b[H]`, not `N_b[rho]`; constant `4C0^2/gamma` rather than `K_3` |
| `ineq:rhoPtReac` | 1853 | `Limit.rhoPtSq_THL_le` (`Limit/GlobalData/PtwiseReaction.lean`) | proved, at this repository's reaction term `Density.THL` and squared; `Limit.hreac_of_bounds` puts it in this module's `hreac` shape from the two bootstrap bounds. Still enters `ptwise_density_bound` as a hypothesis, because discharging it inside would import P12's whole standing bundle into this statement |
| `ineq:rhoPtTrans` | 1879 | `Limit.rhoPtSq_Tnl_le` (`Limit/GlobalData/PtwiseTransport.lean`) | proved, at this repository's `T_nl`, which covers the source's transport AND remainder terms together; squared; existential constant. `Limit.htr_of_bounds` puts it in this module's `htr` shape. Still a hypothesis here, for the same reason |
| `ineq:rhoPtRemainder` | 1908 | `Limit.rhoPtSq_Tnl_le` | same declaration, same divergences |

**Why this is prose and not an `alignment:` block.** `scripts/check_labels.py` resolves a row's
label against a vendored snapshot keyed by the `.tex` filename in the source's `sources.txt`
title, and BMM is an arXiv paper with no tex in this repository or in `TestProject`; registering
`bmm-paraproducts` as a source therefore fails the label gate with *"not in the snapshot"* on
every row, and the two ways to fix it — vendoring a third party's arXiv source into `IntakeTex/`,
or teaching `check_labels.py` to carry a hand-asserted label set for a non-tex source — are both
gate-policy decisions rather than a formalizer's. Recorded as
`_formalization/deferrals.yaml#DEC-R6R7-bmm-source-registration`. BMM is in any case a *method*
source: this repository's fidelity claim for the public theorem is against `cleanLD.tex`, and
`lem:Ptwise` is a technique imported from the literature, not a statement `cleanLD` asserts.

## Downstream users

`Limit.exists_ptwise_density_bound_of_globalData` (`Limit/GlobalData/PtwiseInstance.lean`)
instantiates `ptwise_density_bound` at the constructed `GlobalData` bundle, and
`Limit.ptwise_density_and_field_bound_of_classes` (`Limit/GlobalData/PtwiseHeadline.lean`) removes
the bundle hypothesis. R6/R7 Stage B: the field estimate (`Limit.fieldPtSq_le`) sums this bound
against `|W-hat(k)| <= C_W |k|^{-2}`; the scattering upgrade would use it as the stronger-radius
uniform bound `_formalization/r6_scoping.md` identified as its missing ingredient, and is not
started.

## Compatibility notes

`Limit.damping_modewise` and `Limit.damping_modewise_uniform_le` are untouched and remain true;
they are simply no longer the route R6/R7 build on.

The pointwise quantity is `LandauDamping.rhoIntegrand` — `Rho_eps`'s own integrand — so the
conclusion is literally a bound on the time slice of the landed `L^2`-in-time density functional,
including its `<t>^{2b}` weight. On that axis the statement is STRONGER than the source's
`ctrl:MidPt`, whose `A` carries no time weight; the divergences from the source are the three
hypothesis-carried terms, not the weight.

`Nb_sq_eq_tsum` is a companion of `Volterra.Resolvent.Nb` and would sit as naturally in
`Volterra/Resolvent/Functional.lean`; it is kept in this cluster (since R11, on
`Limit/GlobalData/PtwiseBackground.lean`) so that the packet touches no landed file.

## Deferred tasks

The reaction, transport/remainder and defect terms are hypotheses of `ptwise_density_bound`
itself. The blocking estimate they shared — recorded as
`_formalization/deferrals.yaml#MATH-R6R7-ptwise-column` — was a POINTWISE-IN-TIME column mass for
the reaction kernel `Echo.SchC` and the remainder kernel `Density.RemK`,

    sup_{0 <= tau <= t} sup_{l /= 0} sum_{k /= 0} Kbar(t, tau, k, l) <= C <t> ,

which is BMM's `lem:ptwiseTimeResponse` and the source of the `<t>` in `K4 <t> eps^2`. The row
half was already landed and is exactly the one the argument's first factor needs
(`Echo.nonres_row_bound`, `Echo.echo_row_bound`); the landed column bounds
(`Echo.res_col_bound`, `Echo.echo_col_bound`) are the `t`-integrated mass
`sum_k int_{[0,infinity)} Kbar(t,tau,k,l) dt`, which is what `SchurTest.ColBound` means and what
the `L^2`-in-time Schur test `SchurTest.lintegral_TKbarE_sq_le` consumes. Neither supremum implies
the other.

**That estimate is now landed, and so are all three terms it was blocking.** The chain is:

* `SchurTest.colSumPt` / `SchurTest.ColBoundPt` / `SchurTest.tsum_TKbarE_sq_le`, and the
  `k`-diagonal specialization `SchurTest.tsum_diagKernel_sq_le` (`Base/SchurTestPtwise.lean`) —
  the fixed-time Schur test, row mass against pointwise-in-time column mass;
* `Echo.exists_colBoundPt_SchC` (`Echo/ColumnPointwise.lean`) and
  `Density.exists_colBoundPt_RemK` (`Reaction/Remainder/ColPtwise.lean`) — the two pointwise
  column masses `lem:ptwiseTimeResponse` asks for;
* `Limit.rhoPtSq_THL_le` (`PtwiseReaction.lean`), `Limit.rhoPtSq_Tnl_le` (`PtwiseTransport.lean`)
  and `Limit.rhoPtSq_Hdef_le` (`PtwiseDefect.lean`) — `thm:P12-main`, `thm:P11-easy` and
  `thm:P11-defect-repaired`, each at a fixed time;
* `Limit.hreac_of_bounds`, `Limit.htr_of_bounds`, `Limit.hdef_of_bounds` — each putting its
  conclusion in exactly the hypothesis shape this module's `ptwise_density_bound` asks for, given
  the two bootstrap inputs `N_b[rho](T) <= B eps0` and `Ener_eps(T) <= E`.

Only the reaction term pays a `<t>`, and it pays exactly one — the source's own linear-in-`t`
loss, and the kernel's own `t - tau` factor. The transport term's two Schur kernels are
`k`-diagonal with a bounded sup, and the defect kernel is a genuine causal convolution; neither
loses anything in `t`.

`hreac`, `htr` and `hdef` therefore stay hypotheses of `ptwise_density_bound` **by design, not by
obstruction**: discharging them inside this statement would import P11's and P12's entire standing
hypothesis bundles into a statement whose whole point is to be applied at the constructed
solution, where those are already in hand.

**The wiring is now landed too.** `Limit.exists_ptwise_density_bound_of_globalData`
(`Limit/GlobalData/PtwiseInstance.lean`) instantiates `ptwise_density_bound` at
`LandauDamping.GlobalData` — the bundle `LandauDamping.global_bound` consumes and
`Limit.exists_globalData_of_classes` constructs — with `hreac`, `htr` and `hdef` all actually
supplied from the three landed estimates, and
`Limit.ptwise_density_and_field_bound_of_classes` (`PtwiseHeadline.lean`) removes the `GlobalData`
hypothesis by composing with item J3. The assembled bound is therefore exercised, not only stated.
One divergence appears in the wiring and nowhere else: the instantiated conclusion holds for a.e.
`t` in `(0,T]` rather than every `t`, because `GlobalData13.hvolt` states the density's Duhamel
identity only `forall^ae t` and hence `Volterra.Resolvent.volterra_solve` gives the resolvent form
only `forall^ae t`. Every one of the five terms is bounded at every `t`; the null set is in the
equation, not in the estimate.

The defect term `H^def` is a THIRD instance of the causal-convolution pattern this module already
proves generically: `Density.weighted_kernel_le` majorizes its transported kernel by
`Density.defKernelMaj P C_W' G0 eps k (t - tau)`, a function of the time separation alone, in
exactly the shape `ofReal_wAbs_sq_le_of_causal_major` consumes; its `L^2` mass is the elementary
integral `Limit.rhoPtSq_Hdef_le` now runs.

**Landed-statement edit at the wiring.** `rhoPtSq_resConv_le`'s and `ptwise_density_bound`'s
`hHfin` binder was `forall k, NbSqMode P T H k /= top`, at every mode; it is now
`forall k, k /= 0 -> ...`. Both proofs use it only at nonzero modes (`rhoPtSq` and
`Volterra.Resolvent.Nb` are punctured-lattice quantities), and nothing at the constructed solution
constrains `H(t,0)`. The edit strictly weakens the hypothesis; no conclusion and no proof step
changed.

**The split is done (R11 hygiene, 2026-09-11).** The module had grown to 836 lines in the R11
packet, past this repository's 800-line hard cap, and was cut at exactly the three seams named
here — the quantity and its five-term split (`PtwiseSplit.lean`, 162 lines), the initial-data term
(`PtwiseInitial.lean`, 285 lines), the causal-convolution machinery and the resolvent term
(`PtwiseBackground.lean`, 306 lines) — leaving `ptwise_density_bound` and `K4Pt` in a 264-line
shell. Pure relocation: no declaration renamed, no statement changed, no proof step altered.
`LandauDamping/All.lean` lists the three new modules explicitly, and each carries its own module
page.

## R11 Part A -- the pointwise initial term at a parameter datum radius (2026-09-11)

`rhoPtSq_Hin_le` and `ptwise_density_bound` gained
`{lam' : R} (hlamlo : lam P 0 <= lam') (hlamhi : lam' <= P.lam1)` and read their datum hypotheses
at `lam'`. Exactly as in `Density.Nb_Hin_le`, **the conclusions are unchanged**: `CinPt d q P` is
now the abbreviation `CinPtAt d q P P.lam1`, and `CinPtAt_le_CinPt` returns the reduced-radius
estimate to it by monotonicity of `GammaStar` and `Csup` in the Gevrey radius. The one real edit
is the `hbudget` bridge from the `lambda_1`-typed `SmallData` budget. `CinPtAt`, `CinPtAt_pos` and
`CinPtAt_le_CinPt` are documented on `landaudamping_limit_globaldata_ptwiseinitial.md` since the
split.

## R12 Packet B radius migration (2026-09-13)

The pointwise assembly carries lam P 0 <= lam' <= mu <= P.lam1 and reads SmallDataAt P mu, preserving the existing estimate.
