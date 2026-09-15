import LandauDamping.Echo
import LandauDamping.Volterra.Uniqueness
import LandauDamping.Base.FieldTrace
import LandauDamping.RegularizedVP
import LandauDamping.Gevrey.GlobalClosure.Main
import LandauDamping.Limit.Domination
import LandauDamping.Limit.FieldUniform
import LandauDamping.Limit.FieldApplications
import LandauDamping.Limit.Damping
import LandauDamping.Limit.GlobalData.Headline

/-!
# Main results — the public surface, and what it does *not* contain

The results this project has committed to, in one place, each with its
**conditionality stated in its own docstring** — thirty-seven `alias` lines as of the P23
landing, grown from the twenty-five of the Stage-8 close (the paragraphs below that still say
"twenty-five" are describing that close and are left at its count deliberately). Every name below
is an `alias`: the
statement and its proof live where the mathematics is, and nothing here is re-proved.
This module exists because the fidelity record was excellent per-row and absent in
summary — 1145 `alignment:` rows across 840 module pages recorded every divergence
faithfully, and no reader was ever going to assemble them.

## Read this before reading the theorem list

**Current endpoint (R12 E/F, 2026-09-14):**
`Limit.thm_MV_public_implies_independent`, in `Book/PublicAssembly/IndependentTheorem.lean`,
proves the full `IndepMV.MVStatement`: one physical solution with class membership, uniqueness,
field damping and scattering, including exact zero source size. Its approved restrictions are
the open Gevrey range, real Schwartz equilibrium, Hermitian potential, class orders
`K ≥ 5d+6`, `L ≥ 2d+4`, and `L+floor(d/2)+2 ≤ m ≤ M0` in addition to the completion floor.
No internal construction or residual hypothesis is passed to the theorem's user.

The following layer-by-layer account is historical (P23 and earlier), including its statements
about then-missing downstream consumers. It describes the older aliases below, rather than
limiting the R12 endpoint. The registered correspondence rows remain the scope authority.

* **`P09`–`P14` are formalized as real proofs, and `P15` in part.** As of the P15
  landing, `thm:P14-main` (the global bootstrap closure) is `LandauDamping.global_bound`
  and its ε-uniform form `global_bound_uniform`/`global_bound_family` — the latter is
  `eq:P15-uniform`, the first statement in this project quantified over the
  regularization parameter. **As of the P23 landing that closure's `GlobalData` hypothesis
  is discharged**: `main_global_bound_of_classes` states the same three bounds at a solution of
  the regularized profile equation that this project *constructs* from the admissible classes,
  with no bundle anywhere in the statement. It is **not** unconditional — it carries three of the
  four analytic licences of `DEC-P23-headline-licences` as explicit hypotheses (the fourth, the
  order-`0` reflection symmetry, is proved at the constructed solution since 2026-09-05) — and it
  is still a statement about the *regularized* equation. `P15`'s Layers A/B/C/F/G (the classes
  `X_low`/`X_mid`/`X_scat`,
  the ε-uniform field bound `lem:P15-field`, the regularizer estimates, scattering and
  damping) are landed; **`P15`'s Layer D/E is not.** `prop:P15-cauchy` and `thm:P15-limit`
  — the Cauchy-stability estimate and the construction of the `ε → 0` limit itself — are
  **unformalized**, and deliberately so: register entry `MATH-P15-cauchy-derivloss`
  records a genuine derivative-loss gap in the source's own proof of the linear part — independent
  and sufficient on its own to block both. (`MATH-P10-regprofile`'s coefficient-carrier realization
  of the profile equation has since landed, so it no longer names a missing equation, only an
  unthreaded subtraction.) Everything downstream of `thm:P15-limit` is
  therefore stated against a hypothesis bundle (`Limit.ScatteringData`) rather than against
  a constructed limit — strictly more general than the source, and composable with Layer
  D/E for free once it lands. Register entry `DEC-9` tracks the packet ladder.
* **`P08`'s headline is stated and proved, its hypothesis bundle is inhabited by an
  exhibited nondegenerate datum, and it is still not a theorem about `f_ε(t)`. All three
  clauses are load-bearing and none may be quoted alone.**
  As of 2026-08-08, `Nonlinear.nonlinear_commutator_estimate` is `thm:P08-main`
  (`eq:P08-main`) and `Nonlinear.nonlinear_commutator_estimate_absorbed` is
  `cor:P08-verbatim`, both in `LandauDamping/Gevrey/Nonlinear/Main.lean`. Every constant is
  `eq:P08-Csharp`'s character for character, the parameters are free reals, and there is no
  `LDParameters` anywhere on the path — so `m > d/2`, `s > 1/3`, the Penrose condition and
  every smallness hypothesis are absent, which is `rem:P08-unused` at type level. **But the
  estimate is proved for any datum satisfying `Nonlinear.MainData`**, the reified bundle of
  `ass:P08-S`, `ass:P08-R`, the `S_ε`/`∂^β_ησ_ε` coefficient relations, `lem:P08-drift`'s
  four gates, realness of the lift, and a descent map — a bundle that, **as of 2026-08-09, is
  inhabited by an exhibited datum**. `Nonlinear.Witness.witnessMainData`
  (`LandauDamping/Gevrey/Nonlinear/Witness.lean`) is a term of `Nonlinear.MainData` on
  `0 < d`, `0 ≤ s < 2`, `0 < τ`, with the Gevrey radius `lam`, the Sobolev exponent `σ`, the
  regularization `ε`, the order `m`, the time `t` and the field mode `ℓ₀` **all free**;
  `Nonlinear.Witness.witness_nondegenerate` proves eleven nondegeneracy conjuncts about its
  named objects at every multi-index — including `D.BLw α ≠ D.LBW α`, i.e. the commutator
  `[B, L] w_α` of `eq:P08-decomp` is not structurally forced to zero — and
  `Nonlinear.Witness.witness_main_estimate` is `thm:P08-main` read at that datum, on
  `0 < s < 1`, which sits strictly inside the witness's own range. So
  `MATH-P08-decomp-nonvacuity` and `MATH-P08-witness-Sin-nondegenerate` are **closed**.
  **What that does not buy, and the caveat that survives it.** The datum is a finite-mode
  Gaussian packet, not a solution of the regularized Vlasov–Poisson system, so a citation
  must still carry the bundle with it (`MATH-P08-main-conditional`) and "P08's headline is
  proved **for `f_ε(t)`**" is not a sentence this project will stand behind; and the *pairing*
  `𝒞 = ⟪B w_α, [B,L] w_α⟫` is proved nonzero nowhere — only the commutator inside it is
  (`MATH-P08-witness-calC-nonzero`, refused and filed). There is deliberately **no `main_…`
  alias below**, on P07's precedent: the public surface is for results a consumer could cite.
  `Meta/AxiomsAudit.lean` carries both `#print axioms` lines regardless, so the audit does not
  shrink while the alias waits.
  *(Correction, 2026-08-09, and it is not a deletion. Until the witness landed this bullet
  said in the present tense that the headline "is conditional on a bundle nothing satisfies",
  and that "nothing in either repository exhibits that bundle at one profile, while the
  all-zero datum satisfies it". Both sentences were true when written and both are now false:
  `witnessMainData` exhibits the bundle, and `witness_nondegenerate` rules the all-zero datum
  out at the same time. The conditionality did not disappear; it moved, from "no datum meets
  the bundle" to "a datum meets it, and that datum is not `f_ε(t)`" — which is why the bullet
  is longer rather than shorter. Five commits edited this file while building the witness and
  updated only its gate-checked counters; that is the miss this correction records.)*
  *(What this replaced, and why the replacement is not a deletion: this bullet said for eleven
  slices that "**no declaration sums them over `{|α| ≤ m}`** — `sum_abs_T_le_of_perAlpha`
  performs that summation but takes the per-`α` bound as a hypothesis, so it asserts nothing
  about `𝒯_α`." That was exactly right until item 74, which **is** the declaration that
  discharges the per-`α` hypothesis and asserts the sum about `𝒯_α`. The conditionality moved
  from "no such declaration" to "such a declaration, over a bundle nothing meets"; it did not
  go away.)*
* **`P08`'s route there, and the conditionality each step carries.** `DEC-9` released it (its
  pedantic revision exists and its statements moved), and `LandauDamping/Gevrey/Nonlinear/`
  now carries: the frequency-region geometry; the bare-parameter commutator core; every
  constant of `eq:P08-Csharp` and `eq:P08-M` as an explicit definition; the Hermite layer
  and the uniform-in-`ε` symbol-derivative bound `lem:P08-sigma-deriv`; the `ℝ≥0∞`
  trilinear layer; and **all four trilinear estimates `lem:P08-T0`, `-T2`, `-T3`, `-T4`**.
  What is **not** there: `thm:P08-main` itself and `prop:P08-decomp`. Landed since this
  paragraph was written, each with the conditionality its module page states: the exact
  cancellation `lem:P08-drift` (four gate hypotheses carried, and realness of the argument
  assumed rather than derived — `MATH-P08-conjsym-open`), the P02 Packet C coefficient
  identities (gate G2-B discharged, with `packetCFourier_of_shear` a term of the interface),
  and both halves of `cor:P08-maincomm` (`eq:P08-commfourier` and `eq:P08-maincomm`, the
  operator actions carried as coefficient identities — those declarations have not been
  re-pointed at `Nonlinear.isDtCoeff_of_shiftedVelocityDeriv`, the 2026-08-07 bridge that
  closed `MATH-P08-Dt-carrier-seam`, and that bridge takes its `L²` classes from the
  caller); `prop:P08-decomp` itself (`Nonlinear.decomposition` and
  `Nonlinear.decomposition_composed`, the exact four-term identity, conditional on a datum
  bundle **since exhibited** — `MATH-P08-decomp-nonvacuity`, closed 2026-08-09, with
  `Nonlinear.Witness.witness_decomposition` the identity read at the witness; the bullet said
  "a datum bundle nothing exhibits" until then); and, 2026-08-08,
  **`lem:P08-V` (`eq:P08-V`) as `Nonlinear.abs_V_le`**, the first of the three error terms,
  with the functionals `𝖤(t)`, `𝖣₁(t)`, `𝖣(t)` and `∑_{|β|≤m}‖F_β‖²` defined at the
  source's own families; **`lem:P08-S` (`eq:P08-Sout`, `eq:P08-Sin`) as
  `Nonlinear.abs_Sout_le` and `Nonlinear.abs_Sin_le`**, the other two error terms, built on
  its four cores (the two displayed pairing bounds per half, with the slot-one/slot-two
  split as four separate theorems so a wrong slot cannot survive on agreeing moduli);
  Steps 2–5 of `thm:P08-main`'s proof as pure real arithmetic; and finally items 74 and 75
  themselves, over the datum bundle `Nonlinear.MainData` of
  `Gevrey/Nonlinear/Main/Data.lean` — which discharges two of `prop:P08-decomp`'s ten
  hypothesis classes (the `𝒟ₜ` bundle, through `isDtCoeff_of_shiftedVelocityDeriv`, and
  `hdivfree`, through `lem:P08-annih`) and carries the other eight, and which is where the
  drift field and the coefficient field are finally identified so that `𝒞_α` is the paper's
  commutator. `MATH-P08-slices4to11` is **closed**: every item 1–75 of the approved blueprint
  is in the tree. Slice 4 is complete — `eq:P08-vSeps` at a general multi-index and its three
  consumers landed, so `MATH-P08-vSeps-multiindex` is discharged — and the remaining smaller
  gap with its own id is `MATH-P08-fieldC1-open`, which item 74 narrows to componentwise
  differentiability of the field.
  `C_♯`/`C_♭` are `partial` on one item only, `N_m`'s closed form (`MATH-P08-Nmchoose`), and
  all four `lem:P08-T*` rows are themselves `partial` — on the `ℓ²_k` index-set convention
  (`LBL-P07-F4`), in the safe direction, which is a P01 decision rather than a defect here.
* **`P07` is the exception, and it is deliberately not in the list below.** Its
  pedantic tex revision was formalized in full (`LandauDamping/Gevrey/Background/`,
  the background forcing estimate `prop:P07-bg-quantified` with the explicit constant
  `C_⋆`). It is absent here for a stated reason rather than an oversight: nothing
  consumes it, because `P09` does not exist, and `lem:P07-identity`'s rows are still
  `partial`. The `hLeibniz` seam that first made them partial **is** now bridged
  (`Background.leibniz_srcFourier`; the sup-norm/`ℓ²` change of norm is a continuous
  linear equivalence, and the word-versus-multi-index half is Clairaut), so `Φ_α` is
  certified to be `∂^α_ξ(iξ\widehat{f^0})` and not merely a formula of that shape. What
  keeps those rows `partial` is now a *different* and smaller thing: the discharge runs at
  `ContDiff ℝ ∞` where `ass:P07-f0`(F0a) supplies `C^m`, because Mathlib has permutation
  symmetry of `iteratedFDeriv` only for analytic functions (`MATH-P07-normseam`, restated).
  Advertising a headline on that footing would still misstate what is proved. Its axiom
  lines *are* in `Meta/AxiomsAudit.lean`, so the audit does not shrink while the alias
  waits. **This bullet is what changes when it is added.**
* **Every Stage-7 (regularized Vlasov–Poisson) result below is conditional on a
  hypothesis bundle that this project never instantiates.** `ImportedRegularizedEstimates`
  packages the estimates A1–A4/B1–B4 as *assumptions*. So those twelve theorems certify
  a **derivation** — "given the imported estimates, the global well-posedness follows" —
  and not a theorem about the Vlasov–Poisson equation. The two carrier identities are the
  exception and are marked as such.
* **705 of 1145 `alignment:` rows are `partial` and 19 are `not-formalized`**, and 208 of
  840 module pages are `partial`. Those rows are the authority on fidelity; this
  docstring is a summary of them and cannot be more precise than they are.

What *is* here, unconditionally: the resonant echo Schur bounds, the Volterra
density-decay transfer including uniqueness, and the P00A field-trace layer. Those
are real theorems with no undischarged hypotheses, and they are the project's actual
deliverable to date.

## The `main_` prefix

Every alias here is prefixed `main_`, so the public surface is greppable in one command
and — the reason it is not merely cosmetic — **no name collides with the declaration it
aliases**. `formalization_index.py` enforces that a declaration name identifies one
module, and its duplicate allowlist is keyed by *name alone*: allowlisting twenty-five
would have made a future accidental duplicate of any of those twenty-five permanently
invisible. Renaming costs nothing and leaves that check with zero exceptions, which is a
better state than the repo would have been in with twenty-five.

## What the aliases are for

A reader or a downstream consumer should not have to know which of 840 module pages a
headline lives in, and — more to the point — should not be able to cite one without
meeting its conditionality. Grouping them here puts the caveat in the same place as
the name.

**No `alignment:` rows are attached to this module.** Provenance stays where the proof
is; a second row for the same source label against an alias would double-count in
`generated/CORRESPONDENCE.md` and inflate the very record this module exists to make
trustworthy.

## Keeping this true

`Meta/AxiomsAudit.lean` runs `#print axioms` on all twenty-five, and
`scripts/check_axioms.py` fails the build on anything outside
`[propext, Classical.choice, Quot.sound]` — including a `sorryAx` reached through a
dependency, which an ordinary green build would not catch. `scripts/check_labels.py`
and `scripts/check_page_status.py` gate the fidelity record itself. The register
(`_formalization/deferrals.yaml`, 360 entries) carries what is postponed, with a
machine-checkable trigger on sixty-six of them.

✅ **Those last two numerals are now gated**, by `check_deferrals.py`'s
`check_mainresults_counts` — added 2026-08-07, at the item-69 landing, when they went
stale for the **third** time (33/eleven until 2026-08-05, 58/thirteen until 2026-08-07,
then 70/fourteen against an actual 75). The two earlier corrections were done by hand and
this paragraph had already named the reason that would not hold: they sat *beside* five
counts that `formalization_index.py` does check, and an unchecked numeral in a row of
checked ones is read as checked. The asymmetry was the defect, not the arithmetic — so the
third correction extended the gate instead of repeating the fix. It counts `grep` triggers
from the same population `check_header_counts` uses, so the register's header and this
docstring cannot drift apart and disagree about what "machine-checkable" means.
The reason a hand fix was the wrong instinct here: on 2026-08-07 the register's own
`grep`-trigger count was "corrected" from fourteen to sixteen on the strength of an audit
finding plus a confirming `grep -c`, and `check_header_counts` rejected it — both counts
were hand-rolled and shared the same bug. **Ask the parser, not a grep.**
-/

namespace LandauDamping.Book

/-! ## Phase 4 Stage 2 — the resonant echo Schur bounds (P06)

Unconditional. Both are `∃ C`-statements with the constant bound outside every
quantifier, which is this project's constants-uniform-by-type discipline. -/

/-- **The echo Schur bounds.** For Gevrey parameters in the admissible window
(`1/3 < s ≤ 1` and `P.a < (3s−1)/2`), the echo kernel's row sums and column sums are
bounded by a single finite constant, uniformly in time and in the frequency.

Unconditional: no undischarged hypothesis, and the parameter window is the source's own.
This is the input a Schur test needs to turn the echo kernel into a bounded operator on
`L²_t ℓ²_k`. -/
alias main_echo_schur_bounds := _root_.LandauDamping.Echo.echo_schur_bounds

/-- **The echo Schur bounds, resonant column.** As `main_echo_schur_bounds`, with the column
sum taken over the *resonant* window rather than the full one.

Unconditional. Stated separately because the resonant column is where the echo
mechanism actually lives; the two share the row bound. -/
alias main_echo_schur_bounds_resonant := _root_.LandauDamping.Echo.echo_schur_bounds_resonant

/-! ## Phase 4 Stage 3 — Volterra density-decay transfer (Papers A and B)

The one place in the project where an *arbitrary* solution is handled rather than a
constructed one. That is what `volterraSolution_unique` bought, and it closed debt D-1. -/

/-- **Uniqueness for the per-mode Volterra equation.** Inside the smallness window, two
profile-finite solutions of `ρ = H + T_K ρ` agree almost everywhere.

Note the hypotheses `hρ₁`/`hρ₂`: profile-finiteness (`A·‖ρ‖ ∈ L²`) is assumed of *both*
solutions. That is a genuine narrowing of Paper B, which places no such condition — the
author confirmed the finite class was intended throughout, and the row records it. It
also means this theorem **consumes** the profile-finiteness hypothesis rather than
discharging it; the Debt register credited it with the latter for four stages and was
corrected at Stage-8 slice 3.

New content, not a port: no source states it as a lemma, so it carries no `alignment:`
row anywhere — what carries a row is its consequence, `K_VP_arbitrary_Xnorm_bound`. -/
alias main_volterraSolution_unique := _root_.Volterra.volterraSolution_unique

/-- **The `X`-norm transfer for an arbitrary solution, at the Vlasov–Poisson kernel.**
`‖ρ‖_X ≤ 2‖H‖_X` for *any* profile-finite solution of the per-mode Volterra equation
with the model kernel `K_VP`, not merely for the constructed Neumann sum.

This is Paper B's `eq:main-density`, `proved`. Its companion `eq:cor-L1` (the `ℓ²_k`
aggregation of per-mode `L¹_t` norms) is **not** formalized for an arbitrary solution:
the transport needs an `integral_congr_ae` per mode rather than an `eLpNorm_congr_ae`.
Register `MATH-corL1`. -/
alias main_K_VP_arbitrary_Xnorm_bound := _root_.Volterra.K_VP_arbitrary_Xnorm_bound

/-! ## Phase 4 Stage 5 — the P00A field-trace layer

Nine deliverables, in dependency order, all unconditional. This is the layer that makes
the `ε`-regularized density trace an honest pointwise object rather than a distributional
one, and then bounds the field it generates in `W^{N,∞}`.

Every constant here is explicitly **not** uniform in `ε`, exactly as the packet insists. -/

/-- **Mixed Parseval.** The mixed coefficient square of an `L²` cylinder field equals its
squared `enorm`. Unconditional, constant `1` — the base's `weightedFourierSq_one`. -/
alias main_parseval_mixed := _root_.FieldTrace.parseval_mixed

/-- **The Sobolev sup-embedding `W^{q,2} ↪ C⁰_b`,** for `q > d/2`, in pointwise form:
`‖g η‖ ≤ C_q · ‖g‖_{W^{q,2}}` at *every* point `η`, not merely essentially.

Pointwise rather than `L^∞` is what lets the density trace be evaluated at `η = kt`
below at no extra cost. Unconditional; `d < 2q` is the source's own side condition. -/
alias main_sobolev_sup_embedding := _root_.FieldTrace.sobolev_sup_embedding

/-- **The regularized fibre is continuous** (`lem:P00A-continuous-fibers`, first clause).
This is what makes `densityTrace ε a t k = Ĵ_ε h_k(kt)` an honest pointwise value rather
than a distributional trace — before it, that definition had no analytic justification.

Closed debt D-2. The packet's second clause (the `ε → 0` convergence of the fibres) is
not formalized; nothing in the development consumes it. -/
alias main_densityTrace_wellDefined := _root_.FieldTrace.densityTrace_wellDefined

/-! **`main_regularized_fiber_Wq2_bound` was withdrawn in P11 slice 3.**  The regularized fibre's
`W^{q,2}` bound was a statement about the *pre-repair* `J_ε = ϑ̂_ε * S_ε`, whose inner factor was
`L¹`.  The repaired `J^♭_ε` convolves the bare `L²` coefficient, and the `η`-Sobolev route to the
density trace is **retired, not repaired** (`FiberSobolev/FiberBounds.lean`): the bound below is
now obtained from `FieldTrace.norm_Jeps_le` by Cauchy-Schwarz, with no `W^{q,2}` aggregate in the
chain.  `main_densityTrace_bound` -- the statement any reader of this file actually consumes --
is unchanged, verbatim. -/

/-- **The density-trace bound,** uniform in `t` on `[0,T]` and summable in `k`.
Unconditional. Obtained from the mode-wise Cauchy-Schwarz bound `norm_Jeps_le` on the support of
the cutoff `Π_ε`, where `|k| ≤ 1/ε` pays for both decorative factors; off that support the trace
vanishes outright. -/
alias main_densityTrace_bound := _root_.FieldTrace.densityTrace_bound

/-- **The physical-space field bound** (`prop:P00A-field-WNinf-x`) — Stage 5's deliverable:
`‖E_ε[h](t)‖_{W^{N,∞}_x} ≤ C‖h‖_{L²}` for every `t ∈ [0,T]` and every `N`.

Unconditional given the kernel-decay assumption `hW`, which the packet states when
introducing `W` and which is therefore transcription rather than a gap. The constant is
bound outside the time quantifier — the constants-uniform-by-type reading — and is not
uniform in `ε`. -/
alias main_field_WNinf_bound := _root_.FieldTrace.field_WNinf_bound

/-- **The phase-space (pullback) field bound.** The same estimate for
`F_ε[h](t,z,v) = E_ε[h](t, z+tv)` in the phase-space norm `W^{N,∞}_{z,v}`.

Free from the physical-space bound, via an exact chain-rule identity with no error term:
`∂_z^α ∂_v^β [Φ(z+tv)] = t^{|β|} (∂_x^{α+β}Φ)(z+tv)`. The sup over unbounded `v` reduces
to a projection out of an `iSup`, not a periodicity argument. -/
alias main_pullbackField_WNinf_bound := _root_.FieldTrace.pullbackField_WNinf_bound

/-- **The pullback field is divergence-free** in the shifted sense: `𝓗_t · 𝓕 = 0`.
Unconditional, and the same exact identity as above with no error term. This is the
structural fact the `L²` skew-cancellation of Stage 7 rests on. -/
alias main_shiftedDiv_pullbackField_eq_zero := _root_.FieldTrace.shiftedDiv_pullbackField_eq_zero

/-- **Lipschitz dependence of the pullback field on the data,** with the *same* constant
as `main_pullbackField_WNinf_bound`. Unconditional.

This is the quantitative half of `eq:P00A-field-difference`, whose linearity half is
`field_sub` on the `FieldBound/Assembly` page — one source label, deliberately split
across two declarations. -/
alias main_pullbackField_lipschitz_diff := _root_.FieldTrace.pullbackField_lipschitz_diff

/-! ## Phase 4 Stage 7 — the regularized-VP continuation layer (P00B / P00)

**Read the conditionality note first.** Ten of the twelve results below take a bundle
`E : ImportedRegularizedEstimates …` as an argument, and **Stage 7 never constructs
one**. That is by design — the bundle is the interface to the estimates the packet chain
supplies, and no bundle field has a witness yet (`P07`–`P14` are now formalized, but on
the *coefficient* carrier, while `ImportedRegularizedEstimates` lives on `Xast d M`;
register entries `MATH-P09-carrier-seam` and `MATH-P10-regprofile` record exactly that
seam, and it is what P15's Layer D/E is blocked on) — but it means these are statements
of the form "given the imported estimates, …". They are not theorems about
Vlasov–Poisson, and a reader who cites them as such would be wrong.

The two carrier identities assume nothing and are marked accordingly. -/

/-- **The carrier's norm splits over the graph operators:**
`‖x‖² = ∑_{α} ‖A_α x‖²` on `X_* = L²(μ_M)`. **Assumes nothing** — no bundle, no estimates.

Together with `main_inner_eq_sum_inner_Aalpha` this is what certifies `X_*` as a realization of
the source's intersection-of-maximal-domains space. Recorded as a *representation*
divergence: the carrier is the weighted-`L²` `g`-parametrization, so the Gevrey multiplier
is absorbed into the coordinates and no Fourier multiplier is built. Building it is
Stage 7.5, register `DEC-7`. -/
alias main_norm_sq_eq_sum_norm_Aalpha_sq := _root_.RegularizedVP.norm_sq_eq_sum_norm_Aalpha_sq

/-- **The carrier's inner product splits over the graph operators.** **Assumes nothing.**
The polarized form of `main_norm_sq_eq_sum_norm_Aalpha_sq`. -/
alias main_inner_eq_sum_inner_Aalpha := _root_.RegularizedVP.inner_eq_sum_inner_Aalpha

/-- **Local Lipschitz continuity of the regularized nonlinearity** (`L5`).
**Conditional on the bundle `E`.** -/
alias main_regularizedNL_locallyLipschitz := _root_.RegularizedVP.regularizedNL_locallyLipschitz

/-- **Local existence and uniqueness for the regularized profile equation** (`L6`).
**Conditional on the bundle `E`.**

A pure re-point onto `AnalysisBase`'s Picard–Lindelöf layer. This is where the carrier's
`CompleteSpace` instance is *used* rather than merely proved, which is the role the
source's Hilbert-space proposition plays in the paper's own argument. -/
alias main_regularizedVP_localSolution := _root_.RegularizedVP.regularizedVP_localSolution

/-- **Uniform local existence:** the existence time depends only on the norm of the datum.
**Conditional on the bundle `E`.** This uniformity is what makes the continuation argument
run. -/
alias main_regularizedVP_uniformLocalExistence :=
  _root_.RegularizedVP.regularizedVP_uniformLocalExistence

/-- **The `L²` skew-cancellation** (`L8`): the quadratic pairing vanishes exactly.

**Not bundle-conditional, but gate-conditional**, which is a different thing and worth
stating plainly. It takes four structural gates — `ShiftedDivIBP`, `VDecayFlux`,
`ZPeriodicLift`, `LiftL2Transport` — as hypotheses rather than obligations, because this
is a packet-grade-D result. Three of its remaining hypotheses are formally unused: the
integration-by-parts gate already assumes their consequence. -/
alias main_l2_skew_cancellation := _root_.RegularizedVP.l2_skew_cancellation

/-- **The `L²` Grönwall estimate along a solution** (`L9`).
**Conditional on the bundle `E`** and on the per-time skew-bridge data. -/
alias main_regularizedVP_L2_gronwall_of_solution :=
  _root_.RegularizedVP.regularizedVP_L2_gronwall_of_solution

/-- **The linear differential inequality for the `X_*` norm** (`L10`).
**Conditional on the bundle `E`** and on the per-time skew-bridge data.

Not present in the migration source. It exists because the paper introduces its linear ODE
by "inserting the finite-interval `L²` bound", so *assuming* that ceiling would have been
weaker than the paper — a fidelity fix, not a convenience. -/
alias main_regularizedVP_Xast_diffineq_linear_of_solution :=
  _root_.RegularizedVP.regularizedVP_Xast_diffineq_linear_of_solution

/-- **The continuation criterion** (`L11`): a solution bounded on `[0, T_max)` extends.
**Conditional on the bundle `E`.** One application of the base's
`banachContinuationOfBounded`. -/
alias main_regularizedVP_continuationCriterion :=
  _root_.RegularizedVP.regularizedVP_continuationCriterion

/-- **Global existence from an a-priori bound** (`L12`), with an explicit exponential
ceiling independent of `T' < T_max`. **Conditional on the bundle `E`** *and* on the
a-priori physical-space bound `hL2ceil`.

`hL2ceil` is **not** discharged here, and the reason was cross-repo: `L10` gives
differentiability only *within* `[0, T_max)`, while the base's `normSq_hasDerivAt` wants a
two-sided `HasDerivAt`. Closing it needed a `normSq_hasDerivWithinAt` in `AnalysisBase`.
Register `DEC-8`.

✅ **`DEC-8` is closed as of `P16b` (2026-08-21), one layer downstream of this alias.**
`AnalysisBase.AbstractODE.normSq_hasDerivWithinAt` is the missing energy identity, and
`RegularizedVP.hL2ceil_of_skewBridge` derives `hL2ceil` from the skew-cancellation bridge for
*any* bundle. This statement still takes `hL2ceil` as a hypothesis, deliberately — it is the
faithful transcription of the source's conditional `L12` — but it is no longer an undischarged
hypothesis of the development. -/
alias main_regularizedVP_globalOfAprioriBound :=
  _root_.RegularizedVP.regularizedVP_globalOfAprioriBound

/-- **The maximal solution** (`MR2`). **Conditional on the bundle `E`.** -/
alias main_mr2_maximalSolution := _root_.RegularizedVP.mr2_maximalSolution

/-- **The Stage-7 capstone: global well-posedness for the regularized profile equation.**

**Conditional on two things, and neither is discharged anywhere in this project:** the
bundle `E : ImportedRegularizedEstimates` (never instantiated — the estimates it packages
are the packet chain's, which is now formalized through `P14`, but on the coefficient
carrier rather than on `Xast d M`, so no field A1–A4 has a witness here;
`MATH-P09-carrier-seam`, `MATH-P10-regprofile`) and the a-priori ceiling `hL2ceil`
(`DEC-8`).

✅ **Both of those sentences were true when written and both are now false. This alias stays
an implication, but the antecedent is inhabited.**

* **`P16a` (2026-08-21) instantiated the bundle.** `RegularizedVP.linearizedBundle` is a term of
  `ass:P00B-imported-estimates`, and `RegularizedVP.regularizedVP_linearized_gwp` is this
  headline read at it with **no bundle hypothesis and no `hL2ceil` hypothesis** — for the
  *linearized* equation, `S_ε = 0`, i.e. the first term of `eq:reg-profile`. It is not vacuous:
  `linearizedBundle_nondegenerate` exhibits a datum at which both the field and the vector field
  are nonzero (`MATH-P16-nondegeneracy`, closed).
* **`P16b` (2026-08-21) instantiated it again with the transport term real.**
  `RegularizedVP.quadraticBundle` has an **injective** `S_ε`, so its `NL_ε` is the full
  `eq:reg-profile` right-hand side, and `RegularizedVP.regularizedVP_quadratic_gwp` is this
  headline read at it. `DEC-8` is closed, so the only remaining hypothesis there is the
  skew-cancellation bridge datum (`MATH-P16-seps-smooth-lift`).
* **What the two instantiations do not buy.** Both sit at budget `M = 0`, where the carrier's
  polynomial velocity weight is trivial and `def:P00-Xast`'s `M ≫ d` is not instantiated
  (`MATH-P16-smoothing-xast`); the quadratic one additionally takes an isometric `physRep` rather
  than the inverse Gevrey multiplier, which is forced rather than chosen. And the bundles' A1–A4
  are *proved from this repository's own field-trace layer*, not imported from the `P09`–`P14`
  chain — so `MATH-P09-carrier-seam` and `MATH-P10-regprofile`, which are about connecting the two
  carriers, are untouched by either.

So this alias certifies the *architecture* of the global well-posedness argument — that the
imported estimates plus the continuation machinery do close — and **not** a global
well-posedness theorem for Vlasov–Poisson. What has changed since it was written is that the
architecture is now known to be instantiable, twice, rather than only coherent. It remains an
implication, and there is deliberately **no `main_` alias for either concrete headline**, on the
`P08` precedent recorded at the top of this file: the public surface is for results a consumer
could cite, and "at `M = 0`, with an isometric recovery, conditional on a lift" is not one. -/
alias main_regularizedVP_gwp_headline := _root_.RegularizedVP.regularizedVP_gwp_headline

/-! ## Phase 4 Stage 9 — `thm:P14-main`, and P15's ε-uniform reading of it

**The bundle is now inhabited, and the P23 landing repaired what this paragraph used to say.**
Until 2026-08-30 it read *"unconditional on any bundle nobody inhabits"* — `global_bound`'s
inputs were `GlobalData`'s standing regularity and P13's six parameter conditions, with both
improvement steps (`cor:P09-improve`, `thm:P13-main`) *proved* rather than assumed, but nothing
exhibited a `GlobalData`. P23 Layer J exhibits one: `Limit.exists_globalData_of_classes` builds
all seventy-four fields from an equilibrium class, an initial class and the two data bundles, and
`main_global_bound_of_classes` below is `thm:P14-main` at it, with **no `GlobalData` hypothesis
in the statement**.

**What is still not true is that `thm:P14-main` is unconditional.** Two things remain, and
neither is small:

1. **Three analytic licences travel on `main_global_bound_of_classes` as explicit hypotheses**
   (`DEC-P23-headline-licences`, GATE P23-B branch (B-i)) — the equilibrium's fibrewise moment
   measurability (`MATH-P22-equilibrium-fibre-measurability`), the forcing's time-measurability
   (`DEC-P22-forcingG-time-measurability`) and the forcing pairing's window integrability
   (`DEC-P22-energy-pairing-integrability`). No declaration in either repository discharges any of
   them. A fourth, the reflection symmetry of the solution's order-`0` moment, was carried until
   2026-09-05 and is now **proved** at the constructed solution — clause 12 of
   `Limit.exists_regProfileSolution_globalData13_unconditional`, propagated from the datum by ODE
   uniqueness. Its earlier attribution to `MATH-P08-conjsym-open` was too pessimistic: that entry
   is the *equivalence* "real a.e. ⟺ conjugate-symmetric transform" and its missing Mathlib
   conjugation law, whereas this licence asked only for bare conjugate symmetry of one constructed
   object. `MATH-P08-conjsym-open` itself is untouched.
2. **It is a theorem about the *regularized* profile equation**, at a fixed `ε > 0`, and the
   `ε → 0` limit that would remove the regularization is `thm:P15-limit`, which this project does
   not prove (see the header note).

So the honest sentence is: *`global_bound`'s `GlobalData` hypothesis is discharged; three analytic
licences and the regularized-construction departures remain.* -/

/-- **`thm:P14-main` — the global bootstrap closure, per horizon.**

`ρ_ε(T) ≤ 2K_ρε₀`, `Ener_ε(T) ≤ 2K_Eε₀`, `Diss_ε(T) ≤ C_diss·ε₀` for every `T ≥ 0` and every
`ε₀ ≤ ε_*`, with `C_HL` produced before `ε₀` (`rem:P14-quantifiers`' dependency ledger, in the
type). -/
alias main_global_bound := _root_.LandauDamping.global_bound

/-- **`thm:P14-main` with the reaction constant hoisted outside the bundle** (P15 gate G-1,
branch (a)): one `C_HL`, hence one `ε_*` and one triple of headline constants, for **every**
`GlobalData` over the same `(P, C_R, γ_W, C_W, C_W')`. Same proof term as
`main_global_bound`; only the binder order differs. -/
alias main_global_bound_uniform := _root_.LandauDamping.global_bound_uniform

/-- **`eq:P15-uniform`** — the P14 closure along a family of regularization parameters, with
constants independent of `ε ∈ (0, ε₁]`. This is the single fact P15 takes from P14, and the
first statement in the project quantified over `ε`. -/
alias main_global_bound_family := _root_.LandauDamping.global_bound_family

/-- **`thm:P14-main`, `∞`-horizon form.** -/
alias main_global_bound_horizonSup := _root_.LandauDamping.global_bound_horizonSup

/-- **`cor:P14-verbatim`** — the single-constant form `ρ_ε(∞)+Ener_ε(∞)+Diss_ε(∞) ≤ 5Kε₀`. -/
alias main_global_bound_verbatim := _root_.LandauDamping.global_bound_verbatim

/-- **`thm:P14-main` with the `GlobalData` hypothesis discharged (P23 Layer J).**

`ρ_ε(T) ≤ 2K_ρε₀`, `Ener_ε(T) ≤ 2K_Eε₀`, `Diss_ε(T) ≤ C_diss·ε₀` for every `T ≥ 0` and every
`ε₀ ≤ ε_*`, at a velocity-moment family `A` and a density `ρ` the theorem **exhibits** and pins:
`A 0 = f^in` at every order, `A` solves `eq:reg-profile` on the forward half-line, and `ρ` is
`A`'s own regularized density trace. `LandauDamping.GlobalData` does not occur in the statement.

**Exactly what it is conditional on.** The inputs are: P13's parameter conditions
(`d < 2⌊m⌋`, `P.a < P.s`, `P.a < (3P.s−1)/2`), the regularization regime `0 < ε ≤ 1` and
`eq:P13-eps0`'s `ε ≤ ε₁`, `ass:P00-potential` at `0 < C_W`, `γ_W ≥ 1` with the potential
reflection-symmetric, an admissible equilibrium (`Limit.EquilibriumClass`, which carries
`eq:P10a-star`'s weak-coupling threshold, `MATH-P10a-penrose-general`) and datum
(`Limit.InitialClass`), the two data bundles `Limit.MomentData` and `Limit.GevData`, the datum's
`L²` size and the two conjugate symmetries of `MATH-P08-Wreal` — **and three analytic licences
carried as an explicit hypothesis**: `hf0meas`
(`DEC-P23-headline-licences`); the fourth, `hcconj`, is now proved rather than assumed. It inherits
`Limit.barrier_regProfileHi`'s five disclosed departures through the construction, and it says
nothing about the unregularized equation.

⚠ **This is not "`thm:P14-main` is unconditional".** It is "`thm:P14-main` is unconditional **on
the bundle**". See the section note above. -/
alias main_global_bound_of_classes := _root_.LandauDamping.Limit.global_bound_of_classes

/-- **`rem:P15-Xlow-domination`, `eq:P15-Xlow-dom`** — `‖h(t)‖_{X_low} ≤ 𝓔_t(h)`. -/
alias main_xlowNorm_le_enerFun := _root_.LandauDamping.Limit.xlowNorm_le_enerFun

/-- **`lem:P15-interp-lowhigh`, `eq:P15-interp-lowhigh`** — the low/high interpolation, with the
source's constant `1` (finding M5: Hölder is applied on the index set exactly once). -/
alias main_xmidNorm_interp := _root_.LandauDamping.Limit.xmidNorm_interp

/-- **`lem:P15-field` Step 4, `eq:P15-field-concl`** — from a mode-sum bound to
`W^{N,∞}_{z,v}`, with a constant carrying **no** `ε` and **no** horizon `T`. This is what
`lem:P00-field-bound`'s `C_{ε,N,T}` fails to give and the reason `lem:P15-field` exists. -/
alias main_phaseSupSobolevNorm_barePullbackField_le :=
  _root_.LandauDamping.Limit.phaseSupSobolevNorm_barePullbackField_le

/-- **`lem:P15-field` Steps 1-3** — the ε-uniform mode sum. Its Step 2 is the source's, *repaired*:
the source bounds a supremum by a weighted `L²` norm, which is false, and the Sobolev embedding
needs the fibre's velocity moments instead (register entry `MATH-P15-field-moment-reading`). -/
alias main_bareFieldCoeff_mode_sum_le := _root_.LandauDamping.Limit.bareFieldCoeff_mode_sum_le

/-- **`eq:P15-field-concl`** — `lem:P15-field` assembled. The constant mentions **no** `ε` and
**no** horizon `T`, which is the entire point of the lemma. -/
alias main_barePullbackField_WNinf_le := _root_.LandauDamping.Limit.barePullbackField_WNinf_le

/-- **`prop:P15-scattering`, `eq:P15-scattering-concl`.** **Conditional on the
`Limit.ScatteringData` bundle**, which carries the inherited P14 bounds, the standing regularity,
and — as an explicit field, not a theorem — the flag-F5 Duhamel identity in time
(`MATH-P15-duhamel-F5`). The bundle is inhabited only by `Limit.scatteringData_zero`, the all-zero
family, so this is not yet a statement about a nonzero solution. The constant is existentially
bound (finding M4: the source's display carries a factor its own proof does not produce). -/
alias main_scattering := _root_.LandauDamping.Limit.scattering

/-- **`thm:P15-damping`, `eq:P15-damping-concl`** — Landau damping of the physical density and
field, at the rate `⟨t⟩^{-2b/3}`. **Conditional on the same bundle**, and on the Lipschitz
hypothesis `hlip`, which is `lem:P15-current-bound` integrated in time — a fundamental theorem of
calculus *in `H^q_x`* that this repository cannot state at the coefficient carrier
(`MATH-P10-regprofile`). The rate is not sharp (`MATH-P15-rate-sharp`); since `b > 6` it is still
more than four powers of polynomial decay. -/
alias main_damping := _root_.LandauDamping.Limit.damping

end LandauDamping.Book
