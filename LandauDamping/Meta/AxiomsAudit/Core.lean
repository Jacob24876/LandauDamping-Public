import LandauDamping.Echo
import LandauDamping.Volterra.Uniqueness
import LandauDamping.Base.FieldTrace
import LandauDamping.RegularizedVP
import LandauDamping.Gevrey.Background
import LandauDamping.Gevrey.Nonlinear
import LandauDamping.Gevrey.EnergyBootstrap.Instantiation
import LandauDamping.Gevrey.EnergyBootstrap.Absorption
import LandauDamping.Gevrey.EnergyBootstrap.Multiplier
-- P10: `Witness` transitively imports the whole `Volterra/Resolvent/` subtree.
import LandauDamping.Volterra.Resolvent.Witness
-- P10a: the perturbative resolvent. `Uniqueness` and `Witness` each transitively import
-- `Perturbative.Kernel`, which imports `Perturbative.Neumann`.
import LandauDamping.Volterra.Resolvent.Perturbative.Uniqueness
import LandauDamping.Volterra.Resolvent.Perturbative.Witness
import LandauDamping.Gevrey.Density.Initial
import LandauDamping.Gevrey.Density.Splitting
import LandauDamping.Gevrey.Density.EasyBound
-- P11 slice 3 (Layer F): `Assembly` transitively imports `Repair`, `RepairKernel`, `RepairDefect`.
import LandauDamping.Gevrey.Density.Assembly
-- P12 slice 2 (Layer C, pointwise): the reaction packet's transfer/prefactor/profile estimates.
import LandauDamping.Gevrey.Density.Reaction.Transfer
-- P12 item 20: `Reaction.Majorant` transitively imports `MajorantSteps` and `MajorantSummand`.
import LandauDamping.Gevrey.Density.Reaction.Majorant
-- P12 slice 3: `Reaction.Remainder` transitively imports `Remainder/Split`, `Row` and `Col`.
import LandauDamping.Gevrey.Density.Reaction.Remainder
-- P12 Layer E: the packet's two deliverables.
import LandauDamping.Gevrey.Density.Reaction.Main
import LandauDamping.Gevrey.Density.BootstrapImprovement
import LandauDamping.Base.GevreySymbol.Deriv
import LandauDamping.Base.GevreySymbol.WeightDeriv
import LandauDamping.Base.CoordSobolev.LeibnizProduct
-- P14: `GlobalClosure.Main` transitively imports `Data`, `Derived`, `Improvement`,
-- `Gevrey/Dissipation`, the `X_*` bridge and the bootstrap-continuity layer.
import LandauDamping.Gevrey.GlobalClosure.Main
import LandauDamping.Book.MainResults

/-!
# Axiom audit, part 1 of 3 — the Gevrey/Volterra core (Phase 4 through P14)

One `#print axioms` line per headline result of the ambient layers: the Phase-4 echo, Volterra
and field-trace stages, the regularized-VP continuation layer, P07, P08 (with its Stage-C packet),
P09, P10, P10a, P11, the multi-index Leibniz rule, and P13/P14's density and global-closure
headlines, together with their `LandauDamping.Book.main_…` aliases.

**The gate is `python scripts/check_axioms.py`, not a build of this file** — see the shell
`LandauDamping/Meta/AxiomsAudit.lean` for why, and for the rules on adding a line. The split into
three parts is `DEC-P23-audit-file-split`, GATE P23-D branch (D-i): the single file had reached
2 281 lines against `check_file_sizes.py`'s 1 500-line hard cap
(`HYG-axioms-audit-hard-cap`).
-/

/-! ## Phase 4 Stage 2 — the resonant echo Schur bounds (P06pre_b) -/

#print axioms LandauDamping.Echo.echo_schur_bounds
#print axioms LandauDamping.Echo.echo_schur_bounds_resonant

/-! ## Phase 4 Stage 3 — Volterra uniqueness, which closed debt D-1 -/

#print axioms Volterra.volterraSolution_unique
#print axioms Volterra.K_VP_arbitrary_Xnorm_bound

/-! ## Phase 4 Stage 5 — the P00A field-trace layer

The nine external deliverables, in dependency order. Resolving them through
`LandauDamping.Base.FieldTrace` rather than through their own modules also checks that the
re-export shell really does re-export them. -/

#print axioms FieldTrace.parseval_mixed
#print axioms FieldTrace.sobolev_sup_embedding
#print axioms FieldTrace.densityTrace_wellDefined
#print axioms FieldTrace.densityTrace_bound
-- P11 slice 3 (the `Jeps` repair): the cutoff, and the Cauchy-Schwarz fibre bound that replaced
-- the retired `S3Reg`-and-Sobolev route. `regularized_fiber_Wq2_bound` was retired with it.
#print axioms FieldTrace.finite_support_Pieps
#print axioms FieldTrace.norm_Jeps_le
#print axioms FieldTrace.continuous_convHeat
#print axioms FieldTrace.field_WNinf_bound
#print axioms FieldTrace.pullbackField_WNinf_bound
#print axioms FieldTrace.shiftedDiv_pullbackField_eq_zero
#print axioms FieldTrace.pullbackField_lipschitz_diff

/-! ## Phase 4 Stage 7 — the regularized-VP continuation layer (P00B / P00)

The stage capstone plus the two carrier results that assume nothing. `regularizedVP_gwp_headline`
is bundle-conditional (its `E : ImportedRegularizedEstimates` is a hypothesis, not an instance), so
the audit here certifies the *derivation*, not an unconditional theorem — which is exactly the
claim the module pages make. Resolving them through `LandauDamping.RegularizedVP` also checks that
the re-export shell really does re-export them. -/

#print axioms RegularizedVP.norm_sq_eq_sum_norm_Aalpha_sq
#print axioms RegularizedVP.inner_eq_sum_inner_Aalpha
#print axioms RegularizedVP.regularizedNL_locallyLipschitz
#print axioms RegularizedVP.regularizedVP_localSolution
#print axioms RegularizedVP.regularizedVP_uniformLocalExistence
#print axioms RegularizedVP.l2_skew_cancellation
#print axioms RegularizedVP.regularizedVP_L2_gronwall_of_solution
#print axioms RegularizedVP.regularizedVP_Xast_diffineq_linear_of_solution
#print axioms RegularizedVP.regularizedVP_continuationCriterion
#print axioms RegularizedVP.regularizedVP_globalOfAprioriBound
#print axioms RegularizedVP.mr2_maximalSolution
#print axioms RegularizedVP.regularizedVP_gwp_headline

/-! ## P07 — the background forcing estimate (`prop:P07-bg-quantified`)

Both forms of the headline. `abs_inner_background_le_gevreyNormB` is the coefficient-side
statement against `Ener_ε`'s summand; `abs_inner_background_le_physical` is the same estimate
in the physical mixed space, under the source's own normalization. They are audited here but
not aliased in `Book/MainResults.lean` — see the note above. -/

#print axioms LandauDamping.Background.abs_inner_background_le_gevreyNormB
#print axioms LandauDamping.Background.abs_inner_background_le_physical

/-! ## P08 — the commutator core, at the packet's own parameters

**Added at the P08 audit, which found this file silent about the packet.** `check_axioms.py` was
green across the P08 slice-1/2/3a landing while auditing 52 headlines, *none* of them in
`Gevrey/Nonlinear/` — so the green gate certified nothing about that commit, and the auditor had to
re-derive the axioms by hand to say anything. A gate that passes vacuously on new work is the
failure mode this file exists to prevent, so the coverage is extended here rather than left to the
next reader's diligence.

`thm:P08-main` is **not stated** (`MATH-P08-slices4to11`), so P08 has no headline yet.
`abs_sobolevGevreyWeight_sub_commutator_le` is the substantive proved estimate of the landing: it is
`eq:P08-core` over free `(σ s lam : ℝ)`, and it is the declaration gate G1-A exists for — the whole
point being that it depends on no `m`, hence not on `m > d/2`, which the source forbids importing.
`abs_symbolB_sub_commutator_le'` is its `LDParameters` corollary and is audited alongside
because the two are statement-identical and must not drift apart. -/

#print axioms LandauDamping.Nonlinear.abs_sobolevGevreyWeight_sub_commutator_le
#print axioms LandauDamping.abs_symbolB_sub_commutator_le'

/-! ### P08 slices 3b, 4, 5, 8 — added as they landed, 2026-08-05

`thm:P08-main` is still not stated, so none of these is a headline. They are probed because
the four trilinear estimates are the deepest *proved* results of the packet and the symbol
bound is what makes them uniform in `ε` — and because a `#print axioms` list that stops at
the last headline is exactly how this file was silent about the whole first P08 landing.

**Corrected at the R1/R2 audit, twice over.** The first version of this paragraph cited
`lem:P08-sigma-deriv` under the name `abs_iteratedDeriv_sepsSymbol_le`, **which exists
nowhere** — the declaration is `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le` — and it
was not probed at all. It also claimed the four `trilinear_T*` "between them consume every
proved P08 surface", and that claim is **false for a reason this project had already
measured**: runs R1 and R2 are *independent*, which is exactly why nothing R2 proved can
reach R1's regularizer and velocity-weight modules. The independence that made the two runs
parallelizable is the same fact that makes one run's probes no evidence about the other's.

So the probe set below covers both halves. `lem:P08-sigma-deriv`
(`abs_euclidCoordDerivFamily_sepsSymbol_le`) is the uniform-in-`ε` symbol bound the packet
needed and P04 does not supply; `euclidCoordDerivFamily_gaussian` is the Hermite
identification that closed `MATH-P08-sigmaderiv-open`; `velocityMul_sepsSymbol_single` is
slice 4's `|γ| = 1` case, which the general-multi-index expansion of
`Nonlinear/VelocityExpansion.lean` now inducts from; and the four `trilinear_T*` are
`lem:P08-T0`/`-T2`/`-T3`/
`-T4`, which between them consume the region geometry, the commutator core, both `ℝ≥0∞`
trilinear variants and the field conversion.

**Third correction, 2026-08-05.** The audit's B2 named *two* declarations to add and only one
of them landed here: `abs_euclidCoordDerivFamily_sepsSymbol_le` above, and
`summable_and_mixedL2_weightMul_le`, which was replaced by `velocityMul_sepsSymbol_single` on
the reasoning that one probe per module suffices. It does not. `#print axioms` reports the
transitive dependencies of the *named* declaration only, and
`velocityMul_sepsSymbol_single` is `VelocityWeight.lean:163` while
`summable_and_mixedL2_weightMul_le` is `VelocityWeight.lean:244` — a later declaration in the
same file cannot be a dependency of an earlier one, so probing the first says nothing whatever
about the second. It is item 36, `def:P08-mult`'s operator-norm clause, and it is the
declaration that repairs the `tsum`-of-a-non-summable-family-is-`0` trap by putting
`Summable` in conclusion position; a silent-zero repair going unaudited is the least
acceptable omission available. The general rule the two misses share: **the unit of this audit
is the declaration, never the file and never the run.** -/

#print axioms Hermite.euclidCoordDerivFamily_gaussian
#print axioms GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le
#print axioms LandauDamping.Nonlinear.velocityMul_sepsSymbol_single
#print axioms LandauDamping.Nonlinear.summable_and_mixedL2_weightMul_le
#print axioms LandauDamping.Nonlinear.trilinear_T0
#print axioms LandauDamping.Nonlinear.trilinear_T2
#print axioms LandauDamping.Nonlinear.trilinear_T3
#print axioms LandauDamping.Nonlinear.trilinear_T4

/-! ### P08 slice 6 — the exact cancellation, added by run R3a, 2026-08-05

Still no headline: `thm:P08-main` is not stated. These are probed because slice 6 is the one
place in the packet where a term is made to **vanish exactly** rather than be estimated, so an
unnoticed axiom here would not degrade a constant, it would fabricate a cancellation.

The six names below are chosen by the rule the third correction above states — **the unit of this
audit is the declaration** — so no probe is justified by the file or the run it sits in, and none
of the six is a transitive dependency of another:

* `shiftedDivergence_pullbackField_eq_zero'` is `lem:P08-annih` at the packet's own field;
* `shiftedDivergence_realTransport_eq_zero` is `eq:P08-divfree` in the real-coefficient shape the
  skew-cancellation layer consumes, and it is a *sibling* of the previous line, not a dependency
  of it — the two specialize the same base lemma at different fields;
* `drift_pairing_eq_zero_of_real` is `eq:P08-drift`, and it does subsume
  `drift_pairing_purely_imaginary` and the three realness lemmas, which is why they are not
  listed separately;
* `fieldCoeff_conjSymmetric` is `lem:P08-real`(ii) and subsumes (i) and the regularizer half of
  (iii);
* `conjSymmetric_sobolevGevreyWeight_smul` is the Gevrey-multiplier half of `lem:P08-real`(iii),
  which nothing above reaches — the field coefficient never touches the Sobolev-Gevrey weight;
* `realValued_velocityMul` is the velocity-weight clause of `lem:P08-real`(iii), stated in
  physical space, and is likewise reached by nothing else. -/

#print axioms LandauDamping.Nonlinear.shiftedDivergence_pullbackField_eq_zero'
#print axioms LandauDamping.Nonlinear.shiftedDivergence_realTransport_eq_zero
#print axioms LandauDamping.Nonlinear.drift_pairing_eq_zero_of_real
#print axioms LandauDamping.Nonlinear.fieldCoeff_conjSymmetric
#print axioms LandauDamping.Nonlinear.conjSymmetric_sobolevGevreyWeight_smul
#print axioms LandauDamping.Nonlinear.realValued_velocityMul

/-! ### P08 slice 7 — the Packet C interface and its half-discharge, run R3b, 2026-08-06

Still no headline. Three probes, chosen by the same declaration-not-file rule:

* `packetCFourier_of_shear` is gate **G2-B** in full: it is the term of `PacketCFourier d`, so it
  subsumes all three discharged fields (`prod_plain_of_shear`, `prod_deriv_of_shear`,
  `summable_of_shear`) and, transitively, the whole of `Interface/Convolution.lean` — the torus
  modulation and convolution laws, their finite-sum forms, and the velocity-phase fold. This is the
  probe that matters most in the packet so far: it is the only landed declaration that asserts what
  the object `thm:P08-main` estimates actually *is*, rather than how big it is, and it is the one
  that makes every statement written against the interface non-vacuous.
* `prod_deriv_of_shear` is probed separately even though the witness subsumes it, because it is the
  field `eq:P08-prodfourier` — the display that *defines* the estimated object — and a rename or a
  regression there should break this file directly rather than only through the witness.
* `dtSymbol_shift` is the cancellation `eq:P08-prodfourier`'s proof records. It is now reached from
  above, through `prod_deriv_of_shear`, and is kept as its own line for the same reason.
* `NLeps_coeff` is `eq:P08-NLfourier`, and it does subsume `multiplier_tsum_comm`.

`PacketCFourier` itself is not probed: it is a structure of carried hypotheses, so its axiom set says
nothing about what has been proved. What *is* now probed is a term of it, which is the only thing an
axiom audit can offer against the vacuous-pass failure the P08 section above was added to prevent —
and even that is indirect: this file can certify that the witness is axiom-clean, never that the
structure is the right one. -/

#print axioms LandauDamping.Nonlinear.prod_plain_of_shear
#print axioms LandauDamping.Nonlinear.prod_deriv_of_shear
#print axioms LandauDamping.Nonlinear.packetCFourier_of_shear
#print axioms LandauDamping.Nonlinear.dtSymbol_shift
#print axioms LandauDamping.Nonlinear.NLeps_coeff

/-! ### P08 slice 9 item 65 — the commutator identity, 2026-08-06

`commutator_coeff` is `eq:P08-commfourier`, and it subsumes `summable_transport_weighted`. Probed
for the declaration-not-file reason again: it lives in a module of its own, so no probe above
reaches it.

**What this probe does NOT certify, and the distinction is the point of the whole file.**
`commutator_coeff` takes a `PacketCFourier d` argument. An axiom audit sees the proof term, not
whether the hypotheses can be met, so this line stays green whether or not a witness exists — if a
carried field were false, the theorem would be vacuous with every gate, including this one,
reporting clean. That exposure was filed as `MATH-P08-PacketC-nonvacuity` and is now closed by
evidence rather than by argument: slice 7's `packetCFourier_of_shear`, probed above, is a term of the
structure, so the hypothesis is satisfiable. The general lesson stands unchanged and is why the
paragraph is kept — an axiom audit structurally cannot see this failure mode, so the fix had to be a
witness, not a cleaner probe. -/

#print axioms LandauDamping.Nonlinear.commutator_coeff

/-! ### P08 slice 4 completed — `eq:P08-vSeps` at a general multi-index, run R4a, 2026-08-06

Still no headline. Three probes, chosen by the same declaration-not-file rule, and the two modules
they cover (`Nonlinear/VelocityExpansion.lean`, `Nonlinear/VelocityNorm.lean`) are reached by no
probe above — `velocityMul_sepsSymbol_single` is the `|γ| = 1` *base case* in a third module, and is
a dependency of the first line below rather than a substitute for it.

* `srcFourierVelocityMul_sepsSymbol_expand` is `eq:P08-vSeps` at a general multi-index. It subsumes
  `sepsSymbol_mul_srcFourierVelocityMul` (`eq:P08-vSeps-comm`, which is this identity rearranged)
  and, transitively, the new base-layer support: `MultiIndex.prod_choose_add_single` /
  `sum_Iic_add_single` and `CoordSobolev.euclidCoordDerivFamily_add_single` /
  `euclidCoordDerivX_ofReal`. It is the one declaration in the packet that asserts what the velocity
  mismatch *is* rather than how big it is, so an axiom here would fabricate an identity rather than
  degrade a constant — the same reason slice 6 is probed.
* `memLp_summable_and_mixedL2_velocityField_sepsSymbol_le` is `lem:P08-vSeps-norm`, and it
  subsumes the shared estimate `memLp_summable_and_mixedL2_velocityField_mul_le` and hence
  `Base/MixedL2Sum.lean`'s countable-Minkowski layer.
* `exists_memLp_summable_and_mixedL2_bracket_velocityField_le` is `lem:P08-H1`. It is
  a *sibling* of the previous line, not a dependency of it — the two instantiate the shared estimate
  at different multiplier bounds (`Σ^{(|β|)}`, resp. the bracket-weighted Gaussian form) — so
  neither probe reaches the other, and the second additionally reaches
  `abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian` and `pow_mul_gaussian_le_muConst`, which the
  first does not.

**Both estimate lines conclude a `MemLp`/`Summable`/bound triple**, which is why they are worth
probing rather than being written off as inequalities: the finiteness clauses are what make the
statements say the field is in the space, and a silent-zero repair going unaudited is exactly the
omission the third correction above was written about.

⚠️ **A probe must fit on one physical line, and that constrains how long a declaration name may
be.** `check_axioms.py`'s `PRINT_RE` is anchored `^#print\s+axioms\s+(\S+)\s*$`, so a name wrapped
onto a continuation line still *elaborates and reports* but is **not** in the listed set — the probe
would look present and gate nothing, which is this file's own failure mode. With `#print axioms `
and the `LandauDamping.Nonlinear.` prefix that leaves 62 characters for the declaration name if the
line is also to stay inside the 100-column style limit. The three names above were shortened to fit;
if a future name cannot, shorten the name rather than wrapping the probe. -/

#print axioms LandauDamping.Nonlinear.srcFourierVelocityMul_sepsSymbol_expand
#print axioms LandauDamping.Nonlinear.memLp_summable_and_mixedL2_velocityField_sepsSymbol_le
#print axioms LandauDamping.Nonlinear.exists_memLp_summable_and_mixedL2_bracket_velocityField_le

/-! ### P08 slice 9 item 66 — the commutator estimate, 2026-08-06

`abs_inner_commutator_le` is `eq:P08-maincomm`, the estimate half of `cor:P08-maincomm`, and it is
the packet's **single** `ℝ≥0∞ → ℝ` conversion point (gate G6). One probe, chosen for two independent
reasons.

* It **subsumes the estimate chain**: item 65 (`commutator_coeff`, probed above), the three
  trilinear estimates it consumes (`trilinear_T2`/`_T3`/`_T4`, probed above), the field-conversion
  layer, the region geometry, and the two modules this item added — `Commutator/Pairing.lean` and
  `Commutator/RegionSplit.lean`, including `plancherel_inner_sourceNormalized`, the
  source-normalized pairing identity that pins the `(2π)^d`. Nothing in that last group is reached
  by any probe above. *(Location note, 2026-08-10: `plancherel_inner_sourceNormalized` is now
  `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Pairing.lean` rather than
  `Commutator/Pairing.lean` — register `PROM-P08-srcplancherel`, delivered. It is still on this
  probe's proof term, unchanged, so the probe certifies exactly what this bullet says it does; and
  `AnalysisBase/Meta/AxiomsAudit.lean` now probes it directly as well.)*
* Its conclusion is a **conjunction of three `≠ ⊤` clauses and one real inequality**, so a `sorryAx`
  here would fabricate a *finiteness*, not merely degrade a constant — the same reason the two
  slice-4 estimate lines above are probed rather than written off as inequalities.

**What this probe does not certify**, unchanged from item 65: `abs_inner_commutator_le` takes a
`PacketCFourier d` (satisfiable, by `packetCFourier_of_shear`) *and* `IsDtCoeff`/`IsWeightCoeff`
hypotheses that are exhibited nowhere. **Updated 2026-08-07:** the reason recorded here used to be
that `MATH-P08-Dt-carrier-seam` blocks producing an `IsDtCoeff` at nonzero data. That seam is now
bridged (`isDtCoeff_of_shiftedVelocityDeriv`, probed below), so the obstruction is narrower: the
bridge takes its two `L²` classes from the caller and nothing proves the corresponding `MemLp`, so
an `IsDtCoeff` at nonzero data is still exhibited nowhere. An axiom audit sees the proof term, not
whether the hypotheses can be met.

**Updated again 2026-08-07:** the `MemLp` is now proved and an `IsDtCoeff` *is* exhibited
(`memLp_dtField`, `exists_isDtCoeff_of_mFourier_mul_schwartz`, probed below), and so is
`ProfileSliceRegular`. The obstruction for *this* declaration is narrower again and is now exactly
two things: `IsWeightCoeff` is exhibited nowhere, and nothing exhibits `IsDtCoeff` and
`IsWeightCoeff` **jointly at one datum**, which is what `abs_inner_commutator_le` consumes. So this
probe still does not certify that its hypotheses are meetable. -/

#print axioms LandauDamping.Nonlinear.abs_inner_commutator_le

/-! ## Phase 4 Stage 8 — the same twenty-five, at the public surface

`Book/MainResults.lean` re-exports each headline as `main_…`, with its conditionality in
its own docstring. Auditing the **alias names** as well as their targets is not redundant:
`check_axioms.py` fails when a name listed here goes unreported, so this half of the audit
is what notices if a public alias is ever repointed at a different theorem — which is the
one way the public surface could come to say something the internals do not. Each line is
cheap; the imports are already elaborated above. -/

#print axioms LandauDamping.Book.main_echo_schur_bounds
#print axioms LandauDamping.Book.main_echo_schur_bounds_resonant
#print axioms LandauDamping.Book.main_volterraSolution_unique
#print axioms LandauDamping.Book.main_K_VP_arbitrary_Xnorm_bound
#print axioms LandauDamping.Book.main_parseval_mixed
#print axioms LandauDamping.Book.main_sobolev_sup_embedding
#print axioms LandauDamping.Book.main_densityTrace_wellDefined
#print axioms LandauDamping.Book.main_densityTrace_bound
#print axioms LandauDamping.Book.main_field_WNinf_bound
#print axioms LandauDamping.Book.main_pullbackField_WNinf_bound
#print axioms LandauDamping.Book.main_shiftedDiv_pullbackField_eq_zero
#print axioms LandauDamping.Book.main_pullbackField_lipschitz_diff
#print axioms LandauDamping.Book.main_norm_sq_eq_sum_norm_Aalpha_sq
#print axioms LandauDamping.Book.main_inner_eq_sum_inner_Aalpha
#print axioms LandauDamping.Book.main_regularizedNL_locallyLipschitz
#print axioms LandauDamping.Book.main_regularizedVP_localSolution
#print axioms LandauDamping.Book.main_regularizedVP_uniformLocalExistence
#print axioms LandauDamping.Book.main_l2_skew_cancellation
#print axioms LandauDamping.Book.main_regularizedVP_L2_gronwall_of_solution
#print axioms LandauDamping.Book.main_regularizedVP_Xast_diffineq_linear_of_solution
#print axioms LandauDamping.Book.main_regularizedVP_continuationCriterion
#print axioms LandauDamping.Book.main_regularizedVP_globalOfAprioriBound
#print axioms LandauDamping.Book.main_mr2_maximalSolution
#print axioms LandauDamping.Book.main_regularizedVP_gwp_headline

/-! ### `MATH-P08-Dt-carrier-seam` and `MATH-P08-Seps-witness` — the two bridges, 2026-08-07

Two probes, one per bridge, chosen by the same declaration-not-file rule: both live in modules
reached by no probe above.

`isDtCoeff_of_shiftedVelocityDeriv` is `def:P08-field`'s `𝒟ₜ := ∇_v − t∇_z` clause — the mixed
coefficients of the transport derivative are those of the profile times `i(η − tk)`.
`srcFourier_fiberCoeff_of_srcRealizes` is slice 4's `hSeps` hypothesis discharged from an `L²`
realization of `S_ε`.

**What these probes do NOT certify.** Both theorems take carried hypotheses — `DtBridgeRegular`
for the first, `Integrable (fiberCoeff Ψ k)` for the second — and an axiom audit sees the proof
term, not whether those hypotheses can be met. For the first, satisfiability is exhibited by
`dtBridgeRegular_of_mFourier_mul_schwartz` (probed below), for exactly the reason
`MATH-P08-PacketC-nonvacuity` was closed by a witness rather than by a cleaner probe. For the
second there is no witness in the tree, which is why the residual is on the register rather than
here.

**Why five lines and not two.** `srcFourier_fiberCoeff_of_srcRealizes` takes its realization as a
hypothesis, so it does **not** depend on the half of `SepsWitness.lean` that *builds* `Ψ` —
`exists_unique_srcRealizes_seps`, `norm_le_of_srcRealizes_seps` and the symbol's bound and
measurability were outside every probe. `exists_seps_fibre_pair` covers all of them transitively.
`isDtCoeff_of_schwartzPositionCoeff` is here for the same reason: it is the only probe that reaches
`fiberCoeff_eq_schwartz`. Both additions close the same defect — a probe that stops short of the
construction it is supposed to certify. -/

#print axioms LandauDamping.Nonlinear.isDtCoeff_of_shiftedVelocityDeriv
#print axioms LandauDamping.Nonlinear.isDtCoeff_of_schwartzPositionCoeff
#print axioms LandauDamping.Nonlinear.dtBridgeRegular_of_mFourier_mul_schwartz
#print axioms LandauDamping.Nonlinear.srcFourier_fiberCoeff_of_srcRealizes
#print axioms LandauDamping.Nonlinear.exists_seps_fibre_pair

/-! ### P08 item 67 — `lem:P08-leibniz`, 2026-08-07

One probe on the only declaration of `Gevrey/Nonlinear/Decomposition.lean` that carries a source
label. `velocityMul_transport_leibniz` is an *identity*, so unlike the two bridges above it takes
no carried structure whose satisfiability an audit cannot see: its hypotheses are `ContDiff ℝ 1` of
the profile and nothing else, and both are met by any Schwartz datum.

It transitively covers the file's helper calculus (`coordDerivX_velocityMonomial`,
`shiftedVelocityDeriv_velocityMonomial_mul`, `velocityMul_transport_leibniz_of_differentiable`), so
the declaration-not-file rule is satisfied with a single line. -/

#print axioms LandauDamping.Nonlinear.velocityMul_transport_leibniz

/-! ### P08 synthesis bridge — items 21, 28, 29, 2026-08-07

Two probes, per the rule that a satisfiability witness is probed alongside the headline result.

`memLp_dtField` is the deliverable: `MemLp (fun p => dtField t G Dz j p.1 p.2) 2
(cylinderMeasure d d)` from an `L¹∩L²` velocity envelope. It transitively covers the whole
`Base/CylinderEnvelope.lean` layer (`lintegral_cylinderMeasure_comp_snd`, `eLpNorm_comp_snd`,
`memLp_two_of_velocity_envelope`).

`exists_isDtCoeff_of_mFourier_mul_schwartz` is the witness, and it is the probe that matters most
here: it is the only one that reaches `dtEnvelope_of_mFourier_mul_schwartz`,
`memLp_two_and_integrable_schwartzEnvelope`, `exists_isDtCoeff_of_dtEnvelope`,
`profileSliceRegular_dtField` and hence `integrable_mFourierCoeff_torusSlice_of_envelope` and the
relocated `CylinderFourier.norm_mFourierCoeff_le`. Without it the probes would stop short of the
construction they certify — the defect the SepsWitness paragraph above records.

`norm_isDtCoeff_witness` needs no probe of its own: it is covered by neither of the two above (it
is not on their proof terms), so it is listed as the third line rather than left implicit. -/

#print axioms LandauDamping.Nonlinear.memLp_dtField
#print axioms LandauDamping.Nonlinear.exists_isDtCoeff_of_mFourier_mul_schwartz
#print axioms LandauDamping.Nonlinear.norm_isDtCoeff_witness

/-! ### P08 item 68 — `lem:P08-L2`, the four `L²` memberships, 2026-08-07

Four probes, one per object of `lem:P08-L2`'s displayed list, plus Step 1. **Every one of these is a
membership statement**, so the probes matter more here than for an inequality: a `sorryAx` hiding
under a `MemLp` conclusion would be invisible to a reader checking only the bound.

`BLw_memL2` and `B_field_mul_memL2` transitively cover the whole Step-3 engine of
`Gevrey/Nonlinear/Decomposition/ShearSum.lean` (`ennTsum_weighted_sq_le`,
`ennMixedL2_enorm_shearConv_le`, `memLp_summable_and_mixedL2_le_of_ennMixedL2_le`,
`memLp_summable_and_mixedL2_le_of_enorm_le_shearConv`) and the two `eq:P08-crude-product` shapes
(`symbolB_crude_product_le`, `symbolB_crude_product_dt_le`).

`B_velocityMul_Lg_memL2` is on no other probe's proof term — it consumes only
`Base/MixedL2Sum.lean`'s triangle inequality — so it is listed rather than left implicit, and so is
`B_velocityMul_Seps_Lg_memL2`, which reaches item 37 instead of the shear engine.

`summable_symbolBOnLine_mul_norm_densityTrace` is the Step-1 probe and the only one that reaches
`FieldTrace.densityTrace_bound` and `summable_gevrey_gaussian_lattice`; without it the audit would
stop short of `eq:P08-Xi`, which is the single place `lem:P08-L2`'s `ε`-dependence is created. -/

#print axioms LandauDamping.Nonlinear.summable_symbolBOnLine_mul_norm_densityTrace
#print axioms LandauDamping.Nonlinear.BLw_memL2
#print axioms LandauDamping.Nonlinear.B_field_mul_memL2
#print axioms LandauDamping.Nonlinear.B_velocityMul_Lg_memL2
#print axioms LandauDamping.Nonlinear.B_velocityMul_Seps_Lg_memL2

/-! ### P08 slice 10, items 69–71 — `prop:P08-decomp` and its five steps, 2026-08-07

Five probes, chosen by the declaration-not-file rule.

`decomposition_composed` is the one to read first: it is `eq:P08-decomp` from primitive data, with
all five steps discharged, so **it is the only probe whose proof term carries all five step
lemmas at once** — `velocityMul_Seps_expand_elt`, `inner_Seps_symm`, `Seps_velocityMul_expand_elt`,
`B_velocityMul_Lg_eq` and `inner_Bw_BLw_eq_commutator`, and through the first two also
`inner_multiplier_real_symm` and `srcCoeffIntegral_velocityMul`.  The four probes below remain
because each still reaches something it does not: they were chosen when the composition existed
only as a prose claim, and the note under `inner_multiplier_real_symm` ("not on the capstone's
proof term") was accurate then and is superseded now.

`decomposition` is the capstone `eq:P08-decomp` and transitively covers all four quantities
(`calT`, `calC`, `calV`, `calSin`, `calSout`), the two multiplier-linearity lemmas
(`IsMultCoeff.finset_sum_smul`, `IsMultCoeff.sub_finset_sum_smul`) and, through them, the whole
coefficient-extensionality layer (`cylinderL2_ext_of_srcCoeff_ae`, `srcCoeff_finset_sum`,
`cylinderL2_ext_of_srcCoeffIntegral`, `isMultCoeff_comm`, `IsMultCoeff.unique`).  *(That layer read
"of `Decomposition/Extensionality.lean`" until 2026-08-10; it is now split across two repositories —
the first two of the five listed are
`AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Extensionality.lean` and the last three are
still here, register `PROM-P08-selfadjoint`.  Every one is still on this probe's proof term,
unchanged, and the first is probed directly in `AnalysisBase/Meta/AxiomsAudit.lean` too.)*

`inner_Bw_BLw_eq_commutator` is `eq:P08-topgone` and is the **only** probe that reaches the
generalized skew-cancellation layer at `H = CylinderL2 d d` — `drift_pairing_eq_zero_of_real`,
`drift_pairing_purely_imaginary`, `RegularizedVP.l2_skew_cancellation` and
`re_inner_skew_reduction` after the carrier generalization.  It is on no other probe's proof term,
since the capstone takes Step 5 as a hypothesis.

`B_velocityMul_Lg_eq` is `eq:P08-vaLg` and the only probe reaching item 67's engine
(`shiftedVelocityDeriv_velocityMonomial_mul`) through `velocityMul_transport_leibniz_elt`, plus
`coeFn_finset_sum_smul`.

`inner_multiplier_real_symm` is Step 2, the first **proof** of `S_ε` self-adjointness in either
repository (`PROM-P08-selfadjoint`).  It reaches `plancherel_inner_sourceNormalized` directly, and
is kept as its own probe so that the general fact is audited independently of the specialization
`inner_Seps_symm` that `decomposition_composed` consumes. -/

#print axioms CylinderFourier.inner_multiplier_real_symm
#print axioms LandauDamping.Nonlinear.B_velocityMul_Lg_eq
#print axioms LandauDamping.Nonlinear.inner_Bw_BLw_eq_commutator
#print axioms LandauDamping.Nonlinear.decomposition
#print axioms LandauDamping.Nonlinear.decomposition_composed

/-! ## P08 slice 11a/11b — `lem:P08-V` and the functionals of `thm:P08-main`

Three probes, one per new load-bearing declaration rather than one per file (Audit 2's B2: the unit
of the audit is the declaration).

`abs_V_le` is `lem:P08-V` (`eq:P08-V`) and reaches the whole of slice 11b — the conversion kernel
`twoPiPow_mul_norm_inner_le_of_pointwise`, `fieldMajorant` with its measurability and summand
bounds, `trilinear_T0`, `twoPiPow_mul_enorm_inner_le_tsum_lintegral`,
`ennMixedL2_ennGevreyMajorant_ne_top_and_eq`, `ennStreamNormA_ne_top_and_eq` — and, through
`memLp_summable_and_mixedL2_weightMul_le_GammaConst_Efun`, item 37 and the carrier bridge
`srcCoeffIntegral_velocityMul`.

`memLp_summable_and_mixedL2_weightMul_le_GammaConst_Dfun1` is the `⟨∇⟩^{s/2}` twin and is on **no**
other probe's proof term (item 72 uses only the `𝖤` half), so without its own probe the
`sobolevGevreyWeight_half_split` route would be unaudited.

`le_OmegaConst` is `eq:P08-Omega` at its defining maximum, the only place `thm:P08-main` will use
the definition of `Ω_m`; it reaches `Finset.le_fold_max` and `mem_multiIndexLeDeg` and nothing of
the analysis, so it is deliberately a separate, cheap probe. -/

#print axioms LandauDamping.Nonlinear.abs_V_le
#print axioms LandauDamping.Nonlinear.le_OmegaConst
#print axioms LandauDamping.Nonlinear.memLp_summable_and_mixedL2_weightMul_le_GammaConst_Dfun1

/-! ## P08 slice 11c/11d — the four cores of `lem:P08-S`, and Steps 2–5 as arithmetic

Six probes. The four cores are the unit of the audit (Audit 2's B2), and they are **not**
interchangeable: each reaches a different one of the two summand shapes and, more to the point,
each fixes a different *slot*, which is the packet-level risk this split exists to make visible.
The two summand lemmas (`symbol_transport_pointwise_le`, `symbol_field_pointwise_le`) and the
conversion kernel `twoPiPow_mul_norm_inner_le_of_pointwise` are on the cores' proof terms, so they
need no probe of their own; `eq:P08-symbol-pays` and `eq:P08-sigma-deriv` are reached through them.

`abs_T_le_of_terms` reaches `le_OmegaConst` and `one_le_jbr` and nothing analytic;
`sum_abs_T_le_of_perAlpha` reaches `Efun_sq_le`, `Dfun1_sq_le` and the `Csharp`/`Cflat`
definitions. Both are cheap, and keeping them separate is what lets the arithmetic layer be
audited without the measure theory. -/

#print axioms LandauDamping.Nonlinear.abs_inner_symbol_transport_slot_two_le
#print axioms LandauDamping.Nonlinear.abs_inner_symbol_transport_slot_one_le
#print axioms LandauDamping.Nonlinear.abs_inner_symbol_field_slot_two_le
#print axioms LandauDamping.Nonlinear.abs_inner_symbol_field_slot_one_le
#print axioms LandauDamping.Nonlinear.abs_T_le_of_terms
#print axioms LandauDamping.Nonlinear.sum_abs_T_le_of_perAlpha

/-! ### P08 slice 11c completed — `lem:P08-S` itself, 2026-08-08

Two probes, one per half, and they are **not** redundant with the four cores above. The cores fix a
slot at a single pairing; these two fix the *sum*, and the two halves carry genuinely different
weights — `(1 + |α−β|)` for `𝒮ᵒᵘᵗ`, `(1 + |α|)` for `𝒮ⁱⁿ`, because `eq:P08-vaLg` is spent at
`γ = α−β` in one and at `γ = α` in the other. A single probe would not distinguish them, and the
moduli agree, so a swapped weight would build clean.

Both reach `Main/Mismatch/Summands.lean` entire (`Tsymbol_velocityMul_Lg_split` and the two summand
bounds), and through it `isMultCoeff_comm`, `IsMultCoeff.sub_finset_sum_smul` and item 71's
conclusion as carried. They are the deepest *proved* statements of slice 11 and the last thing
`thm:P08-main` needs that is not arithmetic. -/

#print axioms LandauDamping.Nonlinear.abs_Sout_le
#print axioms LandauDamping.Nonlinear.abs_Sin_le

/-! ### P08 slice 11e/11f — `thm:P08-main` and `cor:P08-verbatim`, 2026-08-08

Four probes, and the two headlines are the reason the other two are not enough.

`nonlinear_commutator_estimate` is `thm:P08-main` (`eq:P08-main`) and
`nonlinear_commutator_estimate_absorbed` is `cor:P08-verbatim`. They are the first P08 declarations
whose proof terms carry the **whole** packet at once — `decomposition_composed`,
`abs_inner_commutator_le`, `abs_V_le`, `abs_Sout_le`, `abs_Sin_le`, `abs_T_le_of_terms`,
`sum_abs_T_le_of_perAlpha`, and through them every trilinear estimate, the region geometry, the
regularizer layer and item 37 — so a `sorryAx` anywhere in P08 surfaces here. Their conclusions are
four-way conjunctions whose first three clauses are `≠ ⊤` finiteness statements, so an axiom here
would fabricate a finiteness and not merely degrade a constant.

`MainData.isDtCoeff_ww` and `MainData.divfree` are the two hypothesis classes item 74 **discharges**
rather than carries (H6 and H9). They are probed separately because a discharge is where a false
step would be invisible: the headline would still read as a theorem about a bundle, and a reader
checking the bundle's field list would not see that two of its members are being *derived*.
`isDtCoeff_BW` is on `abs_C_le`'s proof term and hence on the headlines', so it needs no line;
`isDtCoeff_ww` is too, but is listed because it is the one the `DtBridgeRegular`-per-index cost is
paid for and the auditor should see it named.

⚠️ **What these probes do NOT certify, and it is the whole point of the module page.**
`nonlinear_commutator_estimate` takes a `Nonlinear.MainData`, and an axiom audit sees the proof
term, not whether the hypotheses can be met — so these four lines being green would be consistent
with the theorem being vacuous at every datum anyone can name.
*(Correction, 2026-08-09: this paragraph said "**nothing exhibits one** — the all-zero datum does,
which is worse than nothing (`MATH-P08-decomp-nonvacuity`)". That was true when written and is now
false. `Nonlinear.Witness.witnessMainData` exhibits one and `witness_nondegenerate` rules the
all-zero datum out; both are probed further down this file, which is the arrangement that answers
the concern this paragraph raises. What the paragraph gets right and keeps: an axiom audit is not a
nonvacuity argument, and the reason the witness probes exist at all is that a `sorryAx` under
`witnessMainData` would make the inhabitation a fiction while leaving every consumer green.)*
The residual conditionality is disclosed on the
`thm:P08-main` alignment row, in `MATH-P08-main-conditional`, and in `Book/MainResults.lean`, which
is also where the decision **not** to add a `main_…` alias is recorded: the public surface is for
results a consumer could cite. These lines exist so that the audit does not shrink while the alias
waits, which is the P07 arrangement. -/

#print axioms LandauDamping.Nonlinear.MainData.isDtCoeff_ww
#print axioms LandauDamping.Nonlinear.MainData.divfree
#print axioms LandauDamping.Nonlinear.nonlinear_commutator_estimate
#print axioms LandauDamping.Nonlinear.nonlinear_commutator_estimate_absorbed

/-! ### P08 Stage C slices S4–S6 — the Gaussian packet, 2026-08-09

Five probes over the first concrete data the P08 bundle has ever been handed.

`Packet.srcCoeffIntegral_elt` is the workhorse: it says the packet's source-normalized mixed
coefficient **is** its profile family, *pointwise* in `(k, η)` rather than a.e., and every other
declaration of slices S4–S6 factors through it. A `sorryAx` anywhere in the packet layer surfaces
on this line.

`Packet.isWeightCoeff_weight` is the one that answers the ground on which the previous witness was
declined: it exhibits `IsWeightCoeff` at **arbitrary Gevrey radius `lam`**, not at `lam = 0`, and
it reaches `AnalysisBase`'s `hasTemperateGrowth_sobolevGevreyWeight_mul_gaussian` entire.

`Packet.memLp_energyFamily_elt` and `Packet.summable_fiberL2_dissipFamily_elt` are the two shapes
of `MainData`'s finiteness fields (`hmemE`/`hmemD`, `hsumE`/`hsumD`). They are probed because a
false step there would fabricate a finiteness, exactly as for the headline's `≠ ⊤` clauses.

`hasTemperateGrowth_sepsDerivSymbol` is the `β`-induction that `AnalysisBase`'s `GaussProfile.lean`
records as owed to this repository; it is the only new analytic content of slice S6 and it reaches
`CoordSobolev.euclidCoordDerivFamily_add_single`, hence Clairaut.

⚠️ **These probes do not *on their own* certify that `Nonlinear.MainData` is inhabited** — the
slice-S9 probe of `witnessMainData` below is what does. **Stale claim corrected 2026-08-29 at the
P21 landing** (`run_acceleration.md` §6, which is why the correction is recorded rather than
silently deleted): this paragraph read "Slices S7–S12 are not built, so
`MATH-P08-decomp-nonvacuity` stays open", and that was falsified on 2026-08-09 — slices S7–S12
landed, `Nonlinear.Witness.witnessMainData` inhabits the bundle,
`Nonlinear.Witness.witness_nondegenerate` rules the all-zero datum out, and the register entry was
**closed** the same day. -/

#print axioms LandauDamping.Nonlinear.Witness.Packet.srcCoeffIntegral_elt
#print axioms LandauDamping.Nonlinear.Witness.Packet.isWeightCoeff_weight
#print axioms LandauDamping.Nonlinear.Witness.Packet.memLp_energyFamily_elt
#print axioms LandauDamping.Nonlinear.Witness.Packet.summable_fiberL2_dissipFamily_elt
#print axioms LandauDamping.Nonlinear.Witness.hasTemperateGrowth_sepsDerivSymbol

/-! ### P08 Stage C slices S7–S8 — the lift and the field, 2026-08-09

Five more probes, over the layer that turns the packet's `L²` class into the *lift* on which
`MainData` states half its hypotheses.

`zPeriodicLift_dtLift` is the declaration that closes `MATH-P08-drift-period-cover`. It is probed
because the register entry is being **closed** on it: an entry closed on a theorem is only as good
as that theorem's axiom set, and this one is stated for an arbitrary profile, so a defect in it
would propagate to every `hper` in the programme.

`Packet.dtBridgeRegular_lift` is the whole `DtBridgeRegular` bundle at packet data — the largest
single item of slice S7 and the one that fires `MATH-P08-Seps-dtbundle`. Its two uniform bounds
are `∃ C, ∀ j x v`, so a `sorryAx` there would fabricate a uniformity, which is the failure class
this audit exists for.

`Packet.lift_dt` identifies the Fourier-multiplier picture of `𝒟ₜ` with the differential-operator
picture; it reaches `AnalysisBase`'s `srcFtCLM_lineDeriv` through the injectivity of `srcFtCLE`.

`fieldSymbol_zero` is the recorded reason a constant drift field is unavailable, and
`ofReal_witEfield` is where the field's **sign** is pinned against `fieldOfCoeff` — the one place
in slice S8 where a silent error would leave `MainData.hEfield` unprovable rather than false.

⚠️ Still not a certificate that `MainData` is inhabited: S9–S12 are not built. -/

#print axioms LandauDamping.Nonlinear.Witness.zPeriodicLift_dtLift
#print axioms LandauDamping.Nonlinear.Witness.Packet.dtBridgeRegular_lift
#print axioms LandauDamping.Nonlinear.Witness.Packet.lift_dt
#print axioms LandauDamping.Nonlinear.Witness.fieldSymbol_zero
#print axioms LandauDamping.Nonlinear.Witness.ofReal_witEfield

/-! ### P08 Stage C slices S9–S10 — the descent and the drift, 2026-08-09

Five more probes, over the layer that finally *constructs* things `MainData` had only ever carried
as hypotheses.

`descend_eq` and `liftL2Transport_of_isBoxLift` are the first constructed descent map in either
repository and its transport gate. The gate is an equation between an ambient inner product and a
cover integral, and it is where the two `(2π)^{d/2}` scalars cancel against the `(2π)^d` of
`Internal.TorusBox.map_boxToCylinder`; a `sorryAx` there would fabricate a normalization rather
than a bound, which is exactly the failure class this audit exists for.

`fundamentalDomain_ae_eq` is probed because it is the one place a *hypothesis* had to be added
that the approved blueprint does not have (`0 < d`, the `Set.Ico`-in-Pi-order trap), and the
statement is a null-set identity — the kind of claim that is easy to state vacuously.

`vDecayFlux_packet` and `shiftedDivIBP_packet` are the two remaining gated structures of
`RegularizedVP.l2_skew_cancellation`, discharged at **arbitrary `t`** (gate G-T(a)).
`shiftedDivIBP_packet` is a genuine equation of real Bochner integrals, never `True`, and it is
the largest single risk item of the Stage C build; the fallback G-T(c) (carrying `hIBP` as a
hypothesis) was not taken.

⚠️ Still not a certificate that `MainData` is inhabited: S11 and S12 are not built, so
`MATH-P08-decomp-nonvacuity` stays open and the disclosure on `thm:P08-main`'s alignment row is
unchanged. -/

#print axioms LandauDamping.Nonlinear.Witness.descend_eq
#print axioms LandauDamping.Nonlinear.Witness.fundamentalDomain_ae_eq
#print axioms LandauDamping.Nonlinear.Witness.liftL2Transport_of_isBoxLift
#print axioms LandauDamping.Nonlinear.Witness.vDecayFlux_packet
#print axioms LandauDamping.Nonlinear.Witness.shiftedDivIBP_packet

/-! ### P08 Stage C slices S11–S12 — the transport and the datum, 2026-08-09

**`MainData` is inhabited.**  `witnessMainData` is the first term of `Nonlinear.MainData` in
either repository, so `Nonlinear.nonlinear_commutator_estimate` is no longer conditional on a
bundle nothing satisfies.  A `sorryAx` anywhere under it would make the inhabitation a fiction
while leaving every consumer green, which is precisely the failure class this audit exists for —
and it is the failure class `MATH-P08-decomp-nonvacuity` has been guarding against for six moves.

`Packet.coeFn_transport` is the transport `L` on a packet, the constructor slice S6 filed as
`MATH-P08-witness-transport` rather than building; it is the prerequisite of `MainData`'s `hLg`,
`hLw`, `hLBWfield` and `hFw`, so a defect there is a defect in four of the datum's naming
equations at once.

`witness_decomposition` and `witness_main_estimate` are `prop:P08-decomp` and `thm:P08-main` read
at the datum.  The second is the declaration that makes "P08's headline is proved" say something.

⚠️ **Still not a certificate that the datum is nondegenerate — *in this slice*.**  The all-zero
datum satisfies `MainData`, so inhabitation alone closes nothing; the nondegeneracy conclusion
(the blueprint's V62) is **not** built in slices S11–S12, and `MATH-P08-decomp-nonvacuity` was
restated rather than closed here.  *(It is built in S13, immediately below, and the entry is closed
there; this note is kept as the record of what these four probes do and do not cover.)* -/

#print axioms LandauDamping.Nonlinear.Witness.Packet.coeFn_transport
#print axioms LandauDamping.Nonlinear.Witness.witnessMainData
#print axioms LandauDamping.Nonlinear.Witness.witness_decomposition
#print axioms LandauDamping.Nonlinear.Witness.witness_main_estimate

/-! ### P08 Stage C slice S13 — the datum is nondegenerate, 2026-08-09

**This is the slice that makes the inhabitation mean something.**  The all-zero datum satisfies
`Nonlinear.MainData`, so `witnessMainData` on its own closes nothing; `witness_nondegenerate` is
the conclusion that rules it out, and its load-bearing clause is `BLw α ≠ LBW α` — the commutator
`[B, L] w_α` of `eq:P08-decomp` is not structurally forced to zero.  A `sorryAx` under it would
turn a *negation* into a fiction, which is strictly worse than a fabricated bound: the whole point
of the clause is that it cannot be satisfied by the zero object, and nothing downstream would
notice.

`witBLw_elt_ne_witLBW_elt` is that clause at the packet level and is probed separately because it
is where the one quantitative step lives (`rpow_mul_exp_strictMono`, the strict monotonicity of
`r ↦ r^{σ+1}e^{λ r^s}` on `[1,∞)`), and because it is the declaration `exists_mainData_nondegenerate`
is built from.

`GaussProfile.toVel_monomialMul_ne_zero` is the measured repair of the approved blueprint's V62
sketch: that sketch proves each clause by a point evaluation at `η = 0`, which is **false** for
`v^γ` with `γ ≠ 0` because `Packet.velMul` is `∂^γ_η` on the frequency side and kills the origin.
The repair reads the monomial on the velocity side instead; if it were unsound every clause
mentioning `w_α`, `B w_α`, `L B w_α` or `𝒱` would be fiction at once.

**That declaration now lives in `AnalysisBase`** — `HarmonicAnalysis/GaussProfileNonvanishing.lean`,
promoted unchanged on 2026-08-09 under register entry `PROM-P08-base` — and `AnalysisBase`'s own
audit probes it too. It is **deliberately probed here as well**: this file's question is which
axioms *this* repository's headline results depend on, and `witness_nondegenerate` depends on this
one across the repository boundary. A probe that resolves to another library is not a duplicate of
that library's probe; it is the only thing here that would notice if the dependency changed.

**Amended 2026-08-10 by the `calC ≠ 0` build; the sentence that stood here is withdrawn as
falsified.** It read:

> "⚠️ **Still not a certificate of `calC ≠ 0`**, which is refused and filed
> (`MATH-P08-witness-calC-nonzero`)."

`calC ≠ 0` is no longer refused. `Nonlinear.Witness.calC_witnessMainData_ne_zero` proves it at
`witnessMainData` for **every `t ≠ 0`** (at `d = 1`, `ℓ₀ = 1`, `α = 0`, `σ = 1`, `lam = 0`, `2 ≤ τ`,
with `ε`, `s ∈ [0,2)` and `m` free), and `MATH-P08-witness-calC-nonzero` is **closed**. Three probes
are added below and each earns its place:

* `calC_witnessMainData_ne_zero` is the deliverable. A `sorryAx` under it would fabricate the one
  thing the whole nonvacuity programme exists to establish — that the commutator term
  `eq:P08-decomp` is built around is not merely unforced to zero but *actually* nonzero at an
  exhibited datum.
* `calT_witnessMainData_ne_zero` is what makes it bite: at `m = 0` the left-hand side of
  `witness_main_estimate` is `‖𝒯₀‖`, and this says that number is nonzero, so the landed headline
  estimate bounds something. It routes through `witness_decomposition`, so it is the probe that
  would notice if the decomposition itself went fictional.
* `calC_witness_eq_zero_of_t_eq_zero` is a **negative** result at `t = 0`, and it is the reason the
  entry it closes was *false* rather than unproved. A `sorryAx` under a vanishing theorem is the
  same hazard the `witBLw ≠ witLBW` note above describes: nothing downstream would notice, and the
  `t ≠ 0` hypothesis on the deliverable would look like caution rather than necessity.

⚠️ **Still not a certificate at general parameters.** `d > 1`, `α ≠ 0`, `lam > 0` and non-even
`σ + 1` are all open and filed as `MATH-P08-calC-general-parameters`. And it remains **not** a
witness for `prop:P08-t0-failure`, which needs `|𝒞₀|` *large* at `t = 0` where this datum's is
provably zero — `MATH-P08-t0` is untouched.

**Amended 2026-08-09 by slice S13c.**  The `𝒮ⁱⁿ` clause
`∀ β ∈ (Iic α).erase 0, TinB β (α−β) ≠ 0` **is** now part of `witness_nondegenerate` — the sentence
that stood here saying it is not proved is withdrawn.  `witTinB_elt_ne_zero` is probed separately
because it is the only clause whose coefficient is a product of *two* frequency-side derivatives of
Gaussians, and `hermiteP_ne_zero` because the entire argument rests on it: if `h_n` could be the
zero polynomial the clause would be vacuously unprovable rather than false, and a `sorryAx` there
would be invisible in every consumer. -/

#print axioms LandauDamping.Nonlinear.Witness.witness_nondegenerate
#print axioms LandauDamping.Nonlinear.Witness.exists_mainData_nondegenerate
#print axioms LandauDamping.Nonlinear.Witness.witBLw_elt_ne_witLBW_elt
#print axioms LandauDamping.Nonlinear.Witness.witTinB_elt_ne_zero
#print axioms LandauDamping.Nonlinear.hermiteP_ne_zero
#print axioms CylinderFourier.GaussProfile.toVel_monomialMul_ne_zero
#print axioms LandauDamping.Nonlinear.Witness.calC_witnessMainData_ne_zero
#print axioms LandauDamping.Nonlinear.Witness.calT_witnessMainData_ne_zero
#print axioms LandauDamping.Nonlinear.Witness.calC_witness_eq_zero_of_t_eq_zero

/-! ## P09 — the energy bootstrap improvement

**Added at the P09 landing.** P09's conclusions are stated over abstract real scalars bundled into
`EnergyBootstrap.EnergyScalars`, so none of them is a headline in the `Book/MainResults.lean` sense:
each is conditional on a bundle nothing in this repository yet constructs at a solution (register
entry `MATH-P09-carrier-seam`), and `Book/MainResults.lean` aliases no P09 name. They are probed
anyway, and each earns its place for the reason the P08 sections above give — a `sorryAx` under a
conditional theorem is exactly as invisible as one under an unconditional one, and P09's proofs
route through `AnalysisBase`'s newly landed `QuadraticClosure.quadratic_closure` and
`OneDimIntegralEstimates.integral_sqrt_one_add_sq_rpow_mul_le`, which no other line here covers.

* `EnergyScalars.sup_le` is `thm:P09-master`, `eq:P09-master`. It is the line that would notice a
  `sorryAx` in the quadratic closure, which is the packet's only genuinely load-bearing algebra.
* `EnergyScalars.dissipation_le` is `eq:P09-master-diss`, exported in conclusion position because
  the source's dissipation is `[0,∞]`-valued.
* `energy_improvement` and `dissipation_bound` are `cor:P09-improve` and `cor:P09-diss`, the two
  bootstrap corollaries — the statements a P01/P14 consumer would cite.
* `singleK_unobtainable` is `prop:P09-singleK`(ii), a **negative** result: it says the single-`K`
  improvement the first-pass sketch asserts does not follow from P07 and P08. A `sorryAx` under a
  negative result is the hazard the `calC_witness_eq_zero_of_t_eq_zero` note above describes —
  nothing downstream would notice, and the two-constant scheme this repo adopted would look like a
  choice rather than a necessity.
* `absorption_of_bootstrap` is `cor:P09-closing`, the absorption (D) at every time including
  `t = 0`, which is the one place `κ ≥ 4` is consumed.
* `hasDerivAt_sobolevGevreyWeight_sq` is `lem:P09-Bsq-deriv`, and it is the only line here that is
  **unconditional** — it needs nothing but a differentiable radius, and it is where the constant `2`
  that licenses "absorb half the dissipation" comes from.
* `Ener_eps_le_of_energyScalars` is the specialization at P01's `Ener_eps`; it is probed because the
  identification `Ener_eps = sSup (enerFun '' [0,T])` is `rfl`, and a `rfl` that silently changed
  meaning is precisely the kind of drift no consumer would see. -/

#print axioms LandauDamping.EnergyBootstrap.EnergyScalars.sup_le
#print axioms LandauDamping.EnergyBootstrap.EnergyScalars.dissipation_le
#print axioms LandauDamping.EnergyBootstrap.energy_improvement
#print axioms LandauDamping.EnergyBootstrap.dissipation_bound
#print axioms LandauDamping.EnergyBootstrap.singleK_unobtainable
#print axioms LandauDamping.EnergyBootstrap.absorption_of_bootstrap
#print axioms LandauDamping.EnergyBootstrap.hasDerivAt_sobolevGevreyWeight_sq
#print axioms LandauDamping.EnergyBootstrap.Ener_eps_le_of_energyScalars

/-! ## P10 — the density Volterra reduction (`cor:P10-reduction`)

Nine lines, at the **proving names only**, for the same reason P07 and P09 are: `Book/MainResults`
does not alias them yet (no consumer — P13 does not exist), and leaving a formalized headline off
the *listed* set is exactly the quiet shrinking of the audit that this file's second check exists
to prevent. When the aliases land, add the `main_…` lines.

What each line is load-bearing for:

* `resolvent_solve` is `lem:P10-resolvent-solve`, the whole of Layer A. It is the line that would
  notice a `sorryAx` in the causal-convolution algebra, and that algebra is a *bridge over
  Mathlib* — the class of dependency whose failure is least visible from the headline.
* `transportedKernel_le` is `lem:P10-kernel-major`, the hinge: it is what turns a time-dependent
  weighted operator into a convolution, and everything in Layer C is conditional on it.
* `Nb_resConv_le` and `integrableOn_resolvent_mul` are the two clauses of
  `thm:P10-resolvent-bound`. The second is audited separately because it is the `[0,∞] → L¹` seam
  and is the only place the packet asserts *convergence* rather than an inequality.
* `volterra_solve` is `prop:P10-volterra` and `reduction` is `cor:P10-reduction`, the packet's two
  deliverables; `reduction_Rho_eps` is the conditional bridge to the repository's landed
  `Rho_eps`, and `Nb_eq_Rho_eps` is the Tonelli identity underneath it.
* `nonvacuity` is `prop:P10-nonvacuity`, and it is the line that matters most here. Every other
  statement in the subtree is conditional on the hypothesis bundle `ass:P10-resolvent`; a
  `sorryAx` under the *witness* would leave that bundle uninhabited while every consumer still
  compiled green, which is precisely the failure `run_acceleration.md` §7 measured twice in P08. -/

#print axioms Volterra.Resolvent.resolvent_solve
#print axioms Volterra.Resolvent.transportedKernel_le
#print axioms Volterra.Resolvent.Nb_resConv_le
#print axioms Volterra.Resolvent.integrableOn_resolvent_mul
#print axioms Volterra.Resolvent.volterra_solve
#print axioms Volterra.Resolvent.reduction
#print axioms Volterra.Resolvent.reduction_Rho_eps
#print axioms Volterra.Resolvent.Nb_eq_Rho_eps
#print axioms Volterra.Resolvent.nonvacuity

/-! ## P10a — the perturbative resolvent (no-Penrose construction)

Five lines, at the proving names only: `Book/MainResults` does not alias them (no downstream
statement is rewired onto the unconditional form yet, `MATH-P10a-downstream-unconditional`), for
the same reason P07, P09, P10 and P11 slice 1 are listed at theirs.

What each line is load-bearing for:

* `thm_P10a_existence` is `thm:P10a-existence`, the capstone: it is what would notice a `sorryAx`
  anywhere in the abstract Neumann series (`Perturbative/Neumann.lean`) or the kernel majorant
  (`Perturbative/Kernel.lean`), since both are transitive dependencies.
* `volterra_solve_perturbative` is `cor:P10a-closes-entry`, the packet's consumer — the one
  declaration that closed `MATH-P10-penrose`.
* `perturbativeRes_unique_ae` and `perturbativeRes_unique_of_continuousOn` are the two forms of
  `thm:P10a-uniqueness` (the honest a.e. statement and its continuity-hypothesis upgrade to
  everywhere); a `sorryAx` under either would leave the resolvent's uniqueness unfounded while the
  existence side still compiled green.
* `perturbative_hypotheses_nonvacuous` is the non-vacuity witness — the line that matters most,
  by the same reasoning as P10's `nonvacuity`: without it the whole smallness-hypothesis bundle
  could be uninhabited while every conditional consumer still compiled. -/

#print axioms Volterra.Resolvent.thm_P10a_existence
#print axioms Volterra.Resolvent.volterra_solve_perturbative
#print axioms Volterra.Resolvent.perturbativeRes_unique_ae
#print axioms Volterra.Resolvent.perturbativeRes_unique_of_continuousOn
#print axioms Volterra.Resolvent.perturbative_hypotheses_nonvacuous

/-! ## P11 slice 1 -- the normalization, the absorption, and the two pointwise density inputs

Six lines. `Book/MainResults` aliases none of them yet (P11's headline `thm:P11-initial` is not
landed -- it waits on `lem:P11-sup`, blueprint items 11a-11b), so these are the proving names, for
the same reason P07, P09 and P10 are listed at theirs.

What each line is load-bearing for:

* `integral_thetaepsHeat` is `int Theta_eps = 1`. It is the **identity** that
  `MATH-P10-Jeps-2pi` warns about: the `(2 pi)^n` factor is inert for an upper bound and not for an
  identity, and every P11 constant is written against the normalized kernel. A `sorryAx` here would
  make the normalization vacuous while every later bound still compiled.
* `sqrt_integral_thetaepsHeat_sq` is the Cauchy-Schwarz factor that replaces the retired
  `S3Reg`-and-Sobolev route in slice 3; it is audited now because slice 3 will consume it.
* `integral_thetaepsHeat_mul_gevrey_le` is `lem:P11-heat` and
  `integral_thetaepsHeat_mul_pow_gevrey_le` is `lem:P11-heat-moment`. The second is **the only
  source of eps-smallness in the whole packet**; if it were unsound, `thm:P11-defect-repaired`'s
  `O(eps)` would be unsound and nothing else in the packet would notice.
* `sobolevGevreyWeight_prod_le_of_bare` is `lem:P11-symbol-split`, and it now carries the landed
  P07 `symbolB_prod_le_of_bare` as an instance -- so a `sorryAx` under it would silently infect a
  green P07 statement, which is precisely the cross-packet failure mode this file exists to catch.
* `sup_conv_le_of_symbol_le` is `lem:P11-Jsup`, the one statement of slice 1 that both `C_in` and
  `C_nl` route through.
* `indicator_LH_add_indicator_HH` is `lem:P11-partition`. It is listed because it is an **identity**
  and because correction C2 makes every later item depend on it: if it were unsound, every estimate
  stated on `HL^c` would be bounding the wrong set while still compiling.
* `symbolA_le_of_not_HL` is `lem:P11-transfer`, the hinge of Layer C -- it is what moves the
  bootstrap symbol off the time `t`, and everything in Layers C-D is conditional on it.
* `norm_sub_smul_le_two_mul` is `lem:P11-prefactor`, and it is the one statement in Layer C that is
  **false without its hypothesis** (`l != 0`); a `sorryAx` under it would hide exactly the
  degeneracy `rem:P08-ellnonzero` records for the same shape.
* `jbr_rpow_mul_exp_gap_le` is `lem:P11-timegap`, and it is the packet's **only** source of
  polynomial decay in `t`. Its exponent is the one the source got wrong on the first pass
  (`alpha = (b+1)/(s-a)` passes the row Schur supremum and fails the column one), so the line is
  audited beside `sub_mul_alphaP11`, the identity `(s-a) alpha = b+2` that forces the `-2` -- an
  unsound identity there would make every later Schur bound quote a divergent integral while
  compiling green.
* `norm_iteratedFDeriv_mixedBracket_rpow_le` is `lem:P11-bracket-deriv`, and it is listed for a
  reason no other line here shares: it is the statement **two earlier packets declined to build**
  (P09's `lem:P09-symbol` at its gate G5, P11's own Risks 1-2), so it is the line most likely to be
  quoted from memory rather than checked, and it is proved by an induction whose base and step both
  route through Mathlib's `iteratedFDeriv` API. `norm_iteratedFDeriv_radQuadRpow_le` is that
  induction's core and is audited beside it, because the mixed-bracket statement is a two-rewrite
  corollary of it and a `sorryAx` in the core would be invisible from the corollary's name.
* `norm_iteratedFDeriv_sobolevGevreyWeight_le` is `lem:P11-symbol-deriv`, the other half of the pair
  P09 declined, and `symbolDerivConst_mono` is its **monotonicity clause** -- listed separately
  because `lem:P11-profiles` states in its own text that the monotonicity is "the only reason a
  single `tau`-independent constant exists", so an unsound monotonicity would silently make P11's
  `C_nl` `tau`-dependent while every consumer still compiled. `norm_iteratedFDeriv_exp_le` is the
  abstract exponential half both route through. -/

#print axioms FieldTrace.integral_thetaepsHeat
#print axioms FieldTrace.sqrt_integral_thetaepsHeat_sq
#print axioms FieldTrace.integral_thetaepsHeat_mul_gevrey_le
#print axioms FieldTrace.integral_thetaepsHeat_mul_pow_gevrey_le
#print axioms LandauDamping.sobolevGevreyWeight_prod_le_of_bare
#print axioms LandauDamping.Density.sup_conv_le_of_symbol_le
#print axioms LandauDamping.Density.indicator_LH_add_indicator_HH
#print axioms LandauDamping.Density.symbolA_le_of_not_HL
#print axioms LandauDamping.Density.norm_sub_smul_le_two_mul
#print axioms CylinderFourier.norm_iteratedFDeriv_radQuadRpow_le
#print axioms CylinderFourier.norm_iteratedFDeriv_mixedBracket_rpow_le
#print axioms CylinderFourier.norm_iteratedFDeriv_exp_le
#print axioms CylinderFourier.norm_iteratedFDeriv_sobolevGevreyWeight_le
#print axioms CylinderFourier.symbolDerivConst_mono
#print axioms LandauDamping.Density.sub_mul_alphaP11
#print axioms LandauDamping.Density.jbr_rpow_mul_exp_gap_le

/-!
## The multi-index Leibniz rule (`Base/CoordSobolev/LeibnizProduct.lean`, `Base/MultiIndex.lean`)

Three lines, and none of them formalizes a labelled source statement -- this is the helper
infrastructure `MATH-coordderiv-leibniz` filed when the P11 item-11a attempt traced its obstacle to
a missing base lemma. They are audited anyway, for a reason the labelled lines above do not share:
**they are identities, and they sit below four packets.** `iteratedCoordDerivX` is total and
junk-valued off smoothness, so a `sorryAx` under any of them would be a *false identity* usable to
prove anything about a product of derivatives, and it would surface only inside whatever estimate
quoted it next.

* `CoordSobolev.leibniz_iteratedCoordDerivX_mul` is the rule itself,
  `d^beta (f g) = sum_{gamma <= beta} C(beta,gamma) . d^gamma f . d^{beta-gamma} g`, at an arbitrary
  real normed algebra and with no exponent fixed, no dimension restricted and no domain cut.
* `MultiIndex.sum_Iic_prod_choose` is the combinatorial total `sum_{gamma <= beta} C(beta,gamma)
  = 2^{|beta|}`. Listed separately because it is what turns the rule into a *constant*: it is the
  only input to the uniform bound below that is not analysis, and an unsound value there would make
  every `2^{|beta|}` downstream quote the wrong number while compiling green.
* `CoordSobolev.norm_iteratedCoordDerivX_mul_le_of_bounds` is the form consumers take,
  `|d^beta (f g)(x)| <= 2^{|beta|} A B` with `A`, `B` bound **outside** the multi-index and the
  point. It is the line P11 items 11a/11b will route through, so it is the one most likely to be
  quoted from its name rather than checked. -/

#print axioms CoordSobolev.leibniz_iteratedCoordDerivX_mul
#print axioms MultiIndex.sum_Iic_prod_choose
#print axioms CoordSobolev.norm_iteratedCoordDerivX_mul_le_of_bounds

/-!
## P11 slice 2 -- `thm:P11-easy`, the packet's headline deliverable

Three lines. `Nb_easy_le` is `thm:P11-easy` (`eq:P11-easy`, `eq:P11-Cnl`), and it discharges
`cor:P11-easy-verbatim` and `prop:P11-easy-verbatim` with it. Auditing it audits the whole of
slice 2 transitively: its proof consumes items 8, 16, 17, 18, 19, 20, 21 and 22, so a `sorryAx`
anywhere in Layers C-D would surface on this one line. That is why the intermediate estimates are
not listed separately -- they are strictly below it in the dependency order.

* `Nb_easy_le` is the estimate `N_b[T_LH + T_HH](T) <= C_nl . N_b[rho](T) . Ener_eps(T)`. It is the
  half of the packet that P12 and P13 consume, and it is **repair-independent** (nothing in slices
  1-2 mentions `Jeps` or `Pi_eps`), so it banks the deliverable before slice 3 edits any green code.
* `Cnl_pos` is listed for the reason `rem:P11-parameter-ledger` gives: the estimate is worthless
  unless the constant is finite, positive and **free of `T`, of `eps`, of `f_eps` and of the datum**.
  Positivity is the part a build can check; the freedom is visible on `Cnl`'s signature.
* `SchurTest.lintegral_diagKernel_sq_le` is the `R>=0inf` Schur test at the `k`-diagonal kernel, and
  it is listed because it is **new infrastructure below a headline**: it is obtained from
  `schur_test_l2`'s own core by truncating the density and passing to a monotone limit, and an
  unsound step there would give a Schur constant that is simply wrong while every consumer compiled
  green. -/

#print axioms LandauDamping.Density.Nb_easy_le
#print axioms LandauDamping.Density.Cnl_pos
#print axioms SchurTest.lintegral_diagKernel_sq_le

/-!
## P11 slice 3 (Layer F) -- the repaired Volterra reduction and the packet's deliverable

Five lines, in dependency order. `assembly_flat` is `thm:P11-assembly-flat`, P11's output, and
auditing it audits Layer F transitively: its proof consumes items 26, 26a, 27, 28, 29 and, through
them, the whole of slices 1-2.

* `volterra_flat` is `prop:P11-volterra-flat`. It is the repair itself -- the identity that makes
  the density kernel a **convolution** at the `eps`-independent `Kern`, so that P10's Layers A-C
  apply unchanged. It is stated as an implication from a named profile equation
  (`MATH-P10-regprofile`), and that conditionality is on its own signature, not in a docstring.
* `norm_Kflat_sub_Kern_le` is `lem:P11-Kflat-diff`, the `O(eps)` kernel difference. It is the only
  place in the packet where an `eps` is created, so an unsound step here would silently make the
  whole `eps`-smallness vacuous while everything downstream compiled green.
* `Nb_defect_le` is `thm:P11-defect-repaired`, the closure step.
* `Pi1_pos` is listed for the reason `risk 4` gives: `Pi1` is a `Real.iSup` and Mathlib returns the
  junk value `0` on an unbounded set, so a missing `BddAbove` would make `CdefFlat = 0`, `eps1 = 0`
  and `assembly_flat` **vacuous** -- green, and worthless. Positivity is the part a build can check.
* `assembly_flat` is the deliverable, conditional on P12's `hHL` and on `hfin` exactly as its
  docstring says. -/

#print axioms LandauDamping.Density.volterra_flat
#print axioms LandauDamping.Density.norm_Kflat_sub_Kern_le
#print axioms LandauDamping.Density.Nb_defect_le
#print axioms LandauDamping.Density.Pi1_pos
#print axioms LandauDamping.Density.assembly_flat

/-!
## P12 slice 1 -- the P06 interface at the rescaled parameters

Four lines. The packet's own headline (`thm:P12-main`) is not built yet; what slice 1 delivers is
the interface every later P12 item runs through, and each of these four can be vacuous or wrong in
a way the ordinary build does not see.

* `scaleRadius` is `lem:P12-rescale`(i), the repo's **first `LDParameters` construction**. Every
  other module only ever consumes an abstract `P`, so this is the one place where the twenty-four
  parameter obligations are discharged rather than assumed, and a `sorryAx` here would poison every
  later statement instantiated at a rescaled bundle.
* `exists_rowBound_SchC` and `exists_colBound_SchC` are `prop:P12-P06` in `SchurTest` shape. The
  column one is the reason the truncated kernel `SchC` exists at all: `SchurTest.ColBound`
  quantifies over all real `tau`, and the bare `Sch` is **not** zero at `tau < 0` (see the
  `Echo/SchurAssembly.lean` header, defect F1). Auditing it is what makes the repair checkable.
* `exists_schurOperator_norm_SchC` is `cor:P12-P06-operator`, the operator bound Layer C/D spend.
  It is an existential constant fed to `SchurTest.lintegral_TKbarE_sq_le`; nothing downstream can
  tell a wrong constant from a right one. -/

#print axioms LandauDamping.LDParameters.scaleRadius
#print axioms LandauDamping.Echo.exists_rowBound_SchC
#print axioms LandauDamping.Echo.exists_colBound_SchC
#print axioms LandauDamping.Echo.exists_schurOperator_norm_SchC

/-!
## P12 slice 2 -- the pointwise majorant's three estimates

Three lines, the labelled *inequalities* of Layer C. The two coefficient definitions (`cstar`,
`thetazero`) and the two kernel/term definitions (`THL`, `RemK`) carry no proof obligation and are
not audited; these three do, and each fails silently if it is wrong.

* `transfer_HL` is `lem:P12-transfer`, the packet's key pointwise estimate. It is the `HL` sibling
  of the landed `symbolA_le_of_not_HL` with **different constants** (`(3/2)^sigma` and
  `theta_0 = (2/3)^s` against `3^sigma` and `3^{-s}`), so a defect here would be invisible to
  anyone comparing the two by shape.
* `prefactor_le` is `lem:P12-prefactor`. `rem:P12-prefactor-alt` records that the route P11 takes
  (`norm_sub_smul_le_two_mul`) yields an **unbounded row sum** here; auditing this line is what
  makes it checkable that the packet did not silently take it.
* `Phiinfty_le_Ener` is `lem:P12-profiles`, second claim -- the single scalar the whole trilinear
  structure collapses into. It carries P11's undischarged bundle verbatim, so it can be vacuous;
  the axiom audit is orthogonal to that and catches the other failure mode. -/

#print axioms LandauDamping.Density.transfer_HL
#print axioms LandauDamping.Density.prefactor_le
#print axioms LandauDamping.Density.Phiinfty_le_Ener

/-!
## P12 item 20 -- the pointwise majorant itself

One line. `THL_majorant_le` is `lem:P12-majorant`, the packet's largest single item and the point
where Layers A-C meet: it is the only statement that mentions `Density.THL`, the rescaled echo
kernel `Echo.SchC (P.scaleRadius ...)` and the remainder kernel `RemK` at once, and everything
after it consumes this one inequality rather than re-deriving anything. Its constant
`C_1 = 2^(sigma/2) (3/2)^sigma C_W'` is written out rather than existentialized, so a defect in
the constant is a defect in the statement and not hidden behind an `exists`. It is audited alone,
after the three ingredient estimates above, because a `sorryAx` reached through any one of them
would surface here too -- and because this is the line P13 will cite. -/

#print axioms LandauDamping.Density.THL_majorant_le

/-!
## P12 slice 3 -- the remainder kernel's two Schur suprema, and the profile identity

Four lines. `RemK` is the kernel the `eps`-smearing costs, and Layer D is where the packet's
`O(eps)` term is actually paid for, so a silent failure here is a silent failure of the whole
smearing argument.

* `exists_rowBound_RemK` and `exists_colBound_RemK` are `lem:P12-rem-row` and `lem:P12-rem-col`.
  Both are audited, and separately, on purpose: the source's sec:P12-machine(5) records a sibling
  packet that checked one direction and asserted the other, and the two directions genuinely
  differ -- the row is closed by the drift window, the far-tail column by the gain extraction
  eq:P12-colgain. A defect in either is invisible from the other.
* `exists_schurOperator_norm_RemK` is `thm:P12-rem`. It routes through P06pre_a's abstract
  `SchurTest.lintegral_TKbarE_sq_le`, NOT the source's `lem:P10-schur`, which
  `generated/CORRESPONDENCE.md` records as deliberately not formalized.
* `lintegral_varrhoT_sq` is `lem:P12-profiles`, first claim -- an *equality*, not a bound, which
  is what lets item 26 name the right-hand side `Nb P T rho` rather than merely dominate it. An
  equality that quietly held only in one direction would not be caught by anything else here. -/

#print axioms LandauDamping.Density.exists_rowBound_RemK
#print axioms LandauDamping.Density.exists_colBound_RemK
#print axioms LandauDamping.Density.exists_schurOperator_norm_RemK
#print axioms LandauDamping.Density.lintegral_varrhoT_sq

/-!
## P12 Layer E -- the packet's two deliverables

Two lines, and they are the ones a downstream packet will actually cite.

* `Nb_THL_le` is `thm:P12-main`. It is stated in the TWO-constant form
  `Nb T_HL <= (C0 + eps C1) Nb rho Ener`, not the single-constant collapse, so the `O(eps)`
  structure of rem:P12-eps0 is a property of the STATEMENT and can be checked rather than
  believed. Its `eps`-smallness has exactly one source -- the first-moment heat constant at
  `j = 1` -- so a `sorryAx` anywhere under `C1` would silently un-price the whole smearing
  argument.
* `assembly_flat_of_P12` is `cor:P12-P11-closed`. It discharges `hHL` from
  `Density.assembly_flat` and NOTHING else: `hfin`, `hres`/`hid` and the new `hsplitHL` all
  survive, and the source's own "unconditionally in `T`" wording is not reproduced. Auditing this
  line is what makes it checkable that the discharge is real and not a restatement. -/

#print axioms LandauDamping.Density.Nb_THL_le
#print axioms LandauDamping.Density.assembly_flat_of_P12

/-!
## P13 -- the density bootstrap improvement

* `Hnl_eq_THL_add_TLH_add_THH` is `lem:P13-split` (`eq:P13-split-identity`), the identity that
  makes `assembly_flat_of_P12`'s `hsplitHL` dischargeable by instantiation. It is a pure
  bookkeeping identity, so a `sorryAx` under it would be invisible in any estimate.
* `density_improvement` is `thm:P13-main` (`eq:P13-master`) -- the `(H3)` arithmetic that
  `assembly_flat_of_P12`'s own docstring names as missing, in the `(K_Rho, K_Ener)`-separated
  form `DEC-P09-twoK` asks for. `density_improvement_toReal` is the real-valued interface P09
  consumes, and `density_improvement_singleK` is `cor:P13-verbatim`, the first-pass statement,
  which must NOT be substituted for the separated form in anything P14 consumes. -/

#print axioms LandauDamping.Density.Hnl_eq_THL_add_TLH_add_THH
#print axioms LandauDamping.Density.hHsplit_of_Hnl
#print axioms LandauDamping.Density.KRho
#print axioms LandauDamping.Density.density_improvement
#print axioms LandauDamping.Density.density_improvement_toReal
#print axioms LandauDamping.Density.density_improvement_singleK

/-!
## P14 -- the global bootstrap closure

The packet's point, and the four lines a reader of the paper layer will actually cite.

* `global_closure` is `thm:P14-closure`. It is the one declaration in the development whose
  audit value is mostly NEGATIVE: what matters is that its two improvement inputs are the
  theorems `energy_improvement_of_globalData` and `density_improvement_of_globalData` rather
  than hypotheses, so a `sorryAx` under either of those would make the closure a statement about
  nothing while still typechecking.
* `forcing_of_absorption` is where P08's absorption (D) is discharged. Until the `DEC-10` Slice B
  packet fixed the Gevrey radius, its hypothesis (Lambda) was FALSE at `t = 0` and no Lean
  declaration consumed `absorption_of_bootstrap` at all -- so this line is the audit's only
  witness that the absorption is now really used.
* `global_bound` is `thm:P14-main` and `global_bound_verbatim` is `cor:P14-verbatim`. Their
  `exists C_HL` head is `rem:P14-quantifiers`' dependency ledger; auditing them is what makes it
  checkable that the whole P09/P13/closure composition reduces to the three allowed axioms. -/

#print axioms LandauDamping.forcing_of_absorption
#print axioms LandauDamping.energy_improvement_of_globalData
#print axioms LandauDamping.density_improvement_of_globalData
#print axioms LandauDamping.global_closure
#print axioms LandauDamping.diss_bound
#print axioms LandauDamping.global_bound
#print axioms LandauDamping.global_bound_horizonSup
#print axioms LandauDamping.global_bound_verbatim
