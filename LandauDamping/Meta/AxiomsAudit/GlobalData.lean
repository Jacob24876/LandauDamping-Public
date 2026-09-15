import LandauDamping.Meta.AxiomsAudit.Limit
-- P22 Layer D item D4: `(E)` at the constructed solution. `Limit.GlobalData.Energy` imports
-- `GlobalData.EnergyDeriv` (hence `GlobalData.Envelope` -> `GlobalData.Modulus`),
-- `GlobalData.Integrability` and `Existence.Duhamel` transitively, so this one import reaches
-- every declaration probed in the D4 section below.
import LandauDamping.Limit.GlobalData.Energy
-- P22 Layer E items E1-E2: `GlobalData13`'s three resolvent fields.
import LandauDamping.Limit.GlobalData.Resolvent
-- P22 Layer E item E3: `volterra_hprofile_of_solution`'s eight analytic licences. The headline
-- module imports its three submodules (`Bounds`, `Continuity`, `Clauses`) transitively.
import LandauDamping.Limit.Profile.VolterraIntegrability
-- P22 Layer E: the two licence bundles discharged at a constructed solution.
-- P23 Layer G: the window-uniform Gevrey envelope and `ass:P08-R` at the regularized density.
import LandauDamping.Limit.GlobalData.QuadSolution
import LandauDamping.Limit.GlobalData.Density
import LandauDamping.Limit.GlobalData.GevWindow
-- P23 Layers H, I and J. `Headline` imports `Assembly`, hence `Data13`, `ForcingPair`,
-- `GevWindowRhs`, `Transcribe`, `Integrability`, `Modulus` and `Energy` transitively, so this one
-- import reaches every declaration probed in the P23 sections below.
import LandauDamping.Limit.GlobalData.Headline
-- The R8 re-measurement of `MATH-R8-epsilonlimitsetup-uniform-regclass`: the same construction
-- read one velocity moment higher, which is what settles that entry's obstruction (2) for the two
-- qualitative top-range `Limit.RegClass` fields.
import LandauDamping.Limit.GlobalData.SolutionTop
-- The R8 fifth pass: the epsilon-free per-time energy budget (`EnerBudget`), the six numerical
-- `Limit.RegClass` fields at the scale-free `Limit.regUniformConst` (`RegLicence/Numerical`), and
-- what that buys at the class level (`EpsilonLimit/InstanceUniform`). `InstanceUniform` imports
-- both of the others transitively.
import LandauDamping.Limit.EpsilonLimit.InstanceUniform

/-!
# Axiom audit, part 3 of 3 — the `GlobalData` assembly and the unconditional headline (P22, P23)

One `#print axioms` line per headline result of `LandauDamping/Limit/GlobalData/`: P22's energy
inequality, resolvent fields, Volterra licences and moment-cancellation layers, and P23's Layers
G–J — the window-uniform Gevrey envelopes, the time regularity of the regularized density, the
`GlobalData13` term, and the two deliverables `Limit.exists_globalData_of_classes` and
`Limit.global_bound_of_classes`.

Imports `LandauDamping.Meta.AxiomsAudit.Limit`, hence transitively `…Core`. See the shell
`LandauDamping/Meta/AxiomsAudit.lean` for the gate and the rules.
-/

/-! ## P22 Layer D item D4 — `(E)`, the integrated energy inequality

The endgame's largest single item (`MATH-P22-energy-inequality`), and the first `#print axioms`
probes any P22 layer carries: Layers A, B, C and D1–D3 shipped without them, which is the P21
BLOCK-2 mistake and is recorded as `HYG-P22-axiom-probes-missing`. A hole anywhere under
`energy_inequality_of_solution` would mean `GlobalData09.energy` rests on nothing, so the two
headline declarations here are exactly the ones that must be clean.
-/

-- `Limit/GlobalData/EnergyDeriv.lean` -- the moving-radius differentiation engine. The last one
-- is `GATE-H1(beta)`'s Gevrey twin and is what every line of `(E)` runs on.
#print axioms LandauDamping.Limit.abs_deriv_lam_le
#print axioms LandauDamping.Limit.gevEnergyDeriv
#print axioms LandauDamping.Limit.gevEnergyDeriv_apply
#print axioms LandauDamping.Limit.hasDerivAt_sq_sobolevGevreyWeight_mul_norm
#print axioms LandauDamping.Limit.integrable_const_mul_exp_neg_mixedBracket_rpow
#print axioms LandauDamping.Limit.exists_bound_gevEnergyDeriv
#print axioms LandauDamping.Limit.aestronglyMeasurable_of_slope
#print axioms LandauDamping.Limit.aestronglyMeasurable_sobolevGevreyWeight_mul_norm_sq
#print axioms LandauDamping.Limit.weightedCoeffSq_zero_gevreyMul
#print axioms LandauDamping.Limit.memLp_two_gevreyMul_of_gevBound
#print axioms LandauDamping.Limit.weightedCoeffSq_toReal_hasDerivAt_of_gevBound

-- `Limit/GlobalData/Energy.lean` -- item D4 itself. `energy_inequality_of_solution` is
-- `GlobalData09.energy` at the constructed solution and at that structure's own binder `G`.
#print axioms LandauDamping.Limit.enerSqFun_hasDerivAt_of_solution
#print axioms LandauDamping.Limit.re_pairing_regProfileRhs_eq_zero
#print axioms LandauDamping.Limit.energy_inequality_of_solution

/-! ## P22 Layer E items E1–E2 — `GlobalData13`'s resolvent fields

The cast bridge `kernP10 = Density.Kern` and `thm:P10a-existence` restated at the kernel
`GlobalData13.hid` names. Probed because `hid` is the only field of that structure whose kernel
argument changed, and a hole here would mean the density Volterra block is inhabited at the wrong
kernel.
-/

#print axioms Volterra.Resolvent.kernP10_eq_Kern
#print axioms Volterra.Resolvent.kernP10_eq_Kern'
#print axioms LandauDamping.Limit.resolvent_fields_of_equilibriumClass

/-! ## P22 moment-cancellation Layer A — `lem:P08-vSeps-norm` at the Gevrey weight

`Limit/Forcing/MomentNorm.lean` (blueprint `_formalization/p22_moment_cancellation.blueprint.md`
section 3, items A1–A9). Probed in full because every one of these is an *estimate* that Layers
B–D will quote by name, and because the two quadratic conversions
(`enerSqFun_sepsMoment_le`, `dissD_sepsMoment_le`) are the ones that carry the `N_m²Γ_m²` of
`eq:P08-Csharp` into the eventual `GlobalData09` constants.
-/

#print axioms LandauDamping.Limit.ennMixedL2_const_mul
#print axioms LandauDamping.Limit.ennMixedL2_gevreyMul_mul_le
#print axioms LandauDamping.Limit.ennMixedL2_gevreyMul_sepsMomentTerm_le
#print axioms LandauDamping.Limit.ennMixedL2_gevreyMul_sepsMoment_le
#print axioms LandauDamping.Limit.ennMixedL2_gevreyMul_ne_top
#print axioms LandauDamping.Limit.toReal_ennMixedL2_gevreyMul
#print axioms LandauDamping.Limit.weightedCoeffSq_gevreyMul_sepsMoment_ne_top
#print axioms LandauDamping.Limit.sqrt_weightedCoeffSq_sepsMoment_le
#print axioms LandauDamping.Limit.gevreyNormB_sepsMoment_le
#print axioms LandauDamping.Limit.dissNormB_sepsMoment_le
#print axioms LandauDamping.Limit.enerSqFun_sepsMoment_le
#print axioms LandauDamping.Limit.dissD_sepsMoment_le

/-! ## P22 `GlobalData` Layer E item E3 — `volterra_hprofile_of_solution`'s eight licences

`Limit/Profile/VolterraIntegrability{,/Bounds,/Continuity,/Clauses}.lean` (blueprint
`_formalization/p22_globaldata_construction.blueprint.md`, item E3). Probed in full: the item's
whole content is analytic licence for a landed *labelled* identity, so a hole anywhere in it would
make `eq:P11-D-exact-flat` unconditional at the constructed solution for the wrong reason. The two
headline probes are the ones Layer E5 will quote by name.
-/

#print axioms LandauDamping.Limit.volterraBgBound
#print axioms LandauDamping.Limit.volterraBgBound_nonneg
#print axioms LandauDamping.Limit.volterraNlBound
#print axioms LandauDamping.Limit.volterraNlBound_nonneg
#print axioms LandauDamping.Limit.volterraBgBound_le
#print axioms LandauDamping.Limit.volterraNlBound_le
#print axioms LandauDamping.Limit.gradVCoeff_zero_apply
#print axioms LandauDamping.Limit.norm_gradVCoeff_zero_le
#print axioms LandauDamping.Limit.regBg_zero_apply
#print axioms LandauDamping.Limit.norm_regBg_le_envBound
#print axioms LandauDamping.Limit.regQuad_eq_finsum
#print axioms LandauDamping.Limit.sepsSymbol_mul_norm_shift_le
#print axioms LandauDamping.Limit.norm_regQuad_le_envBound
#print axioms LandauDamping.Limit.continuous_thetaepsHeat_comp
#print axioms LandauDamping.Limit.continuous_sepsSymbol_comp
#print axioms LandauDamping.Limit.thetaepsHeatMax
#print axioms LandauDamping.Limit.thetaepsHeatMax_pos
#print axioms LandauDamping.Limit.thetaepsHeat_le_max
#print axioms LandauDamping.Limit.integrable_mixedBracket_rpow_neg_order
#print axioms LandauDamping.Limit.continuous_integral_thetaepsHeat_mul_of_envBound
#print axioms LandauDamping.Limit.continuous_densityTrace_of_envBound
#print axioms LandauDamping.Limit.continuous_fieldCoeff_of_envBound
#print axioms LandauDamping.Limit.continuous_regBg_of_envBound
#print axioms LandauDamping.Limit.continuous_regQuad_of_envBound
#print axioms LandauDamping.Limit.integrable_thetaepsHeat_shift_mul
#print axioms LandauDamping.Limit.integrable_prod_thetaepsHeat_mul
#print axioms LandauDamping.Limit.volterra_integrability_of_solution
#print axioms LandauDamping.Limit.volterra_hprofile_of_solution_of_envBound

/-! ## P22 moment-cancellation Layer B — `lem:P08-T0` at the shear

`Limit/Forcing/ShearPairing.lean` (blueprint section 4, items B1–B6). Probed in full: the two
pairing bounds are what Layers C and D quote five times each, and `shearPieceConst` is a constant
that reaches `GlobalData09`'s `Csharp`/`Cflat` through `Limit.CsharpQ`/`CflatQ`.
-/

#print axioms LandauDamping.Limit.shearMulCoeff
#print axioms LandauDamping.Limit.shearMulCoeff_apply
#print axioms LandauDamping.Limit.shearPieceConst
#print axioms LandauDamping.Limit.shearPieceConst_pos
#print axioms LandauDamping.Limit.shearPieceConst_nonneg
#print axioms LandauDamping.Limit.norm_symbolB_shearMul_term_le_two
#print axioms LandauDamping.Limit.ofReal_abs_re_shearMul_pairing_le
#print axioms LandauDamping.Limit.abs_re_shearMul_pairing_le
#print axioms LandauDamping.Limit.shearMulCoeff_dtSymbol_eq_shearDot_dtMul

/-! ## P22 moment-cancellation Layer C — `prop:P08-decomp` on the coefficient carrier

`Limit/Forcing/{PairingSplit,QuadDecomp}.lean` (blueprint section 5, items C1–C9). Probed in full.
`re_coeffPairing_regQuadMoment_decomp` is the declaration that closes
`MATH-P22-moment-cancellation` by exit (a), and `regQuadLicence_of_field_eq_zero` is its bundle's
non-vacuity witness — a hole under either would make that closure rest on nothing.
-/

#print axioms LandauDamping.Limit.PairingSplit
#print axioms LandauDamping.Limit.PairingSplit.finsetSum
#print axioms LandauDamping.Limit.pairingSplit_of_right_eq_zero
#print axioms LandauDamping.Limit.pairingSplit_of_left_eq_zero
#print axioms LandauDamping.Limit.coeffPairing_finsetSum_right
#print axioms LandauDamping.Limit.coeffPairing_finsetSum_left
#print axioms LandauDamping.Limit.coeffPairing_add_right
#print axioms LandauDamping.Limit.gevreyMul_finsetSum
#print axioms LandauDamping.Limit.gevreyMul_add
#print axioms LandauDamping.Limit.coeffPairing_gevreyMul_const_mul_left
#print axioms LandauDamping.Limit.coeffPairing_gevreyMul_realMul_symm
#print axioms LandauDamping.Limit.Seps_eq_weightMulCoeff
#print axioms LandauDamping.Limit.Seps_eq_sepsMoment_sub
#print axioms LandauDamping.Limit.sepsMoment_eq_Seps_add
#print axioms LandauDamping.Limit.regQuadMoment_eq_Seps_add
#print axioms LandauDamping.Limit.momentDropTerm
#print axioms LandauDamping.Limit.momentDropTerm_apply
#print axioms LandauDamping.Limit.shearDot_dtMoment_eq
#print axioms LandauDamping.Limit.ShearCancelLicence
#print axioms LandauDamping.Limit.re_coeffPairing_shearMulCoeff_eq_comm
#print axioms LandauDamping.Limit.RegQuadLicence
#print axioms LandauDamping.Limit.re_coeffPairing_regQuadMoment_decomp
#print axioms LandauDamping.Limit.shearMulCoeff_eq_zero_of_field
#print axioms LandauDamping.Limit.shearDot_eq_zero_of_field
#print axioms LandauDamping.Limit.commCoeffW_eq_zero_of_field
#print axioms LandauDamping.Limit.sepsMomentTerm_eq_zero
#print axioms LandauDamping.Limit.gevreyMul_eq_zero
#print axioms LandauDamping.Limit.shearCancelLicence_of_field_eq_zero
#print axioms LandauDamping.Limit.regQuadLicence_of_field_eq_zero

/-! ## P22 moment-cancellation Layer D, parts 1–2 — the constants, `forcingGQ`, and `hG`

`Limit/Forcing/{QuadConst,QuadRhs}.lean` plus the GATE P22-C (C-i) extraction in
`Limit/Forcing/Assembly.lean` (blueprint section 6, items D1, D5, D6, D8). `CsharpQ`/`CflatQ` are
what `GlobalData09`'s `Csharp`/`Cflat` will be pinned at and `forcingGQ` is what its `G` will be,
so a hole under any of these would put the eventual inhabitation on nothing;
`abs_re_background_pairing_sum_le` is now shared by two consumers and is probed for that reason.
-/

#print axioms LandauDamping.Limit.le_omegaConst
#print axioms LandauDamping.Limit.CsharpQ
#print axioms LandauDamping.Limit.CflatQ
#print axioms LandauDamping.Limit.CsharpQ_nonneg
#print axioms LandauDamping.Limit.CflatQ_nonneg
#print axioms LandauDamping.Limit.forcingGQ
#print axioms LandauDamping.Limit.forcingGQ_nonneg
#print axioms LandauDamping.Limit.weightMulCoeff_shearMulCoeff
#print axioms LandauDamping.Limit.momentDropTerm_eq_shearMulCoeff
#print axioms LandauDamping.Limit.norm_momentDropMul_le
#print axioms LandauDamping.Limit.abs_re_background_pairing_sum_le
#print axioms LandauDamping.Limit.coeffPairing_neg_sub_right
#print axioms LandauDamping.Limit.gevreyMul_neg_sub
#print axioms LandauDamping.Limit.re_pairing_regProfileRhs_le_forcingGQ

/-! ## P22 moment-cancellation Layer D, parts 3–5 — the error families and `eq:P08-main`

`Limit/Forcing/{QuadError,QuadMismatch,QuadMain}.lean` (blueprint section 6, items D2–D4, D7).
Probed in full. `sum_abs_re_pairing_regQuadMoment_le` is the packet's central estimate —
`eq:P08-main` at `eq:reg-profile`'s own quadratic term — and `forcingPreQ_of_solution` is
`GlobalData09.forcingPre` at the constants P22 pins, so a hole under either would put the eventual
inhabitation of that structure on nothing.
-/

#print axioms LandauDamping.Limit.coeffPairing_gevreyMul_const_mul_right
#print axioms LandauDamping.Limit.coeffPairing_gevreyMul_symbMul_symm
#print axioms LandauDamping.Limit.constSymbMul_shearMulCoeff
#print axioms LandauDamping.Limit.sepsMomentTerm_eq_constSymbMul
#print axioms LandauDamping.Limit.norm_dtSymbol_le_shift
#print axioms LandauDamping.Limit.norm_symbMul_dtSymbol_le
#print axioms LandauDamping.Limit.norm_symbMul_drop_le
#print axioms LandauDamping.Limit.norm_sepsMomentConst
#print axioms LandauDamping.Limit.norm_conj_sepsMomentConst
#print axioms LandauDamping.Limit.gevreyNormB_le_enerFun
#print axioms LandauDamping.Limit.ShearPairAbs
#print axioms LandauDamping.Limit.QuadEstLicence
#print axioms LandauDamping.Limit.gevreyNormB_sepsMoment_le_of_licence
#print axioms LandauDamping.Limit.weightedCoeffSq_sepsMoment_ne_top_of_licence
#print axioms LandauDamping.Limit.aestronglyMeasurable_sepsMoment_of_licence
#print axioms LandauDamping.Limit.jbr_le_jbr_sq
#print axioms LandauDamping.Limit.mul_seven_le_of_le
#print axioms LandauDamping.Limit.abs_re_pairing_V_le
#print axioms LandauDamping.Limit.mul_row_le
#print axioms LandauDamping.Limit.symbMul_shearDot_dtMoment_eq
#print axioms LandauDamping.Limit.abs_re_pairing_symbShear_le
#print axioms LandauDamping.Limit.mul_nx_le
#print axioms LandauDamping.Limit.gevreyNormB_le_gammaEner
#print axioms LandauDamping.Limit.abs_re_pairing_Sout_le
#print axioms LandauDamping.Limit.abs_re_pairing_Sin_le
#print axioms LandauDamping.Limit.le_omegaConst'
#print axioms LandauDamping.Limit.abs_re_pairing_error_le
#print axioms LandauDamping.Limit.sum_abs_re_pairing_regQuadMoment_le
#print axioms LandauDamping.Limit.forcingPreQ_of_solution

-- P22 moment-cancellation Layer E -- the two licence bundles, discharged. The whole point of the
-- layer is that `Limit.re_coeffPairing_regQuadMoment_decomp` and
-- `Limit.sum_abs_re_pairing_regQuadMoment_le` stop being conditional on bundles whose only
-- inhabitant was a vanishing field, so these are exactly the declarations whose axiom set has to
-- be checked rather than assumed. The Layer-D probes above cover neither.
#print axioms LandauDamping.Limit.aestronglyMeasurable_fibre_of_coeffMeasure
#print axioms LandauDamping.Limit.pairingSplit_of_exp_le
#print axioms LandauDamping.Limit.summable_norm_integral_of_exp_le
#print axioms LandauDamping.Limit.pairingSplit_gevreyMul_of_gevBound
#print axioms LandauDamping.Limit.summable_norm_integral_gevreyMul_of_gevBound
#print axioms LandauDamping.Limit.gevBound_shearMulCoeff_of_support
#print axioms LandauDamping.Limit.gevBound_shearMulCoeff_bracket_of_support
#print axioms LandauDamping.Limit.gevBound_bracket_mul
#print axioms LandauDamping.Limit.shearCancelLicence_of_gevBound
#print axioms LandauDamping.Limit.regQuadLicence_of_gevBound
#print axioms LandauDamping.Limit.quadEstLicence_of_gevBound
#print axioms LandauDamping.Limit.regQuadLicence_of_solution
#print axioms LandauDamping.Limit.quadEstLicence_of_solution
#print axioms LandauDamping.Limit.regQuadLicence_of_solution_of_conj

-- R2 (`MATH-MAIN-same-exponent`) -- the same-exponent envelope machinery that replaces the pinned
-- `Limit.exists_sobolevGevreyWeight_gevBound_exp_le` on the licence-discharge path. The pinned
-- lemma is FALSE once the two Gevrey exponents agree; these are the statements the discharges
-- above actually run on now, so their axiom sets are exactly what has to be checked rather than
-- inherited from the probes of the pinned chain.
#print axioms LandauDamping.Limit.gevBoundEveryRadius_sepsMoment
#print axioms LandauDamping.Limit.gevBoundEveryRadius_sepsMomentTerm
#print axioms LandauDamping.Limit.gevBoundEveryRadius_of_gevBound_sstar
#print axioms LandauDamping.Limit.exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le
#print axioms LandauDamping.Limit.exists_sobolevGevreyWeight_everyRadius_exp_le
#print axioms LandauDamping.Limit.weightedCoeffSq_ne_top_of_everyRadius
#print axioms LandauDamping.Limit.weightedCoeffSq_ne_top_of_gevBound_sameExponent
#print axioms LandauDamping.Limit.sobolevGevreyWeight_mul_add
#print axioms LandauDamping.Limit.exists_prod_norm_gevreyMul_everyRadius_exp_le
#print axioms LandauDamping.Limit.pairingSplit_gevreyMul_of_everyRadius
#print axioms LandauDamping.Limit.summable_norm_integral_gevreyMul_of_everyRadius
-- The final stage of `MATH-MAIN-same-exponent` (2026-09-04): `Limit.GevData.hingev` and the whole
-- solution carrier moved to `P.s`, and four consumers that used to beat a Sobolev-Gevrey weight
-- against the carrier's envelope with the exponent gap now do it with a RADIUS gap. These are the
-- estimates they run on, plus the one bridge that lets the equilibrium's `P.sstar` envelope --
-- exempt, because `ass:P07-f0` measures `f^0` at that exponent -- feed the `P.s` chain.
#print axioms LandauDamping.Limit.GevBound.mono_exponent_down
#print axioms LandauDamping.Limit.sobolevGevreyWeight_mul_norm_le_sameExponent
#print axioms LandauDamping.Limit.exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class
#print axioms LandauDamping.Limit.exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class
#print axioms LandauDamping.Limit.pairingSplit_gevreyMul_of_gevBound_sameExponent
#print axioms LandauDamping.Limit.gevWindowRadius
#print axioms LandauDamping.enerModulus_of_gevrey_continuity_at
#print axioms LandauDamping.Limit.enerModulus_of_solution

-- P23 Layer G -- `ass:P08-R` free at the regularized density, and the window-uniform envelope
-- that makes `GlobalDataEner.hmod` reachable at the constructed solution.
#print axioms LandauDamping.Limit.summable_densityWeighted_Jeps
#print axioms LandauDamping.Limit.gevBound_momentOf_glue_graded_at
#print axioms LandauDamping.Limit.gevWindow_of_solution
#print axioms LandauDamping.Limit.envWindow_of_solution

/-! ## P23 Layer H — the time regularity of the constructed solution and its density

The three facts every Volterra-side clause of `GlobalData13` was blocked on: joint continuity of
`(t, η) ↦ f_ε(t)_0(k, η)` (`DEC-P22-volterra-integrability-needs-E6`'s E6), the time-measurability
of the regularized density trace — which four landed declarations took as a hypothesis apiece —
and the finiteness of `ρ_ε`'s window mass. `hfinRho_of_solution` is the one whose failure would
make `GlobalData09.hI1`/`hI2` vacuous rather than false, so it is worth a line of its own. -/
#print axioms LandauDamping.Limit.norm_regProfileRhs_zero_le_of_envBound
#print axioms LandauDamping.Limit.continuous_solution_in_time
#print axioms LandauDamping.Limit.continuous_densityTrace_of_solution
#print axioms LandauDamping.Limit.measurable_densityTrace_of_solution
#print axioms LandauDamping.Limit.continuous_traceRreg_of_solution
#print axioms LandauDamping.Limit.hfinRho_of_solution

/-! ## P23 Layer I — `GlobalData13`'s density block, and the fifty-two-field term

`profileHnl_eq_Hnl` is `eq:P11-Hnl-flat`, the four-factor match the packet's own risk register
called its largest single-item variance; `hvolt_of_solution` is `eq:P11-D-exact-flat`. The six
measurability clauses and the two integrability clauses follow, and `globalData13_of_solution` is
the term itself — the line whose axiom set covers all fifty-two fields at once. -/
#print axioms LandauDamping.Limit.profileHnl_eq_Hnl
#print axioms LandauDamping.Limit.hvolt_of_solution
#print axioms LandauDamping.Limit.split_integrability_of_solution
#print axioms LandauDamping.Limit.continuous_Hin_of_initialClass
#print axioms LandauDamping.Limit.measurable_Hin_of_initialClass
#print axioms LandauDamping.Limit.measurable_THL_Tnl_of_solution
#print axioms LandauDamping.Limit.measurable_Hdef_of_solution
#print axioms LandauDamping.Limit.measurable_H_of_solution
#print axioms LandauDamping.Limit.integrableOn_rho_H_of_solution
#print axioms LandauDamping.Limit.measurable_Vsum_of_solution
#print axioms LandauDamping.Limit.globalData13_of_solution

/-! ## P23 Layer J — the assembly and `thm:P14-main` with no `GlobalData` hypothesis

The packet's deliverable. `exists_globalData_of_classes` inhabits all seventy-four fields of
`LandauDamping.GlobalData` from the admissible classes alone, and `global_bound_of_classes` is
`thm:P14-main` at that bundle — **the first statement in this project whose conclusion is the
three bootstrap bounds with no `GlobalData` hypothesis anywhere in it.**

⚠ A clean axiom set here is *not* the claim that `thm:P14-main` is unconditional. Both theorems
carry three analytic licences as explicit hypotheses (`DEC-P23-headline-licences` minus its
order-`0` reflection symmetry, which is proved at the constructed solution since 2026-09-05), and
an explicit hypothesis is invisible to `#print axioms` by construction — the same distinction the
P08 entries above spell out at length. -/
#print axioms LandauDamping.Limit.norm_W_le_rpow_neg_two
#print axioms LandauDamping.Limit.hfin_of_solution
#print axioms LandauDamping.Limit.rhsWindowConst
#print axioms LandauDamping.Limit.le_rhsWindowConst
#print axioms LandauDamping.Limit.rhsWindowConst_nonneg
#print axioms LandauDamping.Limit.gevWindowRhs_of_solution
#print axioms LandauDamping.Limit.integrable_of_solution_scalars_of_forcing
#print axioms LandauDamping.Limit.integrable_of_solution_scalars
#print axioms LandauDamping.Limit.pairingSplit_gevreyMul_regQuadMoment
#print axioms LandauDamping.Limit.pairingSplit_gevreyMul_regBg_of_solution
#print axioms LandauDamping.Limit.hG_of_solution
#print axioms LandauDamping.Limit.exists_globalData_of_classes
#print axioms LandauDamping.Limit.global_bound_of_classes
#print axioms LandauDamping.Book.main_global_bound_of_classes

/-! ## R8 re-measurement — the construction one velocity moment higher

`exists_regProfileSolution_globalData13_extraMoment` is `exists_regProfileSolution_globalData13_unconditional`
with the glue theorem's `∀ Pp` quantifier instantiated at `Limit.extraMomentParameters P`, so its
three `GlobalData13` clauses land on `multiIndexLeDeg d (⌊P.m⌋ + 1)` at the same weight and the same
solution.

⚠ A clean axiom set here says nothing about `Limit.RegClass.henerTop`, which is numerical and which
no declaration in this section supplies; see `MATH-R8-epsilonlimitsetup-uniform-regclass`. -/
#print axioms LandauDamping.Limit.extraMomentParameters
#print axioms LandauDamping.Limit.floor_extraMomentParameters
#print axioms LandauDamping.Limit.extraMomentParameters_two_mul_floor_lt
#print axioms LandauDamping.Limit.GevData.of_extraMoment
#print axioms LandauDamping.Limit.exists_regProfileSolution_globalData13_extraMoment
#print axioms LandauDamping.Limit.exists_regProfileSolution_topMoment_L2_fin

/-! ## R8 fifth pass — the epsilon-free budget and the numerical `RegClass` fields

`exists_regProfileSolution_enerBudget_of_classes` is `thm:P14-main`'s energy clause at the
constructed solution, with `C_HL` bound **before** the scale (`global_bound_uniform`, not
`global_bound`) and the running supremum read at a single time through
`GlobalData.bddAbove_enerFun`.  Running it at `Limit.extraMomentParameters P` and downgrading the
solution along `Limit.RegProfileSolution.ofExtraMoment` gives `RegClass.henerTop` together with
`hener`, `hbound` and `hboundMid`; raising the constant to `Limit.regUniformConst` gives
`hf0bound` and `hf0boundOne` as well.

⚠ **A clean axiom set here still says nothing about the two *qualitative* fields of
`Limit.RegClassQual` — `hf0`, `hf0meas`; of its original six, `hL2`, `hL2Top` and
`hl1L2` became theorems at the constructed witness on 2026-09-05
(`Limit/RegLicence/QualFibre.lean`) and `hint` was deleted the same day from `RegClass`,
`RegClassResidual` and `RegClassQual` alike, as redundant at the only index any consumer spends
(`Limit.RegClass.hint_zero_at`, `Limit/RegLicence/Class.lean`) — about `Limit.RegEnergyInput`,
about
`DEC-P23-headline-licences`' three
analytic licences, or about the closure window** — `EpsilonLimitSetup.C` asks for the class at every
positive scale and P14's bootstrap closes only below its two thresholds.  No `EpsilonLimitSetup` is
built from these, and no headline may report the epsilon-limit results as unconditional.  See
`MATH-R8-epsilonlimitsetup-uniform-regclass` corrections (1′), (2″), (6′), (7′), (8′). -/
#print axioms LandauDamping.Limit.enerFun_le_of_Ener_eps_le
#print axioms LandauDamping.Limit.enerSum_le_of_globalData
#print axioms LandauDamping.Limit.exists_regProfileSolution_enerBudget_of_classes
#print axioms LandauDamping.Limit.RegProfileSolution.ofExtraMoment
#print axioms LandauDamping.Limit.EquilibriumClass.extraMoment
#print axioms LandauDamping.Limit.topEnerConst
#print axioms LandauDamping.Limit.two_le_topEnerConst
#print axioms LandauDamping.Limit.topEpsStar
#print axioms LandauDamping.Limit.regUniformConst
#print axioms LandauDamping.Limit.regUniformConst_nonneg
#print axioms LandauDamping.Limit.exists_regProfileSolution_numericalFields_of_classes
#print axioms LandauDamping.Limit.exists_regProfileSolution_uniformNumerical_of_classes
#print axioms LandauDamping.Limit.hfin_of_hfinTop
#print axioms LandauDamping.Limit.regClassResidual_of_qual
#print axioms LandauDamping.Limit.exists_regClassFamily_uniform_of_classes
