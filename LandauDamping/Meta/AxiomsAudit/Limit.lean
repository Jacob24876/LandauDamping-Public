import LandauDamping.Meta.AxiomsAudit.Core
import LandauDamping.Book.PublicAssembly.IndependentTheorem
import LandauDamping.Book.PublicAssembly.IndependentNonvacuity
import LandauDamping.Book.PublicAssembly.LiteralEquilibrium
import LandauDamping.Gevrey.SourceSmallData
import LandauDamping.Gevrey.InitialBoundsAt
import LandauDamping.Book.PublicAssembly.CompletionParameters
import LandauDamping.Book.PublicAssembly.SourcePublic
import LandauDamping.Book.PublicAssembly.SourceConstructionTrace
import LandauDamping.Limit.EpsilonLimit.GlobalFieldEverywhere
import LandauDamping.Limit.EpsilonLimit.GlobalScatDamping
import LandauDamping.Limit.Damping
import LandauDamping.Limit.DampingModewise
import LandauDamping.Limit.RegularizerError
import LandauDamping.Limit.FieldApplications
-- P15a: the Cauchy-repair mechanisms. `Product` transitively imports `NormBridge`, `MixedNorm`,
-- `Symbol` and `Shear`; `Commutator` adds `FieldModeSum`. `Cancellation` and `FieldXlow` are
-- separate leaves of the subtree.
import LandauDamping.Limit.CauchyRepair.Cancellation
import LandauDamping.Limit.CauchyRepair.FieldXlow
import LandauDamping.Limit.CauchyRepair.Product
import LandauDamping.Limit.CauchyRepair.Commutator
-- R8 Stage 1: the classical reconstruction; transitively imports its `Decay` and `Synthesis`
-- submodules and `Limit/EpsilonLimit/PointwiseRep`.
import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction
-- R8 Stages 3-4: the physical density, field and everywhere Vlasov equation. `Equation` is the
-- head and transitively imports `Modulation`, `Inversion`, `ShearInversion`, `Directional`,
-- `Multipliers` and `Density`, hence also `JointRegularity` and `MeanZero`.
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Equation
-- P10 regprofile: the coefficient-carrier realization of `eq:reg-profile` /
-- `eq:unreg-profile`. `Volterra` transitively imports `Mild`, `Algebra`, `Solution`,
-- `QuadMoment`, `Moments` and `Defs`; `Unreg` is the only leaf not under it.
import LandauDamping.Limit.Profile.Volterra
import LandauDamping.Limit.Profile.Unreg
-- P15a Layer H (items 28-42). `Energy` transitively imports `Pairing` (hence `Cancellation`) and
-- `Limit/Classes`; `VectorProduct` sits over `Product`; `Streaming` over `Product` and
-- `Profile/Moments`; `DiffFamily` over `Profile/Unreg`.
import LandauDamping.Limit.CauchyRepair.VectorProduct
import LandauDamping.Limit.CauchyRepair.Energy
import LandauDamping.Limit.CauchyRepair.DiffFamily
import LandauDamping.Limit.CauchyRepair.Streaming
-- P15a Layer H-D: `UniqWitness` transitively imports `Uniqueness`, `LinPairing`, `UniqData`,
-- `UniqDerived`, `UniqClass`, `Finiteness`, `Order` and `PairingAlgebra`.
import LandauDamping.Limit.CauchyRepair.UniqWitness
-- P19 Layer B: the Coulomb instantiation certificate.
import LandauDamping.Limit.CauchyRepair.Coulomb
-- P19 Layer C: the two admissibility classes and their nondegenerate witness.
import LandauDamping.Limit.AdmissibleWitness
import LandauDamping.Limit.ClosureTable
import LandauDamping.Limit.EpsilonLimit.Main
-- R9 follow-up: the Gevrey bound at every retained limiting moment, and the class-shaped data it
-- yields. `LimitData` transitively imports `S3Limit`, `MomentL2`, `MomentGevrey`, `Naming`,
-- `MomentRep`, `MomentTrace`, `Shift`, `Fold` and `EpsilonLimit/ConjSym`.
import LandauDamping.Limit.EpsilonLimit.HkmClass.LimitData
-- R9 follow-up (b4): the equilibrium's higher velocity moments at a Schwartz-class `f0`, and the
-- per-moment equation restated with `hf0bd`/`hf0line` discharged. Pulls
-- `EquilibriumBridge/SchwartzHigherMoments` and `HkmClass/SolutionOnLimit` behind it.
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentEquationSchwartz
-- R5: coefficient-level conservation of the total perturbation mass.
import LandauDamping.Limit.EpsilonLimit.MeanZero
-- P20 keystone: `contDiff_tsum_of_iteratedCoordDerivX_le` and its two dependencies are not
-- transitively pulled in by `Existence.Glue` (that chain only *uses* `FrechetFromCoord`'s
-- consumers, none of which have landed yet), so the audit needs it named explicitly.
import LandauDamping.Base.CoordSobolev.FrechetFromCoord
import LandauDamping.Limit.Existence.Glue
-- P20a Part C: `Existence.Continuation` is the constructed exhausting family and the
-- barrier-only headline. It imports `Existence.Glue` transitively, but the line above is kept
-- because the Glue-layer probes below are read against it.
import LandauDamping.Limit.Existence.Continuation
-- P20b: Part A's `MomentEqn` and Part B's whole Gevrey chain sit behind this one import; the
-- `Existence.Glue` chain above does not reach either.
import LandauDamping.Limit.Existence.Gevrey.Fields
-- P20b "Tier 2": the graded continuation. `Existence.ContinuationHi` imports `Existence.ExtendHi`
-- and `Existence.Glue` transitively, so the graded probes at the bottom of this file need only it.
import LandauDamping.Limit.Existence.ContinuationHi
-- P20b Layer G4d: the wiring of branch (F-iii) onto that graded family. Imports both
-- `Existence.Gevrey.FieldsGlobal` and `Existence.ContinuationHi` transitively.
import LandauDamping.Limit.Existence.Gevrey.FieldsGlobalHi
-- P20b "Tier 3": the Gevrey envelope of that same graded family, and branch (F-iii) with its
-- Gevrey hypothesis discharged. Imports `Existence.Gevrey.ClosureGlobal` transitively.
import LandauDamping.Limit.Existence.Gevrey.ClosureGlobalHi
-- P20 barrier: the order-`0` a-priori estimate of `prop:P00-continuation`, and the unconditional
-- global existence theorem it discharges (`Barrier.Unconditional` imports `Barrier.Main`).
import LandauDamping.Limit.Existence.Barrier.Unconditional
-- P20 barrier items 22-23: the GRADED a-priori estimate and the four discharges it makes possible
-- (`Barrier.UnconditionalHi` imports `Barrier.MainHi` and both `Gevrey/*Hi.lean` bridges).
import LandauDamping.Limit.Existence.Barrier.UnconditionalHi
-- P21: the P08 -> P09 carrier bridge. `Limit.Forcing.Assembly` sits at the top of the eight-module
-- chain (`Assembly` -> `Pairing` -> `Region` -> {`CommutatorBound` -> `Commutator`, `Lattice` ->
-- `TraceR` -> `Trace`}), so this one import reaches every P21 declaration probed below.
import LandauDamping.Limit.Forcing.Assembly
-- P22 moment-cancellation Layer A: `lem:P08-vSeps-norm` on the Gevrey-weighted coefficient
-- carrier. `Limit.Forcing.MomentNorm` is a sibling of `Assembly` over `Forcing.Pairing`, so it is
-- not reached by the import above and needs its own.
import LandauDamping.Limit.Forcing.MomentNorm
-- P22 moment-cancellation Layer B: `lem:P08-T0` at the shear. `Limit.Forcing.ShearPairing` is a
-- sibling of `MomentNorm` over `Forcing.Pairing` and needs its own import.
import LandauDamping.Limit.Forcing.ShearPairing
-- P22 moment-cancellation Layer C: `prop:P08-decomp`. `Limit.Forcing.QuadDecomp` sits above
-- `Forcing.PairingSplit` -> `Forcing.ShearPairing`, so this one import reaches both layers.
import LandauDamping.Limit.Forcing.QuadDecomp
-- P22 moment-cancellation Layer D parts 1-2: the constants, the forcing, and `eq:P09-E`'s slot.
import LandauDamping.Limit.Forcing.QuadRhs
-- P22 moment-cancellation Layer D parts 3-5: the error families and `eq:P08-main`.
import LandauDamping.Limit.Forcing.QuadMain
-- R3 closeout: the equilibrium bridge over a Schwartz-class physical `f0`. `SchwartzMoments`
-- transitively imports `SchwartzDatum`, hence `MomentProfile` and `EquilibriumBridge`.
import LandauDamping.Limit.EquilibriumBridge.SchwartzMoments
-- R6: the weighted scattering tower. `Close` transitively imports `Assembly`, `Decay`,
-- `PuncturedField`, `Rate`, `Interp`, `Inherit`, `RadiusGap` and `Carrier`.
import LandauDamping.Limit.WeightedScattering.Close
-- R10: the global coefficient carrier and the public global existence/trace/PDE theorem.
import LandauDamping.Book.PublicAssembly.Global
import LandauDamping.Book.PublicAssembly.GlobalFourClause
-- The velocity-convention bridge at the equilibrium, and the public global theorem read at it so
-- that its initial trace carries the source's literal `f^0`.
import LandauDamping.Physical.EquilibriumDilation
import LandauDamping.Physical.CompetitorEquation
import LandauDamping.Physical.CompetitorVelocityFamily
import LandauDamping.Physical.CompetitorConj
import LandauDamping.Physical.CompetitorClassOn
import LandauDamping.Physical.CompetitorInversion
import LandauDamping.Book.PublicAssembly.PhysicalUniqueness
import LandauDamping.Book.PublicAssembly.GlobalEquilibrium
import LandauDamping.Limit.EpsilonLimit.GlobalIncrement
import LandauDamping.Book.PublicAssembly.PhysicalDatum
import LandauDamping.Book.PublicAssembly.PhysicalTrace
import LandauDamping.Limit.DatumBridge.GaussianDatum

/-!
# Axiom audit, part 2 of 3 — the `ε → 0` limit and the profile carrier (P15 through P21)

One `#print axioms` line per headline result of the `LandauDamping/Limit/` tree below the
`GlobalData` assembly: the `ε → 0` limit and damping headlines, the P15a Cauchy-repair
mechanisms, `eq:reg-profile` and `eq:unreg-profile` on the coefficient carrier, the two
admissibility classes, the P16 bundle and its non-degeneracy witness, the P18 coefficient-carrier
`A3`, the P20/P20b existence and graded-moment hierarchy, and the P21 P08→P09 carrier bridge.

Imports `LandauDamping.Meta.AxiomsAudit.Core`, so every name that part carries is in scope here
too. See the shell `LandauDamping/Meta/AxiomsAudit.lean` for the gate and the rules.
-/

/-! ## P15 -- the epsilon limit, scattering, and Landau damping

Nine lines, chosen so that a hole anywhere on the packet's spine is visible.

* `global_bound_uniform` and `global_bound_family` are the P14/P15 seam: `eq:P15-uniform` is the
  single fact the whole packet is built on, and it exists only because the `exists C_HL` was
  hoisted outside the `GlobalData` binder. A `sorryAx` under either would make every P15 bound a
  statement about nothing while each individual estimate still typechecked.
* `bareFieldCoeff_mode_sum_le` and `phaseSupSobolevNorm_barePullbackField_le` are the two halves
  of `lem:P15-field`, the packet's central new estimate, and `barePullbackField_WNinf_le` is their
  composition. The point of that lemma is a **constant**, and a constant is exactly what a hole
  propagates into silently.
* `enerFun_Jeps_le` and `Seps_sub_xlow_le` are the two regularizer estimates that actually carry
  analysis (`lem:P15-reg-bounded`'s `J` half is a Young convolution against a Gevrey-weighted heat
  kernel; `lem:P15-reg-error`'s `S` half is the frequency split).
* `scattering` and `damping` are the packet's two headlines. Both are conditional on the
  `Limit.ScatteringData` bundle -- which is why `scatteringData_zero`, the inhabitation witness, is
  audited alongside them: an inhabited-but-degenerate bundle is the failure mode
  `MATH-P08-decomp-nonvacuity` was filed for, and the audit is where that stays visible. -/

#print axioms LandauDamping.global_bound_uniform
#print axioms LandauDamping.global_bound_family
#print axioms LandauDamping.Limit.bareFieldCoeff_mode_sum_le
#print axioms LandauDamping.Limit.phaseSupSobolevNorm_barePullbackField_le
#print axioms LandauDamping.Limit.barePullbackField_WNinf_le
#print axioms LandauDamping.Limit.enerFun_Jeps_le
#print axioms LandauDamping.Limit.Seps_sub_xlow_le
#print axioms LandauDamping.Limit.scatteringData_zero
#print axioms LandauDamping.Limit.scattering
#print axioms LandauDamping.Limit.damping

/-! ## P17 — `thm:P15-damping` refined: `hlip` discharged, and the mode-wise rate

Three lines, prose kept short for `HYG-axioms-audit-hard-cap`. `lipschitz_bareDensityHNorm` is the
packet's one genuinely new argument and `damping_of_scatteringData` is `damping` with it discharged,
so a `sorryAx` in either would be invisible to the `damping` line above — a different declaration,
which would still report clean. `damping_modewise` is the headline and the closing evidence of
`MATH-P17-modewise-rate`; its content is an *exponential* factor, exactly the shape a hole hides in,
since a vacuous version would still look like a Gevrey rate on the page. All three stay conditional
on the `Limit.ScatteringData` bundle, so `scatteringData_zero` above is their witness too. -/

#print axioms LandauDamping.Limit.lipschitz_bareDensityHNorm
#print axioms LandauDamping.Limit.damping_of_scatteringData
#print axioms LandauDamping.Limit.damping_modewise

/-! ## P15a — the Cauchy-repair mechanisms (blueprint items 1–27)

Five lines, at the proving names. `Book/MainResults` aliases none of them: the packet lands
`prop:P15-cauchy`'s two **mechanisms** and not its assembly, which is still blocked by
`MATH-P10-regprofile` (Layer H, items 28–32, is not written), so there is no headline to alias yet.
That is precisely why the audit matters here — a `sorryAx` in a mechanism with no capstone above it
is invisible to every other gate.

What each line is load-bearing for:

* `re_inner_sobolev_shear_eq_re_inner_comm` is `eq:P15a-exact-cancel`, finding `find:I`'s repair:
  the top-order self-paired term is **exactly zero**, so the whole derivative loss the source feared
  reduces to a commutator. It is an *identity*, not an estimate, which is the worst case for a hole:
  a `sorryAx` under it would silently turn "exactly zero" into nothing at all while every estimate
  above it still typechecked. It is also the packet's one declaration carrying a mathematical (not
  merely analytic) added hypothesis — `hconj`, GATE-B branch (β) — so it is the line that keeps that
  conditionality visible.
* `bareFieldCoeff_l2_weighted_le_xlowNorm` is the landed **replacement** for `eq:P15a-aniso-Hq0`,
  which finding M3 shows is false as displayed (`‖𝓕[h](t)‖_{H^{q_0}_{z,v}} = ∞`). The point of a
  replacement statement is that it is true and provable, so the audit is where that claim stops
  being a note in a register entry (`MATH-P15a-aniso-Hq0`).
* `shearDot_sobolevNormQ_le` is `lem:P15a-product` repaired — sub-gap (b), the anisotropic estimate
  of GATE-A branch (i). Its whole value is that it is **unconditional in `γ_W`**; a hole anywhere
  under it (the dual sheared Minkowski bound, the `ℓ¹_kL²_η` finiteness lemma) would leave that
  claim standing on nothing.
* `commCoeff_sobolevNormQ_le` is `eq:P15a-commutator-bound` repaired — sub-gap (a). Like
  `lem:P15-field`, the point of the lemma is a **constant**, and a constant is exactly what a hole
  propagates into silently.
* `commCoeff_bound_at_background` is the applied form, `cor:P15-field-appl`(a) at general `N`
  composed with the previous line. It is the only P15a declaration that touches the real field
  (`bareFieldCoeff`, `bareFieldCoeff_mode_sum_le`) rather than an abstract lattice coefficient
  family, so it is the line that would notice a hole on the seam between the repair layer and the
  landed P15 field estimates. -/

#print axioms LandauDamping.Limit.re_inner_sobolev_shear_eq_re_inner_comm
#print axioms LandauDamping.Limit.bareFieldCoeff_l2_weighted_le_xlowNorm
#print axioms LandauDamping.Limit.shearDot_sobolevNormQ_le
#print axioms LandauDamping.Limit.commCoeff_sobolevNormQ_le
#print axioms LandauDamping.Limit.commCoeff_bound_at_background
/-! ## P10 regprofile — `eq:reg-profile` and `eq:unreg-profile` on the coefficient carrier

Seven lines. `Book/MainResults` aliases none of them yet, for the same reason as P15a: this packet
lands the *equation* and its algebra, not `prop:P15a-cauchy-repaired`'s assembly, so there is no
headline above them — which is exactly when a `sorryAx` is invisible to every other gate.

What each line is load-bearing for:

* `regProfileSolution_of_zeroMode` is the **nondegeneracy** witness (blueprint `GATE-D(b)`), and it
  is the one declaration whose whole value is that something is *not* vacuous: it says that for any
  zero-mode-supported velocity-moment family the constant-in-time family solves the equation, i.e.
  that `heqn` does not force `a = 0`. A hole under it would turn `run_acceleration.md` §7's own test
  ("a witness without a nondegeneracy conclusion closes nothing") into a green check over nothing.
* `regQuadComm_of_field_eq_zero` is the satisfiability witness for `GATE-E`'s license `hcomm`. Same
  failure mode, one level down: if this were a hole, every conditional identification lemma in
  `Profile/QuadMoment.lean` could be conditional on an unsatisfiable hypothesis and read as content.
* `isVelocityMomentFamily_sepsMoment` is `lem:P00-Smap`'s conclusion on this carrier — `S_ε`
  preserves the velocity-moment class, with an **explicit** family. It is an identity-level statement
  whose failure would leave `regQuadMoment` well-typed and meaningless.
* `iteratedCoordDerivX_regQuad` is item `M5`'s identification, the declaration that makes
  `RegProfileSolution.heqn` an *expansion* rather than a differently-shaped assumption. It carries
  `GATE-E`'s license, so it is also the line that keeps that conditionality visible.
* `diff_hasDerivAt` is `eq:P15-diff-eqn` derived rather than assumed, and it is what
  `prop:P15-cauchy`'s Grönwall consumes. Its content is the five-term regrouping; a hole would leave
  the `Lin`/`Rem` split standing on nothing while the types still matched.
* `volterra_flat_of_solution` is `eq:P11-D-exact-flat` for a `RegProfileSolution` — the deliverable
  that pays `MATH-P10-regprofile`'s own named cost, `Density.volterra_flat`'s `hprofile` slot. It is
  the packet's only statement that a *landed* theorem was waiting for, so a hole here would
  retroactively empty that closure.
* `unreg_diff_hasDerivAt` is `thm:P15a-uniqueness`'s difference equation at every multi-index, i.e.
  P15a item 28's `hlin`/`hdiff` pair derived instead of assumed. It is the packet's cleanest claim
  (no regularizer, no Gaussian symbol, no inequality), which makes it the one most likely to be
  trusted without checking. -/

#print axioms LandauDamping.Limit.regProfileSolution_of_zeroMode
#print axioms LandauDamping.Limit.regQuadComm_of_field_eq_zero
#print axioms LandauDamping.Limit.isVelocityMomentFamily_sepsMoment
#print axioms LandauDamping.Limit.iteratedCoordDerivX_regQuad
#print axioms LandauDamping.Limit.diff_hasDerivAt
#print axioms LandauDamping.Limit.volterra_flat_of_solution
#print axioms LandauDamping.Limit.unreg_diff_hasDerivAt

/-! ## P15a Layer H — the vector-shape repair, the energy identity and the Grönwall engine

`_formalization/p15a_cauchy_repair.blueprint.md`'s re-planned Layer H, items 28–42. Five lines, and
they are audited for the reason the P10-regprofile section above gives: `Book/MainResults` aliases
none of them, so there is no headline above them, and that is exactly when a `sorryAx` is invisible
to every other gate. (The assembly they exist for — items 43–46, `thm:P15a-uniqueness` — **is**
landed now and is audited in the section below; when this section was written it was not, and the
reason for auditing these five is unchanged either way.)

* `shearDot_vector_sobolevNormQ_le` is blueprint finding **N3** repaired: the landed
  `shearDot_sobolevNormQ_le` is stated for the *scalar* shear and every term of the profile
  difference equation is genuinely `Fin d`-indexed, so before this declaration **no landed estimate
  applied to any term of that equation**. A hole here would leave the whole product layer citable
  and empty.
* `sq_sobolevNormQ_hasDerivAt` is `GATE-H1(β)`: the pointwise-to-field-level energy identity,
  **proved** by dominated differentiation on `coeffMeasure d d` rather than carried as a license.
  It is the one declaration in this packet that *closed* a register entry
  (`MATH-P15a-energy-fieldlevel`) and narrowed another (`MATH-P09-frozen`), so a hole under it would
  retroactively empty both — and the entry it closed exists precisely because the superseded
  blueprint cited a theorem that does not apply, i.e. this is a step the project has already got
  wrong once.
* `sqXlow_le_gronwallBound` is the engine `eq:P15-cauchy-concl` runs on, and it is the only place
  `Limit/Classes.lean`'s sum-of-norms convention is traded against the root-sum-of-squares the
  Grönwall needs. A hole would hide a squared `#{α}` factor rather than a type error.
* `isVelocityMomentFamily_sub` is blueprint finding **N1** in Lean: it is what makes
  `thm:P15a-uniqueness` unconditional in `MATH-P10-shear-momentderiv` rather than conditional on it.
  Its whole value is that it carries **no** `hcomm`, so a hole here would silently restore a
  conditionality two register entries now say is absent.
* `sobolevNormQ_dtMoment_le` is the price of the streaming multiplier — one Sobolev order and a
  `(1+|t|)` — and it is the dependency the blueprint's Layer H-D does not list. It is the only new
  inequality of this slice. -/

#print axioms LandauDamping.Limit.shearDot_vector_sobolevNormQ_le
#print axioms LandauDamping.Limit.sq_sobolevNormQ_hasDerivAt
#print axioms LandauDamping.Limit.sqXlow_le_gronwallBound
#print axioms LandauDamping.Limit.isVelocityMomentFamily_sub
#print axioms LandauDamping.Limit.sobolevNormQ_dtMoment_le

/-! ## P15a Layer H-D — `thm:P15a-uniqueness` and its non-vacuity

`_formalization/p15a_cauchy_repair.blueprint.md`'s Layer H-D, items 41 and 43–46, under
`GATE-H3(A)` and `GATE-H4(β)`. `Book/MainResults` aliases none of these either — the packet's
public surface was fixed at twenty-five results before this layer existed — so the same argument
applies: without these lines a `sorryAx` under the packet's terminal theorem would be invisible.

* `unreg_lin_pairing_le` is the `Lin` bound, and it is the widest signature in the packet: four
  shear terms, the exact cancellation, and the four Cauchy–Schwarz steps. A hole here would leave
  every group's constant citable and empty.
* `unreg_cauchy_stability` and `unreg_uniqueness` are `eq:P15-cauchy-concl` at `ε = ε'` and
  `thm:P15a-uniqueness` itself. They are the two declarations whose landing narrows
  `MATH-P15-cauchy-derivloss` to the regularized half and gives `MATH-P10a-uniqueness-ae` its second
  instance, so a hole under either would retroactively empty two register decisions.
* `unreg_uniqueness_nonvacuous` is the inhabitation. It is the *only* declaration establishing that
  `UnregClass`, `UnregDiffLicense` and the `GATE-H1` energy input are simultaneously satisfiable, so
  a hole here would make the uniqueness theorem vacuous in exactly the way
  `run_acceleration.md` §7 warns about while every other gate stayed green.
* `weightedCoeffSq_shearDot_vector_ne_top` is blocker 1 of `MATH-P15a-uniqueness-assembly` in one
  declaration: `sobolevNormQ` is a `toReal`, so without it the Cauchy–Schwarz of `Pairing.lean`
  applies to nothing and the whole assembly is vacuous rather than wrong.
* `unreg_uniqueness_coulomb` (P19 Layer B) is the instantiation certificate at `d = 3`,
  `γ_W = 1`, and it is the *only* declaration that names the physically central parameters. The
  vacuity it rules out was invisible for a packet precisely because nothing named them, so a hole
  here would restore exactly that blind spot. -/

#print axioms LandauDamping.Limit.unreg_lin_pairing_le
#print axioms LandauDamping.Limit.unreg_cauchy_stability
#print axioms LandauDamping.Limit.unreg_uniqueness
#print axioms LandauDamping.Limit.unreg_uniqueness_nonvacuous
#print axioms LandauDamping.Limit.weightedCoeffSq_shearDot_vector_ne_top
#print axioms LandauDamping.Limit.unreg_uniqueness_coulomb

/-! ## P19 Layer C -- the two admissibility classes

Two declarations, and each is the sole carrier of a claim a register decision now rests on.

* `resolvent_of_equilibriumClass` is the elaboration probe that makes `Limit.EquilibriumClass` an
  assertion rather than a wish: it consumes five of the class's fields in one application of
  `thm:P10a-existence`. A hole here would leave a class whose fields nothing checks against the
  hypothesis list they claim to bundle.
* `equilibriumClass_gaussian` is the **nondegenerate** inhabitation. Its degenerate sibling
  (`equilibriumClass_zero`) shows both classes are satisfied by the all-zero datum, so a hole under
  the nondegenerate witness would leave the classes citable and empty in exactly the way
  `run_acceleration.md` section 7 warns about -- and it is the declaration that partially
  discharges `MATH-P07-maxwellian`'s Gevrey/moment half. -/

#print axioms LandauDamping.Limit.resolvent_of_equilibriumClass
#print axioms LandauDamping.Limit.equilibriumClass_gaussian

/-! ## P16a -- the concrete instantiation layer for `ImportedRegularizedEstimates`

Seven declarations, chosen because each one is the *sole* carrier of a fact that some register
decision now rests on. A hole under any of them would leave a green build and an empty claim.

* `RegularizedVP.mixedL2Norm_coeffOfXast` is the whole carrier/coefficient bridge, and it is what
  closed `MATH-torus-instance`. Probed together with `LandauDamping.hF_of_coeffOfXast`, which is
  the `rfl` that made the instance-diamond hypothesis evaporate at all three of its consumer
  sites: if either were unsound, three `Gevrey/` dominations would silently become vacuous.
* `RegularizedVP.physicalOf_two_sided` is `eq:P00B-base-domination` at `r_* = 0` -- the inclusion
  `A₀`, gate `G3` branch (P-A), which every `L²` energy argument consumes as `physRep_dominated`;
  it is not the source's `m(D)⁻¹` (`DEC-7` open, `physicalOf_realizes` deleted). Probed alongside
  `norm_physicalOf_zero`, the `M = 0` isometry the skew bridge rests on.
* `RegularizedVP.PhaseSupW.norm_apply_le` is the only property of the field space that A4 uses, and
  the only statement establishing that `PhaseSupW`'s norm dominates pointwise values at all. A hole
  here empties the tame product.
* `RegularizedVP.norm_prodLowConcrete_le` is A4, and
  `RegularizedVP.FepsConcrete_norm_le` / `FepsConcrete_diff_norm_le` are A1 and A2. These three are
  the estimates the bundle assumes and P16a discharges; they are the packet's deliverable, and a
  hole under one would make the discharge nominal. -/

#print axioms RegularizedVP.mixedL2Norm_coeffOfXast
#print axioms LandauDamping.hF_of_coeffOfXast
#print axioms RegularizedVP.physicalOf_two_sided
#print axioms RegularizedVP.norm_physicalOf_zero
#print axioms RegularizedVP.PhaseSupW.norm_apply_le
#print axioms RegularizedVP.norm_prodLowConcrete_le
#print axioms RegularizedVP.FepsConcrete_norm_le
#print axioms RegularizedVP.FepsConcrete_diff_norm_le

/-! ## P16a Layer F -- the bundle term and the unconditional headline

The packet's deliverable, and the four declarations a reader would cite.

* `RegularizedVP.linearizedBundle` is the **term** of `ass:P00B-imported-estimates`. Everything
  from `RegularizedVP/Field.lean` onward was bundle-conditional for the whole of Stage 7; a
  `sorryAx` here would silently restore that conditionality while every downstream statement kept
  reading as unconditional, which is the single most valuable thing in this packet to probe.
* `RegularizedVP.regularizedVP_linearized_gwp` is the headline itself -- the P00 GWP statement
  with no bundle hypothesis and no `hL2ceil` hypothesis.
* `RegularizedVP.linearizedOperators_NL_jointContinuous` is the field that replaced the false
  sup-norm continuity claim (`MATH-P16-feps-continuity`), and the only nontrivial *analytic* field
  of the bundle -- the other three (A1, A2, A4) are probed above. It is also the one whose
  statement a reader is most likely to take on trust, since the negative result it replaces is
  recorded only in prose.
* `RegularizedVP.hL2ceil_of_L2_zero` is what makes the headline reachable at all without the skew
  cancellation; a hole in it would make `DEC-8` look closed when it is not. -/

#print axioms RegularizedVP.linearizedBundle
#print axioms RegularizedVP.linearizedOperators_NL_jointContinuous
#print axioms RegularizedVP.hL2ceil_of_L2_zero
#print axioms RegularizedVP.regularizedVP_linearized_gwp

/-! ## P16a item 26 -- the non-degeneracy witness (`MATH-P16-nondegeneracy`, closed)

The two declarations that make the section above non-vacuous. Everything else in this packet
would hold verbatim of a bundle whose field functional were identically zero, so a `sorryAx`
under either of these would leave the headline formally intact and mathematically empty -- which
is precisely the failure mode `run_acceleration.md` §7 exists to catch, and the reason these are
probed separately from the bundle itself.

* `RegularizedVP.linearizedBundle_nondegenerate` is blueprint item 26: at the `M = 0` single-mode
  witness both the bundle's field and its vector field are nonzero.
* `RegularizedVP.exists_linearizedBundle_nondegenerate` discharges that statement's three
  hypotheses on `(k₀, Ŵ)` at concrete data, so the non-degeneracy claim is not itself vacuous.
  A hole here would be the subtler of the two failures: item 26 could be true-but-unusable with
  unsatisfiable hypotheses and read exactly the same. -/

#print axioms RegularizedVP.linearizedBundle_nondegenerate
#print axioms RegularizedVP.exists_linearizedBundle_nondegenerate

/-! ## P16b -- the quadratic equation

`P16a` discharged every field of `ass:P00B-imported-estimates` at `Seps = 0`; `P16b` discharges
them at the **honest** `S_ε` and lands the headline for the full `eq:reg-profile` right-hand side.
Seven probes, each chosen because a `sorryAx` under it would make a specific overclaim possible:
`norm_DtSepsXast_le` is **A3** (`lem:P00-Smap`), the packet's one genuinely open estimate, and
every bound downstream of the bundle's `CS` rests on it; `sepsPhys_selfAdjoint` is the one L8 input
the bundle carries as a *field*; `shiftedDivIBP_of_integrable` turns the `ShiftedDivIBP` **gate**
into a theorem, so a hole would make `SkewCancellation.lean`'s revised docstring an unsupported
claim about the corpus; `hL2ceil_of_skewBridge` is `DEC-8`, and a hole would make that entry look
closed while the ceiling rested on nothing; `quadraticBundle` is the term and
`regularizedVP_quadratic_gwp` the headline; and `quadraticBundle_Seps_ne_zero` is the non-vacuity
fact separating this bundle from `P16a`'s (`S_ε` injective, hence not the zero operator), probed
separately because the rest of the packet would read identically of a bundle whose smoothing
operator annihilated everything -- and that bundle exists one module upstream. `Feps ≠ 0` and
`NL_ε ≠ 0` are **not** claimed here and so not probed; that is
`MATH-P16-quadratic-nondegeneracy`. -/

#print axioms RegularizedVP.norm_DtSepsXast_le
#print axioms RegularizedVP.sepsPhys_selfAdjoint
#print axioms RegularizedVP.shiftedDivIBP_of_integrable
#print axioms RegularizedVP.hL2ceil_of_skewBridge
#print axioms RegularizedVP.quadraticBundle
#print axioms RegularizedVP.quadraticBundle_Seps_ne_zero
#print axioms RegularizedVP.regularizedVP_quadratic_gwp

/-! ## P16 post-`G3`-reversal -- the skew bridge and the quadratic field witness

`skewBridge_of_lift` is the term of `L2SkewBridgeData` that no nontrivial-multiplier `physRep` can
have (`MATH-P16-seps-smooth-lift`, second obstruction closed); `regularizedVP_quadratic_gwp_of_lift`
is the headline over its concrete inputs; `quadraticBundle_Feps_ne_zero` is the closed half of
`MATH-P16-quadratic-nondegeneracy`, probed separately because the rest of the quadratic layer reads
identically of a bundle whose field functional is `0`. -/

#print axioms RegularizedVP.skewBridge_of_lift
#print axioms RegularizedVP.regularizedVP_quadratic_gwp_of_lift
#print axioms RegularizedVP.quadraticBundle_Feps_ne_zero

/-! ## P18 -- `A3` on the coefficient carrier

Three probes, one per layer whose conclusion a later packet will cite.
`Limit.xlowNorm_sepsMoment_le` is `A3`'s `S_eps` half at arbitrary velocity-moment budget and is
the declaration `DEC-GA-carrier`'s trigger names, so a hole here would make that gate read as
confirmed on nothing; `Limit.smoothing_bound_xlow` is `A3` itself
(`ImportedRegularizedEstimates.smoothing_bound`) on this carrier, the joint bound whose constant
locates the whole `eps`-dependence in one summand; `Limit.xlowNorm_regProfileRhs_le` is the closure
statement P20 is to be planned against, and a hole under it would make the two structural claims
that decide P20's design -- quadratic in `||b||_{X_low(q)}`, order-pair coupling confined to `f^0`
-- unsupported. -/

#print axioms LandauDamping.Limit.xlowNorm_sepsMoment_le
#print axioms LandauDamping.Limit.smoothing_bound_xlow
#print axioms LandauDamping.Limit.xlowNorm_regProfileRhs_le

/-! ## P20 -- local existence for `eq:reg-profile` at fixed `eps > 0`

Eight probes. `shearSummable_reg` and `regQuadComm_of_reg_field` are the two obligations
`Pi_eps`'s finite mode support discharges (`MATH-P18-shearsummable-reg`,
`MATH-P10-shear-momentderiv`, both restated to the unregularized side).
`envBound_regProfileRhsZero_sub` is the contraction's Lipschitz engine and
`regIterZero_duhamelMapZero` the invariant ball; `exists_picardSetup` is what stops the rest being
vacuous. `picardLimitZero_hasDerivAt` is `eq:reg-profile` at `alpha = 0` as a two-sided
`HasDerivAt`, `..._nondegenerate` is the headline with the two conjuncts that deny the landed
witnesses' degeneracies, and `momentOf_picardLimitZero_hasDerivAt_zero` is the same equation in
`RegProfileSolutionOn.heqn`'s own shape. A hole under any of them would make the packet's claim to
have constructed a non-trivial solution empty. -/

#print axioms LandauDamping.Limit.shearSummable_reg
#print axioms LandauDamping.Limit.regQuadComm_of_reg_field
#print axioms LandauDamping.Limit.envBound_regProfileRhsZero_sub
#print axioms LandauDamping.Limit.regIterZero_duhamelMapZero
#print axioms LandauDamping.Limit.exists_picardSetup
#print axioms LandauDamping.Limit.picardLimitZero_hasDerivAt
#print axioms LandauDamping.Limit.exists_regProfileRhsZeroSolution_nondegenerate
#print axioms LandauDamping.Limit.momentOf_picardLimitZero_hasDerivAt_zero

/-! GATE P20-B's discriminator. `hasFDerivAt_intervalIntegral_of_uniform_deriv_bound` is blueprint
item 35's interchange and `iteratedCoordDerivX_regQuad_momentOf` its identification half at every
multi-index; a hole under either would make `DEC-P20-moment-construction`'s recorded verdict --
that the analytic steps close and only the regularity input is missing -- read as confirmed on
nothing. -/

#print axioms LandauDamping.Limit.hasFDerivAt_intervalIntegral_of_uniform_deriv_bound
#print axioms LandauDamping.Limit.iteratedCoordDerivX_regQuad_momentOf

/-! GATE P20-B branch (B-gamma). `abs_dtSymbol_mul_abs_sepsDerivSymbol_le` is the whole content of
the per-order envelope hierarchy -- the streaming bracket paid by the symbol at `gamma != 0` and by
the Gaussian gain at `gamma = 0` -- and `envBound_dtMoment_sepsMoment` is the composite it supports;
a hole under either would make the hierarchy's `eps`-accounting read as confirmed on nothing. -/

#print axioms LandauDamping.Limit.abs_dtSymbol_mul_abs_sepsDerivSymbol_le
#print axioms LandauDamping.Limit.envBound_dtMoment_sepsMoment

/-! P20 Layer F/H, as repaired by P20a Part B. `duhamel_unique` is one-window uniqueness and
`duhamel_unique_long` is its chained form on an interval of ARBITRARY length -- the latter is what
makes gluing well-defined, since the one-window form is restricted by `theta = L(T).r <= 1/2`.
`exists_global_regProfileRhsZeroSolution` is the barrier-conditional global headline at
`alpha = 0`; a hole under any of them would make the global statement -- the packet's reason for
existing -- read as confirmed on nothing.

`picardSetup_all_horizons_degenerate` is the P20a Part B finding turned into a theorem: the LANDED
headline's hypothesis bundle (one `PicardSetup` at every natural horizon) is satisfiable only at the
zero datum over the zero equilibrium once `1 <= d`, so the landed global theorem was vacuous
(`MATH-P20a-global-headline-vacuous`). A hole under it would leave the repair unjustified.
`exists_stepFamily` is the dual check that the REPLACEMENT bundle is inhabited. -/

#print axioms LandauDamping.Limit.duhamel_unique
#print axioms LandauDamping.Limit.duhamel_unique_long
#print axioms LandauDamping.Limit.glue_solves
#print axioms LandauDamping.Limit.picardSetup_all_horizons_degenerate
#print axioms LandauDamping.Limit.exists_stepFamily
#print axioms LandauDamping.Limit.exists_global_regProfileRhsZeroSolution

/-! P20a Part C -- the exhausting family, CONSTRUCTED (GATE P20a-D, approved as structured).
`regIterZero_stitch` and `duhamel_stitch` are the stitching apparatus (the class and the
Duhamel-from-`0` identity survive two junctions), `exists_duhamel_extend` is one extension step,
`exists_family_regProfileRhsZeroSolution` is the family on `[-n, n]` for every `n : N`, and
`exists_global_regProfileRhsZeroSolution_of_barrier` is the resulting headline: ONE field on all of
`R` solving `eq:reg-profile` at `alpha = 0` from the BARRIER ALONE. A hole under any of them would
make `MATH-P20-basetime-picard`'s closure -- the packet's whole point -- read as confirmed on
nothing, and would leave the barrier-only headline resting on air. -/

#print axioms LandauDamping.Limit.regIterZero_stitch
#print axioms LandauDamping.Limit.duhamel_stitch
#print axioms LandauDamping.Limit.exists_duhamel_extend
#print axioms LandauDamping.Limit.exists_family_regProfileRhsZeroSolution
#print axioms LandauDamping.Limit.exists_global_regProfileRhsZeroSolution_of_barrier

/-! P20 barrier items 7-11 -- the ORDER-`0` A-PRIORI ESTIMATE of `prop:P00-continuation`.
`re_coeffPairing_regQuad_eq_zero` is `lem:P00-L2`, the exact skew-cancellation that makes the `L^2`
inequality CLOSED; `sq_mixedL2Norm_hasDerivAt_of_duhamel` is the field-level energy derivative it is
spent on (and the construction `MATH-P15a-uniqueness-assembly` residual (b) says nobody makes);
`mixedL2Norm_le_of_duhamel` is `eq:P00-L2-growth`; `envBound_le_of_duhamel` is
`eq:P00-continuation`; `regProfileRhsZero_conjRefl` and `conjSymmetric_of_duhamel` are what let the
solution's conjugate symmetry be PROVED from the datum's rather than assumed; and
`barrier_regProfileRhsZero` is the packet headline, and
`exists_global_regProfileRhsZeroSolution_unconditional` is what it buys: the composition with
`exists_global_regProfileRhsZeroSolution_of_barrier`, i.e. GLOBAL EXISTENCE FOR `eq:reg-profile` AT
`alpha = 0` WITH NO BARRIER HYPOTHESIS. That last line is the one that has to be clean for
`MATH-P20-apriori-barrier`'s order-`0` form to be discharged rather than asserted: it is the only
declaration in the tree whose statement contains neither `hbarrier` nor `hbarrierHi` and still
concludes a global solution obeying `eq:P00-continuation`'s bound. A hole under any of these would
mean the order-`0` estimate itself rests on nothing. (GATE P20-C branch (C-i') was decided
2026-08-29 and `DEC-P20-barrier-local-boundedness` closed with it, which is what made the
composition typecheck; before that the headline carried one hypothesis the slot did not offer.) -/

#print axioms LandauDamping.Limit.re_coeffPairing_regQuad_eq_zero
#print axioms LandauDamping.Limit.sq_mixedL2Norm_hasDerivAt_of_duhamel
#print axioms LandauDamping.Limit.mixedL2Norm_le_of_duhamel
#print axioms LandauDamping.Limit.envBound_le_of_duhamel
#print axioms LandauDamping.Limit.regProfileRhsZero_conjRefl
#print axioms LandauDamping.Limit.conjSymmetric_of_duhamel
#print axioms LandauDamping.Limit.barrier_regProfileRhsZero
#print axioms LandauDamping.Limit.exists_global_regProfileRhsZeroSolution_unconditional

/-! P20's keystone. `norm_le_of_norm_apply_single_le` is the multilinear basis bound and
`contDiff_tsum_of_iteratedCoordDerivX_le` the smoothness-of-a-sum theorem it exists for; these are
the reverse of `WordDeriv`'s bridge, whose forward direction the whole `iteratedCoordDerivX` Sobolev
layer already runs on, so a hole under either would be load-bearing twice over.

**That first declaration now lives in `AnalysisBase`** — `Analysis/MultilinearBasisBound.lean`,
namespace `MultilinearBasisBound`, promoted unchanged (statement and proof) on 2026-08-28 under
register entry `PROM-P20-frechet-from-coord` (now closed). It is **deliberately probed here as
well**, same reasoning as the `GaussProfileNonvanishing` precedent above: this file's question is
which axioms *this* repository's headline results depend on, and both bridges below depend on this
one across the repository boundary, so a probe that resolves to another library is not a duplicate
of that library's probe. -/

#print axioms MultilinearBasisBound.norm_le_of_norm_apply_single_le
#print axioms CoordSobolev.norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le
#print axioms CoordSobolev.contDiff_tsum_of_iteratedCoordDerivX_le

/-! ## P20b -- the graded moment hierarchy and the a-posteriori Gevrey upgrade

Import: `LandauDamping.Limit.Existence.Gevrey.Fields` (which pulls Part A's `MomentEqn` and Part
B's whole Gevrey chain behind it). Six probes, all names checked to resolve as
`LandauDamping.Limit....` before the lines were written -- `HYG-axioms-audit-hard-cap`'s lesson (i),
applied prospectively.

`exists_regProfileSolutionOn_nondegenerate` is Part A's headline: `eq:reg-profile` solved at EVERY
truncated velocity moment, with the conjuncts that deny the landed witnesses' degeneracies. It is
what `DEC-P20-moment-construction` closes on. `contDiff_picardLimitZero_fibre` is the single
analytic fact that entry identified as missing, and both Parts rest on it -- Part A for
`RegIterHi.hsm`, Part B for item 54's smoothness conjunct.

`gevBound_momentOf_picardLimitZero` is Part B's a-posteriori upgrade, affine in the elapsed time
with no fixed point. `S3RegX_gevrey_picardLimit` is the first from-scratch `S3RegX` producer in
either repository (`MATH-P20-s3regx-no-producer`, closed on it), and
`weightedCoeffSq_gevrey_picardLimit_ne_top` is where the stretched-exponential lattice sum is spent.
`globalData13_solution_fields` packages all three `GlobalData13` fields on the local window
(GATE P20b-F branch (F-i)); a hole under it would make the packet's whole reason for existing --
that P13's solution-side standing hypotheses hold at a solution someone actually built -- read as
confirmed on nothing. -/

#print axioms LandauDamping.Limit.contDiff_picardLimitZero_fibre
#print axioms LandauDamping.Limit.exists_regProfileSolutionOn_nondegenerate
#print axioms LandauDamping.Limit.gevBound_momentOf_picardLimitZero
#print axioms LandauDamping.Limit.S3RegX_gevrey_picardLimit
#print axioms LandauDamping.Limit.weightedCoeffSq_gevrey_picardLimit_ne_top
#print axioms LandauDamping.Limit.globalData13_solution_fields

/-! P20b "Tier 2" -- the GRADED continuation (blueprint `p20b_graded_exhausting_family`, items
Cg1-Cg13). `exists_duhamelHi_extend` is one graded extension step,
`exists_family_regProfileHiSolution` is the graded exhausting family on `[-n, n]` for every `n : N`,
and `exists_global_regProfileHiSolution_of_barrier` is the graded headline: ONE field on all of `R`
whose EVERY velocity moment solves `eq:reg-profile` from the graded BARRIER ALONE -- the same
statement as `exists_global_regProfileRhsZeroSolution_of_barrier` above with the `alpha = 0`
restriction removed. `barrierHi_of_zero_potential` and
`exists_global_regProfileHiSolution_of_barrier_nonvacuous` are what keep that headline from being a
claim about an empty hypothesis bundle (`MATH-P20a-global-headline-vacuous`'s lesson), so a hole
under either would be exactly as load-bearing as a hole under the headline itself. -/

#print axioms LandauDamping.Limit.exists_duhamelHi_extend
#print axioms LandauDamping.Limit.exists_family_regProfileHiSolution
#print axioms LandauDamping.Limit.exists_global_regProfileHiSolution_of_barrier
#print axioms LandauDamping.Limit.barrierHi_of_zero_potential
#print axioms LandauDamping.Limit.exists_global_regProfileHiSolution_of_barrier_nonvacuous

/-! P20b Layer G4c/G4d -- GATE P20b-F branch (F-iii) and the wiring that feeds it.
`globalData13_solution_fields_glued` states `GlobalData13`'s three solution-side fields on ALL of
`Set.Ici 0` at the glued global field, under two graded hypotheses on the exhausting family; it was
landed without an audit line and is added here.
`exists_globalData13_solution_fields_glued_of_barrierHi` composes it with the graded exhausting
family above, discharging EIGHT of its nine hypotheses -- so a hole under either would mean the
packet's central claim, that P13's solution-side standing hypotheses hold at a solution someone
actually built on the whole half-line, rests on nothing. The one hypothesis left, `hgradgev`, is
open by design (`MATH-P20-gevrey-upgrade`) and appears as an antecedent inside the conclusion, which
is why the audit line still means what it says. -/

#print axioms LandauDamping.Limit.globalData13_solution_fields_glued
#print axioms LandauDamping.Limit.globalData13_solution_fields_glued_of_family
#print axioms LandauDamping.Limit.exists_globalData13_solution_fields_glued_of_barrierHi

/-! P20b "Tier 3" -- branch (F-iii) with NO Gevrey hypothesis on the constructed solution.
`gevBound_momentOf_glue` is the discharge itself: the glued global field's velocity moments carry a
Gevrey envelope at every `tau >= 0`, at radius `Limit.gevUpgradeRadius Pp tau`, off the standing
`Limit.MomentData`/`Limit.GevData` data bundles and the family's own polynomial envelope and Duhamel
identity -- no assumption about the solution's Gevrey regularity anywhere.
`gevBound_momentOf_glue_graded` is that same discharge at the BI-graded barrier of GATE P20-A branch
(A-i), which the landed one has no instantiation for (it binds one `B : N -> R` at every horizon,
and the graded family supplies a different order-graded function at each horizon); it is what the
Tier-3 bridge below actually calls, so a hole under it is a hole under the headline.
`globalData13_solution_fields_glued_of_gevBound` is branch (F-iii) at exactly that hypothesis (the
landed `globalData13_solution_fields_glued` above is its corollary, statement unchanged), and
`exists_globalData13_solution_fields_glued_of_barrierHi_gev` is the packet's headline: the three
`GlobalData13` clauses on all of `Set.Ici 0` from `hbarrierHi` and the data bundles alone.
NOTE what these lines certify and what they do not: they certify no axiom hole, NOT that `hgradgev`
was proved -- it was not, and it is not attainable (`MATH-P20-gevrey-upgrade`, closed, explains
why). `hbarrierHi` remains open by design (`MATH-P20-apriori-barrier`) and, as before, appears as a
hypothesis rather than inside the conclusion, so a hole under any of these would mean the packet's
central claim rests on nothing. -/

#print axioms LandauDamping.Limit.gevBound_momentOf_glue
#print axioms LandauDamping.Limit.gevBound_momentOf_glue_graded
#print axioms LandauDamping.Limit.globalData13_solution_fields_glued_of_gevBound
#print axioms LandauDamping.Limit.globalData13_solution_fields_glued_of_family_gev
#print axioms LandauDamping.Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev

/-! P20 graded barrier, items 22-23 -- the GRADED barrier PROVED and the four `hbarrierHi`
consumers DISCHARGED. `barrier_regProfileHi` is the bi-graded a-priori bound of
`prop:P00-continuation` at every velocity-moment order, in the exact shape those four ask for; the
four `..._unconditional` theorems are the compositions, and none of them carries a barrier
hypothesis. These are the lines that matter most in this file: every P20b headline above is
conditional on `hbarrierHi`, so a hole under `barrier_regProfileHi` would mean the discharge is
vacuous and the whole graded chain is still assumed. Note what they certify and what they do not:
no axiom hole, NOT that the theorems are hypothesis-free -- `Limit.MomentData`, `(d : R) < q0`
(`MATH-P20-barrier-q0-threshold`), the three conjugate symmetries (`MATH-P08-Wreal`) and, for the
Gevrey two, `hgradgev`/`Limit.GevData` inside the conclusion all remain. Five lines added; see
`HYG-axioms-audit-hard-cap`, which this file is still over. -/

#print axioms LandauDamping.Limit.barrier_regProfileHi
#print axioms LandauDamping.Limit.exists_family_regProfileHiSolution_unconditional
#print axioms LandauDamping.Limit.exists_global_regProfileHiSolution_unconditional

-- the last two names are longer than the line limit on their own; `check_axioms.py` matches the
-- name Lean prints, so they cannot be abbreviated or wrapped
section
set_option linter.style.longLine false
#print axioms LandauDamping.Limit.exists_globalData13_solution_fields_glued_of_barrierHi_unconditional
#print axioms LandauDamping.Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional
end

/-! ## P21 -- the P08 -> P09 carrier bridge (`Limit/Forcing/`, eight modules)

**Added 2026-08-29, repairing the P21 full-packet audit's BLOCK-2.** The packet landed across four
commits (`c0147a9`, `9d154e7`, `c95d41b`, `bf94ecc`) with **zero** `#print axioms` lines, so the
gate's then-reported "341 headline result(s)" was the pre-P21 number and certified nothing about any
P21 theorem. That is `AGENTS.md`'s *"a diagnostic command is not a gate unless something reads its
output and exits nonzero"* in its other form: the gate ran, passed, and had nothing to say about the
packet -- and nothing exited nonzero to point that out. It is also the second consecutive instance
of the drift `HYG-axioms-audit-hard-cap` already names, that a packet split across several commits
leaves the audit behind at every commit but the last.

**Scope: every theorem-shaped declaration in the eight modules, sixty-two of them, not a headline
subset.** The usual bar here is "what a reader would cite", and by that bar four lines would do
(`forcingPre_of_solution`, `sum_comm_pairing_symbolB_le`, `traceR_of_globalData13_clauses`,
`re_inner_symbolB_shear_eq_re_inner_comm`). The bar is deliberately dropped for this packet, because
the defect being repaired is *under*-coverage and because the file's own header says the bar for
inclusion should stay low: a probe is cheap, and the alternative is deciding declaration-by-
declaration which of an already-unaudited packet deserves a gate.

**Two `def`s are probed and the other fourteen are not.** `traceR` (`eq:P09-Rfun`) and `forcingG`
(`eq:P09-pairings`) are labelled headline *objects* carrying their own `alignment:` rows, so a
register entry can close on them; the file's existing convention probes exactly this kind of `def`
(`witnessMainData`, `KRho`, `linearizedBundle`, `quadraticBundle`, `skewBridge_of_lift` -- five of
the previous 341 lines). The remaining P21 `def`s are named constants and plumbing whose content is
audited through the `_pos`/`_nonneg`/`_apply` theorems listed below them.

**NOTE what these lines certify and what they do not.** They certify no axiom hole anywhere in the
P21 surface. **They were written before P23 Layer J and their claim about `GlobalData09` is now
false; corrected here rather than left to rot** (`run_acceleration.md` section 6). `GlobalData09`
IS inhabited, at `Limit.exists_globalData_of_classes`
(`Limit/GlobalData/Assembly.lean`), and `MATH-P21-globaldata09-inhabitation` is CLOSED. It has
nineteen fields, not sixteen; `forcingPre_of_solution` is one supplier among them and is itself off
the critical path, the endgame using `Limit.forcingPreQ_of_solution` at `Limit.forcingGQ`
(`DEC-P22-quadratic-forcing-constants`). Nor do they make reachable the three declarations that
`DEC-P21-region-dichotomy-unusable` records as having no consumer
(`norm_commCoeff_symbolB_lattice_term_le_lowHigh`, `..._dichotomy`, `abs_symbolB_sub_le_lowHigh`);
those are probed because they are landed and public, not because anything depends on them. See
`HYG-axioms-audit-hard-cap`, which this file is well over and which this section makes worse --
recorded there, not absorbed. -/

-- `Limit/Forcing/Trace.lean` -- `eq:P08-T` at the bare trace. Namespace `LandauDamping`, not
-- `LandauDamping.Limit`, unlike every other module of the packet.
#print axioms LandauDamping.streamNormA_mono_order
#print axioms LandauDamping.ennStreamNormA_bareTrace_le_tsum_fiber_sup
#print axioms LandauDamping.streamNormA_bareTrace_le_enerFun
#print axioms LandauDamping.streamNormA_bareTrace_le_enerFun_uniform

-- `Limit/Forcing/TraceR.lean` -- `eq:P09-Rfun`, and the first `GlobalData09` field at a
-- constructed solution.
#print axioms LandauDamping.Limit.traceR
#print axioms LandauDamping.Limit.traceR_nonneg
#print axioms LandauDamping.Limit.traceR_le_enerFun
#print axioms LandauDamping.Limit.traceR_of_globalData13_clauses

-- `Limit/Forcing/Commutator.lean` -- the exact cancellation at an ARBITRARY REAL WEIGHT, and
-- `lem:P08-drift` clause (i) on the coefficient carrier.
#print axioms LandauDamping.Limit.weightMulCoeff_apply
#print axioms LandauDamping.Limit.weightMulCoeff_bracket_rpow
#print axioms LandauDamping.Limit.commCoeffW_apply
#print axioms LandauDamping.Limit.commCoeffW_bracket_rpow
#print axioms LandauDamping.Limit.weight_shearDot_dt_eq
#print axioms LandauDamping.Limit.re_inner_weight_shear_eq_re_inner_comm
#print axioms LandauDamping.Limit.re_inner_symbolB_shear_eq_re_inner_comm

-- `Limit/Forcing/CommutatorBound.lean` -- the pointwise commutator majorant at `symbolB`, in both
-- frequency regions. The last three are the ones with no consumer.
#print axioms LandauDamping.Limit.commSymbolBConst_pos
#print axioms LandauDamping.Limit.commSymbolBConst_nonneg
#print axioms LandauDamping.Limit.commSymbolBLowHighConst_pos
#print axioms LandauDamping.Limit.commSymbolBLowHighConst_nonneg
#print axioms LandauDamping.Limit.commSymbolBRegionConst_pos
#print axioms LandauDamping.Limit.commSymbolBRegionConst_nonneg
#print axioms LandauDamping.Limit.commB_polyFactor_bound
#print axioms LandauDamping.Limit.norm_commCoeff_symbolB_lattice_term_le
#print axioms LandauDamping.Limit.abs_symbolB_sub_le_lowHigh
#print axioms LandauDamping.Limit.norm_commCoeff_symbolB_lattice_term_le_lowHigh
#print axioms LandauDamping.Limit.norm_commCoeff_symbolB_lattice_term_le_dichotomy

-- `Limit/Forcing/Lattice.lean` -- `eq:P07-l2k`, `lem:P08-Zlower` and `eq:P08-q`: the lattice-side
-- factors and the packet's only source of time decay.
#print axioms LandauDamping.Limit.latticeFieldConst_nonneg
#print axioms LandauDamping.Limit.latticeFactor_nonneg
#print axioms LandauDamping.Limit.densityWeighted_nonneg
#print axioms LandauDamping.Limit.streamNormA_bareTrace_eq
#print axioms LandauDamping.Limit.sum_norm_bareFieldCoeff_le
#print axioms LandauDamping.Limit.mixedBracket_onLine_le_jbr_mul_latticeBracket
#print axioms LandauDamping.Limit.mixedBracket_onLine_rpow_neg_le_split
#print axioms LandauDamping.Limit.qOrder_le_sigma
#print axioms LandauDamping.Limit.four_le_kappa
#print axioms LandauDamping.Limit.sobolevGevreyWeight_order_shift
#print axioms LandauDamping.Limit.latticeFactorL1_le
#print axioms LandauDamping.Limit.latticeFactorL2_le

-- `Limit/Forcing/Region.lean` -- `eq:P08-regions` and `lem:P08-split-s`: the region-free
-- three-piece pointwise majorant the assembly actually consumes.
#print axioms LandauDamping.Limit.norm_gevreyMul
#print axioms LandauDamping.Limit.gevreyMul_sigma_eq
#print axioms LandauDamping.Limit.mixedBracket_rpow_mul_norm_gevreyMul
#print axioms LandauDamping.Limit.commPieceConst_pos
#print axioms LandauDamping.Limit.commPieceConst_nonneg
#print axioms LandauDamping.Limit.commSymbolBConst_le_commPieceConst
#print axioms LandauDamping.Limit.commSymbolBConst_mul_le_commPieceConst
#print axioms LandauDamping.Limit.nine_le_commPieceConst
#print axioms LandauDamping.Limit.nine_rpow_le_commPieceConst
#print axioms LandauDamping.Limit.norm_commCoeff_symbolB_term_le_three

-- `Limit/Forcing/Pairing.lean` -- `lem:P08-T2`'s `l^1_k` half and the two-factor pairing bounds.
#print axioms LandauDamping.Limit.tsum_lintegral_mul_le_ennMixedL2_mul
#print axioms LandauDamping.Limit.ofReal_abs_re_coeffPairing_le
#print axioms LandauDamping.Limit.enorm_gevreyMul
#print axioms LandauDamping.Limit.ennMixedL2_gevreyMul_sq
#print axioms LandauDamping.Limit.ennL2_latticeBracket_rpow_neg
#print axioms LandauDamping.Limit.l1L2Norm_gevreyMul_zero_le
-- Relocated here from the `Assembly.lean` block at the P22 moment-cancellation Layer A landing,
-- together with the two declarations themselves.
#print axioms LandauDamping.Limit.aestronglyMeasurable_gevreyMul
#print axioms LandauDamping.Limit.aemeasurable_enorm_gevreyMul

-- `Limit/Forcing/Assembly.lean` -- `eq:P08-main` and `eq:P09-pointwise` on the coefficient carrier.
-- `forcingPre_of_solution` is the packet's deliverable: it discharges `GlobalData09.forcingPre`,
-- and a hole under it would mean that discharge rests on nothing.
#print axioms LandauDamping.Limit.Csharp'_nonneg
#print axioms LandauDamping.Limit.Cflat'_nonneg
#print axioms LandauDamping.Limit.ofReal_abs_re_comm_pairing_le
#print axioms LandauDamping.Limit.sum_comm_pairing_symbolB_le
#print axioms LandauDamping.Limit.forcingG
#print axioms LandauDamping.Limit.forcingG_nonneg
#print axioms LandauDamping.Limit.weightedField_eq_gevreyMul
#print axioms LandauDamping.Limit.forcingPre_of_solution

-- P15 Layer E: dissipation passage, the closed finite-moment equation, and the assembled
-- fixed-horizon Gevrey limit.
#print axioms LandauDamping.Limit.EpsilonLimitSetup.limit_Diss_eps_le
#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.limit_closedFiniteMomentEquation
#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.toFiniteMomentGevreyLimitOn

-- P15 Layer E, Stage E′: `eq:unreg-profile` in its literal pointwise `HasDerivAt` form at the
-- zeroth velocity moment.  The chain is the canonical continuous representative, the uniform
-- convergence of the whole right-hand side, the equation at a fixed horizon, the shape check
-- against `UnregProfileSolution.heqn`, the equilibrium sup bound discharged from
-- `EquilibriumClass`, and the two global-horizon restatements.
#print axioms LandauDamping.Limit.EquilibriumClass.norm_f0_zeroMode_le
#print axioms LandauDamping.Limit.EpsilonLimitSetup.tendstoUniformlyOn_limitCoeffRep
#print axioms LandauDamping.Limit.EpsilonLimitSetup.tendstoUniformlyOn_regQuad
#print axioms LandauDamping.Limit.EpsilonLimitSetup.tendstoUniformlyOn_regProfileRhs
#print axioms LandauDamping.Limit.EpsilonLimitSetup.hasDerivAt_limitCoeffRep
#print axioms LandauDamping.Limit.EpsilonLimitSetup.hasDerivAt_limitCoeffRep_heqn_shape
#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep
#print axioms LandauDamping.Limit.GlobalFiniteMomentGevreyLimit.hasDerivAt_limitCoeffRep
#print axioms LandauDamping.Limit.GlobalFiniteMomentGevreyLimit.hasDerivAt_limitCoeffRep_horizonCeil

-- R5: conservation of the total perturbation mass at the coefficient level.  The two facts are
-- audited separately on purpose, because they have different standing: constancy in time at the
-- total mass mode `(k, eta) = (0, 0)` is unconditional, and vanishing is conditional on the
-- coefficient-level mean-zero hypothesis at that single mode.  The third line is the transfer of
-- the vanishing to any `t -> infinity` limit of the conserved quantity.
#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.limitCoeffRep_totalMass_eq_initial
#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.limitCoeffRep_totalMass_eq_zero_of_datum
#print axioms LandauDamping.Limit.GlobalFiniteMomentGevreyLimit.scatteringTotalMass_eq_zero
-- the two global-horizon names are longer than the line limit on their own; `check_axioms.py`
-- matches the name Lean prints, so they cannot be abbreviated or wrapped
section
set_option linter.style.longLine false
#print axioms LandauDamping.Limit.GlobalFiniteMomentGevreyLimit.limitCoeffRep_totalMass_eq_initial_horizonCeil
#print axioms LandauDamping.Limit.GlobalFiniteMomentGevreyLimit.limitCoeffRep_totalMass_eq_zero_horizonCeil
end

-- R3 closeout: `thm:MV`'s equilibrium hypothesis over a SCHWARTZ-CLASS physical `f^0`, the
-- deliverable that closed `MATH-MAIN-equilibrium-public-bridge`.  Four lines, because the entry's
-- trigger has four clauses and each is a separate declaration: the family is BUILT from `f^0` by
-- Fourier transform, its naming equation is PROVED rather than assumed, the four-field datum
-- follows, and the constructor is re-stated over that quantifier.  The fourth line is the
-- `(2pi)^{|alpha|}` reconciliation the same trigger requires in the same commit.
#print axioms LandauDamping.Limit.isVelocityMomentFamily_schwartz
#print axioms LandauDamping.Limit.analyticMomentDatum_of_schwartz
#print axioms LandauDamping.Limit.equilibriumClass_of_schwartz
#print axioms LandauDamping.Limit.analyticMomentFamilyOfSchwartz_eq_fourier_moment

-- R8 Stage 1: the classical physical-space reconstruction `F` and its SEPARATE regularity
-- (`_formalization/r8_classical_reconstruction.blueprint.md`, items 1-3).  Grouped in four
-- blocks.  The first is the joint-weight answer to the blueprint's "check, don't assume" item 1,
-- plus the elementary tail facts it needed at the ANALYTIC endpoint and at the Gevrey order `s`;
-- `hasMixedGevreyDecay_gevreyProfile` is the non-vacuity certificate at every `(lam, s)`.  The
-- second block is the `2pi` convention bridge and the Paley-Wiener implication.  The third is
-- Stage 1b: the GENUINE pointwise Gevrey decay of the landed epsilon-limit representative, which
-- closed `MATH-R8-limitCoeffRep-pointwise-decay` -- the sup embedding run at the real Gevrey
-- parameters `(lam(t), P.s, sigma - d)` rather than at `mu = p = 0`.  The fourth is Checkpoint 1
-- itself, now UNCONDITIONAL at `limitCoeffRep`: `C^infinity` in `v`, continuous in `x`,
-- separately -- joint `C^1_{t,x,v}` is Stage 2 and is deliberately absent.
#print axioms LandauDamping.Limit.summable_exp_neg_mul_latticeNorm
#print axioms LandauDamping.Limit.integrable_pow_norm_mul_exp_neg_mul_jbr
#print axioms LandauDamping.Limit.summable_exp_neg_mul_latticeBracket_rpow
#print axioms LandauDamping.Limit.integrable_pow_norm_mul_exp_neg_mul_jbr_rpow
#print axioms LandauDamping.Limit.HasMixedGevreyDecay.norm_le_split
#print axioms LandauDamping.Limit.hasMixedGevreyDecay_gevreyProfile
#print axioms LandauDamping.Limit.HasMixedGevreyDecay.integrable_fiber
#print axioms LandauDamping.Limit.HasMixedGevreyDecay.summable_fiberMass
#print axioms LandauDamping.Limit.velocitySynthesis_eq_fourier
#print axioms LandauDamping.Limit.contDiff_velocitySynthesis
#print axioms LandauDamping.Limit.HasMixedGevreyDecay.norm_latticeProfile_le
#print axioms LandauDamping.Limit.contDiff_profileReconstruction
#print axioms LandauDamping.Limit.continuous_profileReconstruction_position
#print axioms FieldTrace.s3RegX_weightMul_of_fibre_bounds
#print axioms LandauDamping.Limit.integrable_weightedFibre_of_weightedCoeffSq_ne_top
-- the `EpsilonLimitSetup` names are longer than the line limit on their own; `check_axioms.py`
-- matches the name Lean prints, so they cannot be abbreviated or wrapped
section
set_option linter.style.longLine false
#print axioms LandauDamping.Limit.EpsilonLimitSetup.gevreyWeight_mul_norm_regZeroMoment_le
#print axioms LandauDamping.Limit.EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le
#print axioms LandauDamping.Limit.EpsilonLimitSetup.continuous_limitCoeffRep_freq
#print axioms LandauDamping.Limit.EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep
end
-- the two `EpsilonLimitSetup` names are longer than the line limit on their own; `check_axioms.py`
-- matches the name Lean prints, so they cannot be abbreviated or wrapped
section
set_option linter.style.longLine false
#print axioms LandauDamping.Limit.EpsilonLimitSetup.contDiff_classicalReconstruction_velocity
#print axioms LandauDamping.Limit.EpsilonLimitSetup.continuous_classicalReconstruction_position
end

/-! ## R6 — quantitative positive-radius scattering (`LandauDamping/Limit/WeightedScattering/`)

Four lines. `weighted_scattering` is the bundle-level statement whose rate clause is conditional on
`hdecay`; `xscatNorm_le_decay` is `hdecay` proved; and the two `weighted_scattering_*` theorems are
the packet's headlines — one unconditional at the exponent `λ_∞ − λ₂`, one at `cleanLD.tex`'s
printed `(λ₁−λ₂)/10` under the radius budget `λ₁ + 9λ₂ ≤ 10λ_∞`. All four are conditional on the
`Limit.ScatteringData` bundle, so `scatteringData_zero` above is their inhabitation witness too.

⚠ A clean axiom set here is *not* the claim that the printed rate is unconditional:
`weighted_scattering_rate`'s `hbudget` is an explicit hypothesis, and an explicit hypothesis is
invisible to `#print axioms` by construction. Register entry `MATH-R6-unweighted-decay`. -/

#print axioms LandauDamping.Limit.weighted_scattering
#print axioms LandauDamping.Limit.xscatNorm_le_decay
#print axioms LandauDamping.Limit.weighted_scattering_stretched
#print axioms LandauDamping.Limit.weighted_scattering_rate

/-! ## R8 Stages 3–4 — the physical density, field and everywhere Vlasov equation
(`LandauDamping/Limit/EpsilonLimit/PhysicalPDE/`)

Nine lines. `vlasov_everywhere` is the packet's capstone -- `∂_t F + v·∇_x F + E·∇_v F = 0` at
every point of `(0,T) × 𝕋^d × ℝ^d`, with no hypothesis beyond `EpsilonLimitEquationSetup` --
and `hasFDerivAt_classicalSolution` is the joint differentiability it reads. Below them are the
three facts the capstone rests on that are worth auditing on their own: the shear inversion
(`profileReconstruction_shearDot`, the packet's analysis), the order bridge
(`profileReconstruction_eq_tsum`, which closed `MATH-R8-inversion-order-bridge`), and Fourier
inversion in this repository's velocity convention. The last three are the two convention pins and
the density's continuity.

⚠ A clean axiom set here is **not** the claim that a classical Vlasov solution exists: every one
of these is a theorem *about* a term of `Limit.EpsilonLimitEquationSetup P`, which nothing in the
repository constructs (`MATH-R8-epsilonlimitsetup-inhabitation`), and an uninhabited hypothesis
bundle is invisible to `#print axioms` exactly as an explicit hypothesis is. -/

section
set_option linter.style.longLine false
#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.vlasov_everywhere
#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.hasFDerivAt_classicalSolution
#print axioms LandauDamping.Limit.profileReconstruction_shearDot
#print axioms LandauDamping.Limit.HasMixedGevreyDecay.profileReconstruction_eq_tsum
#print axioms LandauDamping.Limit.integral_velocitySynthesis_mul_conjMode
#print axioms LandauDamping.Limit.physicalField_eq
#print axioms LandauDamping.Limit.texFieldCoeff_neg
#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.continuousOn_physicalDensity
#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.bareTrace_totalMass_eq_initial
end

/-! ## R9 follow-up -- the epsilon-limit class-membership data
(`LandauDamping/Limit/EpsilonLimit/HkmClass/`)

Three lines. `norm_limitMomentRep_gevrey_le` is the packet's estimate -- the joint Gevrey decay
`|a_beta(t,k,eta)| <= C e^{-lam(t)<k,eta>^s}` at EVERY retained moment of the epsilon-limit
family, not only at `beta = 0`. `HasMixedGevreyDecay.weightedCoeffSq_ne_top` is the generic
domination that turns any such bound into the class's finiteness datum at every Sobolev order.
`limitMomentRep_class_data` is the assembly: items (i)-(iv) of
`MATH-R9-limit-class-membership` in one statement.

⚠ A clean axiom set here is **not** the claim that the constructed solution inhabits
`Limit.HkmSolution`. `limitMomentRep_class_data` carries `hareg` as an explicit hypothesis and is
stated on the BUDGETED moment range `m + 1 + q <= floor P.m`, not on `UnregClass`'s own range; and
item (v), the per-moment equation at `alpha != 0`, is not among its conjuncts. All three gaps are
on `MATH-R9-limit-class-membership`. -/

section
set_option linter.style.longLine false
#print axioms LandauDamping.Limit.EpsilonLimitSetup.norm_limitMomentRep_gevrey_le
#print axioms LandauDamping.Limit.HasMixedGevreyDecay.weightedCoeffSq_ne_top
#print axioms LandauDamping.Limit.EpsilonLimitSetup.limitMomentRep_class_data
end

/-! ## R9 follow-up (b4) -- the equilibrium's higher velocity moments, at a Schwartz-class `f0`
(`LandauDamping/Limit/EquilibriumBridge/SchwartzHigherMoments.lean`,
`LandauDamping/Limit/EpsilonLimit/HkmClass/MomentEquationSchwartz.lean`)

Four lines. The first two are the two hypotheses `MATH-R9-equilibrium-higher-moments` recorded --
`hf0bd` (a single sup bound on every retained velocity moment) and `hf0line` (the one-step naming
identity in line form) -- PROVED at R3's constructed equilibrium
`Limit.analyticMomentFamilyOfSchwartz`. The last two are the statements that carried them,
restated with them discharged: item (c)'s per-moment equation and items (b1)/(b2)'s
`Limit.UnregProfileSolutionOn` inhabitation.

⚠ A clean axiom set here is **not** the claim that `Limit.EquilibriumClass` controls higher
moments; it does not, and the general statements in `HkmClass/MomentEquation.lean` still carry
`hf0bd`/`hf0line` for that reason. These four are about the SCHWARTZ equilibrium, which is what
locked semantic decision 10 commits `f0` to and what the public assembly actually builds. Nor is it
the claim that any consumer applies them: none does yet, and the equality
`D.f0 = analyticMomentFamilyOfSchwartz f0` that the last two ask for is proved but not exported by
`Limit.exists_publicVlasovSolution` (`MATH-R9-public-schwartz-equilibrium-export`). -/

section
set_option linter.style.longLine false
#print axioms LandauDamping.Limit.norm_analyticMomentFamilyOfSchwartz_le
#print axioms LandauDamping.Limit.hasDerivAt_analyticMomentFamilyOfSchwartz_line
#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_of_schwartz
#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.unregProfileSolutionOn_limit_of_schwartz
end

/-! ## R10 — the global coefficient carrier and the public global solution

Six declarations, the spine of the R10 global/public assembly packet.

`Limit.exists_globalEquationFamily_of_classes` builds one coefficient carrier whose integer
horizons all arise from a single regularized scale family, so cross-horizon agreement of the
limiting representatives (`Limit.GlobalEquationFamily.limitMomentRep_eq_horizon`) is a theorem
rather than the assumption `GlobalEpsilonLimitSetup.compatible`.
`Limit.GlobalEquationFamily.hasDerivAt_globalCoeff` is the pointwise zeroth-moment profile
equation at ONE global representative, which is what
`MATH-P15E-global-pointwise-representative` asks for.
`Limit.GlobalEquationFamily.globalClassicalSolution_zero` and `_vlasov` are `thm:MV`'s initial
trace and its everywhere physical Vlasov equation, the latter at **every** positive time with no
horizon binder, and `Limit.exists_publicGlobalVlasovSolution` is those two at `thm:MV`'s own
binders.  `Limit.GlobalEquationFamily.hasDerivAt_globalTrace` is `lem:P15-continuity` at the same
carrier.

⚠ A clean axiom set here was **not** the claim that all four clauses of `thm:MV` hold of one `F`.
**As of 2026-09-11 it is**: `Limit.thm_MV_public_global` (R11 Part C) conjoins the existence,
uniqueness, field-damping and scattering clauses about one `Limit.GlobalEquationFamily`, at
`Limit.exists_publicGlobalVlasovSolution`'s binder list and under its single antecedent, and it is
audited below. `MATH-R10-global-public-clause-count`, `MATH-R10-global-scatteringdata`,
`MATH-R6-scatteringdata-unconstructed` and `MATH-R10-comparator-carrier-gap` are closed.
The R11 audit (2026-09-11) found the scattering clause **vacuous as first landed** -- `gevL2Norm`
reads `ENNReal.toReal`'s junk value `0` at an infinite Gevrey functional, so the display held of
an arbitrary `L^2` profile -- and it is now pinned by
`Limit.weighted_scattering_rate_pinned` / `Limit.public_scattering_rate_at`; clause 2 gained the
physical-solution transfer
`Limit.GlobalEquationFamily.globalClassicalSolution_eq_of_ae_eq`; and `K_F`, `eps_*` and the
scattering constant moved **before** the datum quantifier, which is `thm:MV`'s own order.
A clean axiom set is still not the claim that the theorem is *unconditional*: its disclosed
narrowings are on its own module page, and the standing ones -- the class residual inside the
existential, `MATH-R9-limit-class-membership` under the uniqueness implication, the
coefficient-datum boundary -- are unchanged. -/

section
set_option linter.style.longLine false
#print axioms LandauDamping.Limit.exists_localScaleEpsilonLimitSetup_of_classes
#print axioms LandauDamping.Limit.exists_globalEquationFamily_of_classes
#print axioms LandauDamping.Limit.exists_globalEquationFamily_of_residual
#print axioms LandauDamping.Limit.GlobalEquationFamily.globalDuhamelIncrement
#print axioms LandauDamping.Limit.GlobalEquationFamily.limitMomentRep_eq_horizon
#print axioms LandauDamping.Limit.GlobalEquationFamily.hasDerivAt_globalCoeff
#print axioms LandauDamping.Limit.GlobalEquationFamily.globalClassicalSolution_zero
#print axioms LandauDamping.Limit.GlobalEquationFamily.globalClassicalSolution_vlasov
#print axioms LandauDamping.Limit.GlobalEquationFamily.globalClassicalSolution_eq_of_ae_eq
#print axioms LandauDamping.Limit.GlobalEquationFamily.hasDerivAt_globalTrace
#print axioms LandauDamping.Limit.exists_publicGlobalVlasovSolution
#print axioms LandauDamping.Limit.exists_publicGlobalVlasovSolution_physicalEquilibrium
#print axioms LandauDamping.Limit.equilibriumSummand_velocityDilate
#print axioms LandauDamping.Limit.profileReconstruction_analyticMomentFamilyOfSchwartz
#print axioms LandauDamping.Limit.fourier_velocityDilate_eq_velocityAnalysis
#print axioms LandauDamping.Limit.velocityDilate_surjective
#print axioms LandauDamping.Limit.GlobalEquationFamily.gevreyFieldDamping_global
#print axioms LandauDamping.Limit.GlobalEquationFamily.unique_against_unregClass_global
#print axioms LandauDamping.Limit.GlobalEquationFamily.globalScatteringData
#print axioms LandauDamping.Limit.weighted_scattering_rate_pinned
#print axioms LandauDamping.Limit.public_scattering_rate_at
#print axioms LandauDamping.Limit.thm_MV_public_global
end

/-! ## R10 Layer D — `eq:unreg-profile` at a physical competitor

Added 2026-09-12 at the Layer D close, because the audit of that packet observed that **no
declaration of `LandauDamping/Physical/` was reachable from this file**, so `check_axioms.py`'s
green said nothing about any of it.  A diagnostic that nothing reads is not a gate
(`AGENTS.md`), and neither is a gate that never looks at the declarations in question.

The five headline results of Layer D: the equation itself, the naming identity, the Hermitian
symmetry, the integral representation the equation rests on, and the domination-free
differentiation lemma that representation rests on. -/

section
set_option linter.style.longLine false
#print axioms LandauDamping.Limit.PhysicalCompetitor.hasDerivAt_physCompetitorFamily
#print axioms LandauDamping.Limit.isVelocityMomentFamilyOn_physCompetitorFamily
#print axioms LandauDamping.Limit.PhysicalCompetitor.physCompetitorFamily_conj
#print axioms LandauDamping.Limit.PhysicalCompetitor.physCompetitorFamily_sub_eq_intervalIntegral
#print axioms LandauDamping.integral_sub_integral_eq_intervalIntegral
end

/-! ## R10 Layers C and E -- the size fields and the class membership

Added 2026-09-12 at the Layer E landing, for the same reason the Layer D block above was added:
a gate that never looks at the declarations in question is not a gate.  The twelve headline
results are the mixed Plancherel bridge and its Parseval identity, the general-order velocity
commutator and the `L^1` bound it buys, the weighted coefficient square that the size fields run
on, the `S3RegX` field, the `htime` field, item 19.32 itself, and the three that discharge item
19.9 from the physical class. -/

section
set_option linter.style.longLine false
#print axioms LandauDamping.Limit.physCoeff_dilate_ae_eq_coeffFieldOf
#print axioms LandauDamping.Limit.mixedCoeffSquare_physCoeff
#print axioms LandauDamping.Limit.norm_mul_iteratedFDeriv_le_of_linear
#print axioms LandauDamping.Limit.exists_bound_integral_norm_iteratedFDeriv_physMoment
#print axioms LandauDamping.Limit.weightedCoeffSq_physCoeff_le
#print axioms LandauDamping.Limit.weightedCoeffSq_physMomentCoeff_le
#print axioms LandauDamping.Limit.s3RegX_physCompetitorFamily
#print axioms LandauDamping.Limit.PhysicalCompetitor.continuousOn_physCompetitorFamily_time
#print axioms LandauDamping.Limit.exists_unregClassOn_of_physicalCompetitor
#print axioms LandauDamping.Limit.exists_fibreDominating_of_memPhysHkEll
#print axioms LandauDamping.Limit.integrable_velocityAnalysis_of_stepHyp
#print axioms LandauDamping.Limit.ae_profileReconstruction_physCoeff_of_floors
end

/-! ## R10 Layer E -- textbook uniqueness

The packet's headline and the four results it rests on: the a.e.-to-everywhere upgrade in the
position, item 20.3's physical initial-datum bridge, item 20.4's internal comparison, and item
20.5's public statement. -/

section
set_option linter.style.longLine false
#print axioms LandauDamping.Limit.eq_of_ae_boxMeasure_of_continuous_of_periodic
#print axioms LandauDamping.Limit.PhysicalCompetitor.initial_coefficients_eq_of_physical_eq
#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.classicalSolution_eq_of_physicalCompetitor
#print axioms LandauDamping.Limit.exists_physicalVlasovSolution_unique
end

/-! ## The datum bridge -- a literal physical `h_in` into the admissibility classes

The engine, the two envelopes, the three classes the trigger of
`MATH-R10-datum-physical-bridge` names, and the public headline at a literal perturbation. -/

section
set_option linter.style.longLine false
#print axioms LandauDamping.Limit.weightedSup_le_of_fibre_data
#print axioms LandauDamping.Limit.PhysicalInitialDatum.gevBound
#print axioms LandauDamping.Limit.PhysicalInitialDatum.envBound
#print axioms LandauDamping.Limit.momentData_of_physical
#print axioms LandauDamping.Limit.gevData_of_physical
#print axioms LandauDamping.Limit.initialClassAt_datumRadius_of_physical
#print axioms LandauDamping.Limit.physicalInitialDatum_zero
#print axioms LandauDamping.Limit.thm_MV_public_global_physical
#print axioms LandauDamping.Limit.profileReconstruction_physCompetitorFamily_zero_eq
#print axioms LandauDamping.Limit.exists_publicGlobalVlasovSolution_physical
#print axioms LandauDamping.Limit.memPhysSchwartz_velocityProfile
#print axioms LandauDamping.Limit.physicalInitialDatum_gaussian
#print axioms LandauDamping.Limit.exists_nondegenerate_physicalInitialDatum
end

/-! R12 Packets A and B. -/
section
set_option linter.style.longLine false
#print axioms LandauDamping.gevreyNormSharpAt_nonneg
#print axioms LandauDamping.sharpAbsorbConst_pos
#print axioms LandauDamping.sharpWeightAt_le_sourceWeight
#print axioms LandauDamping.sharpEnergyAt_le_sourceEnergy
#print axioms LandauDamping.sharpNormAt_le_sourceNorm
#print axioms LandauDamping.gevreyNormB_zero_le_sharpAt_of_lam_zero_le
#print axioms LandauDamping.gevreyNormB_zero_le_sharpAt
#print axioms LandauDamping.sourceThreshold_pos
#print axioms LandauDamping.smallDataAt_lam1_iff
#print axioms LandauDamping.smallDataAt_of_smallData
#print axioms LandauDamping.smallDataAt_of_sourceBudget
#print axioms LandauDamping.SourceSmallData.to_smallDataAt
#print axioms LandauDamping.Ener_eps_zero_le_at
#print axioms LandauDamping.initial_bounds_at
#print axioms LandauDamping.Limit.completionMomentOrder_pos
#print axioms LandauDamping.Limit.oldMomentBound_of_completion
#print axioms LandauDamping.Limit.completionMomentBudget
#print axioms LandauDamping.Limit.completionScatteringRange
#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.continuousOn_limitCoeffRep_prod_closed
#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.continuousOn_bareTrace_closed
#print axioms LandauDamping.Limit.GlobalEquationFamily.continuousOn_globalTrace
#print axioms LandauDamping.Limit.EpsilonLimitSetup.continuousOn_limitMomentRep_prod_closed
#print axioms LandauDamping.Limit.EpsilonLimitSetup.continuousOn_limitMomentTrace_closed
#print axioms LandauDamping.Limit.GlobalEquationFamily.hasDerivWithinAt_globalTrace_zero
#print axioms LandauDamping.Limit.GlobalEquationFamily.hasDerivWithinAt_scatCoeff_trace_zero
#print axioms LandauDamping.Limit.GlobalEquationFamily.continuousOn_fieldDampingPartialSum
#print axioms LandauDamping.Limit.GlobalEquationFamily.fieldDamping_everywhere_of_ae
#print axioms LandauDamping.Limit.GlobalEquationFamily.damping_of_scatteringData
end

/-! ## R12 Packets C and D — finite-source construction

The independent source datum, the concrete Gaussian approximation, the varying-datum compactness
constructor, and the public finite-source headline.  The final trace lines verify that the global
carrier begins at the prescribed retained source and inherits its zero-mass mode.
-/

section
set_option linter.style.longLine false
#print axioms LandauDamping.Limit.KEnerAt_mono_Cstar
#print axioms LandauDamping.Limit.epsStarAt_antitone_Cstar
#print axioms LandauDamping.Limit.regUniformConst_analyticMomentFamilyOfSchwartz_le
#print axioms LandauDamping.Limit.exists_uniform_fieldCoeff_bound_of_classes_bounded_background
#print axioms LandauDamping.Limit.exists_regClassFamily_uniform_of_approximation_bounded_background
#print axioms LandauDamping.Limit.SourceConstruction.classConst_le_analyticBound
#print axioms LandauDamping.Limit.exists_globalEquationFamily_of_varyingDatum
#print axioms LandauDamping.Limit.exists_sourceConstruction
#print axioms LandauDamping.Limit.SourceConstruction.vlasov
#print axioms LandauDamping.Limit.exists_sourceConstruction_public
#print axioms LandauDamping.Limit.SourceConstruction.globalClassicalSolution_zero_source
#print axioms LandauDamping.Limit.SourceConstruction.globalClassicalSolution_zero_velocityDilate_source
#print axioms LandauDamping.Limit.SourceConstruction.bareTrace_globalCoeff_zero_of_sourceTotalMass
#print axioms LandauDamping.IndepMV.SourceDatum.eq_zero_of_sourceDatumSize_eq_zero
#print axioms LandauDamping.IndepMV.FiniteGevreyCoeff.integrable_poly_mul
#print axioms LandauDamping.IndepMV.contDiff_synth_of_finiteGevreyCoeff
#print axioms LandauDamping.IndepMV.scatteringProfile_smooth
#print axioms LandauDamping.IndepMV.ContinuousPhysicalHkEllOn.norm_continuous
#print axioms LandauDamping.IndepMV.IsPhysicalCompetitor.norm_continuous
#print axioms LandauDamping.IndepMV.memPhysicalHkEll_iff
#print axioms LandauDamping.IndepMV.physicalHkEllNorm_eq_physHkEllNorm
#print axioms LandauDamping.IndepMV.PhysicalHkEllTrajectory.limit_mem_class
#print axioms LandauDamping.IndepMV.PhysicalHkEllTrajectory.limit_norm_continuous
#print axioms LandauDamping.IndepMV.FiniteGevreyCoeff.memLp_of_isMixedSynthesis
#print axioms LandauDamping.Limit.velocitySynthesis_moment_of_S3RegX
#print axioms LandauDamping.Limit.profileReconstruction_moment_of_S3RegX
#print axioms LandauDamping.Limit.integrable_of_sobolevMulCoeff_memLp
#print axioms LandauDamping.Limit.norm_profileReconstruction_le_coeffL1
#print axioms LandauDamping.Limit.EpsilonLimitSetup.regMoment_profileReconstruction_sub_tendsto_zero
#print axioms LandauDamping.Limit.HasMixedGevreyDecay.memLp_two_fiber
#print axioms LandauDamping.Limit.velocitySynthesis_injective_of_integrable_memLp
#print axioms LandauDamping.Limit.boxCoeff_profileReconstruction
#print axioms LandauDamping.Limit.profileReconstruction_injective
#print axioms LandauDamping.IndepMV.isMixedSynthesis_iff_profileReconstruction
#print axioms LandauDamping.IndepMV.hasZeroTotalMass_iff_zero_coeff
#print axioms LandauDamping.Limit.SourceConstruction.profileReconstruction_moment_global
#print axioms LandauDamping.Limit.SourceConstruction.profileReconstruction_moment_scatCoeff
#print axioms LandauDamping.Limit.SourceConstruction.eventually_padded_enerFun_le_sourceBudget
#print axioms LandauDamping.Limit.SourceConstruction.padded_enerFun_le_classConst
#print axioms LandauDamping.Limit.SourceConstruction.globalScatteringData
#print axioms LandauDamping.Limit.SourceConstruction.fieldDamping_everywhere_sourceBudget
#print axioms LandauDamping.Limit.SourceConstruction.weighted_scattering_rate
#print axioms LandauDamping.Limit.scatteringProfileReconstruction_moment
#print axioms LandauDamping.IndepMV.FiniteGevreyCoeff.of_norm_le_poly_mul
#print axioms LandauDamping.IndepMV.memPhysicalHkEll_synth_of_momentSynthesisOn
#print axioms LandauDamping.IndepMV.IsPhysicalCompetitor.toLimit
#print axioms LandauDamping.Limit.SourceConstruction.weighted_scattering_rate_with_physical_moments
#print axioms LandauDamping.Limit.thm_MV_public_global_physical_literalEquilibrium
#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.continuousOn_physicalField_closed
#print axioms LandauDamping.IndepMV.tendsto_toReal_eLpNorm_synthesis_of_tendsto_gevrey
end

#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.unique_against_unregClassOn_subhorizon

#print axioms LandauDamping.Limit.EpsilonLimitEquationSetup.classicalSolution_eq_of_physicalCompetitor_subhorizon

#print axioms LandauDamping.Limit.SourceConstruction.eq_of_physicalCompetitor

#print axioms LandauDamping.IndepMV.isPhysicalCompetitor_stationary

#print axioms LandauDamping.Limit.SourceConstruction.mvConclusion_zero
#print axioms LandauDamping.Limit.SourceConstruction.fieldGevNormVec_le_sourceBudget
#print axioms LandauDamping.Limit.SourceConstruction.weighted_scattering_rate_with_source_profile
#print axioms LandauDamping.Limit.SourceConstruction.transportProfile_momentSynthesis
#print axioms LandauDamping.Limit.SourceConstruction.mvConclusion_positive
#print axioms LandauDamping.Limit.thm_MV_public_implies_independent
#print axioms LandauDamping.IndepMV.sourceDatumSize_const_mul_real
#print axioms LandauDamping.Limit.exists_nonzero_data_mvConclusion
