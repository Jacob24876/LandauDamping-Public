-- The shared analysis foundation. Domain modules below build on this.
import AnalysisBase

-- Phase 4 Stage 2 -- the echo cluster, in dependency order.
import LandauDamping.Parameters
-- `Gevrey.Bracket` carries the `jbr`-only inequalities (P03 infra A1/A3b and the two scalar
-- radius-profile engines); `Gevrey.Radius` imports it and adds the `lam` calculus.
import LandauDamping.Gevrey.Bracket
import LandauDamping.Gevrey.Radius
import LandauDamping.Gevrey.Symbols
import LandauDamping.Base.SchurTest
-- The echo chain: `LandauDamping.Echo` is the thin re-export shell over
-- `LandauDamping/Echo/{Defs, ExponentAlgebra, ScalarEcho, ResonantCore, Row,
-- ColumnSetup, GainDecay, WindowIntegral, ColumnResonant, ColumnWindowSplit}`
-- and carries the capstone `echo_schur_bounds`.
import LandauDamping.Echo

-- Phase 4 Stage 3 -- Volterra / density transfer, in chain order.
-- Two quarantined `Base/` modules come first, both D1 promotion candidates for
-- `AnalysisBase`: `OneDimBracketIntegral` (the one on-line bracket-integral adapter, for
-- `AnalysisBase.FunctionSpaces.OneDimIntegralEstimates`) and `CountableMinkowskiL2` (the
-- countable `L²` triangle inequality for `eLpNorm`, absent from Mathlib). Then the
-- `Volterra/DensityDecayTransfer/` chain, which is linear -- each module imports the previous.
import LandauDamping.Base.OneDimBracketIntegral
import LandauDamping.Base.CountableMinkowskiL2
import LandauDamping.Volterra.DensityDecayTransfer.Basic
import LandauDamping.Volterra.DensityDecayTransfer.KernelNorms
import LandauDamping.Volterra.DensityDecayTransfer.VolterraOperator
import LandauDamping.Volterra.DensityDecayTransfer.NeumannSeries
import LandauDamping.Volterra.DensityDecayTransfer.DecayTransfer
import LandauDamping.Volterra.DensityDecayTransfer.SummaryExport
-- `LandauDamping.Volterra.DensityDecayTransfer` is the thin re-export shell over the six
-- submodules above; it declares nothing itself.
import LandauDamping.Volterra.DensityDecayTransfer
-- Then the Gaussian cluster, which instantiates that abstract chain at the concrete model VP
-- kernel `K_VP`. Also linear: `GaussianKernel` -> `GaussianMain` -> `GaussianSummation`.
import LandauDamping.Volterra.GaussianKernel
import LandauDamping.Volterra.GaussianMain
import LandauDamping.Volterra.GaussianSummation
-- Uniqueness closes debt D-1: inside the smallness window there is only one profile-finite
-- solution, so the capstones transfer from the constructed Neumann sum to an arbitrary solution.
-- New content, not a port -- no TestProject source states it.
import LandauDamping.Volterra.Uniqueness

-- Phase 4 Stage 4 -- Gevrey / bootstrap quantities. The quarantined `Base/` modules come
-- first (decision D1). `MultiIndex` is a promotion candidate for `AnalysisBase` -- purely
-- combinatorial, no LD-specific object. `FieldTrace/Defs` is **not**: it is the ε-regularizer
-- definition chain (D2/D4/D5/D6/D8), irreducibly Vlasov-Poisson-specific, and stays here.
import LandauDamping.Base.MultiIndex
import LandauDamping.Base.FieldTrace.Defs
-- Then the concrete D3 bootstrap-quantity layer and its initial-time bounds. Linear:
-- `BootstrapQuantities` -> `InitialBounds`.
import LandauDamping.Gevrey.BootstrapQuantities
import LandauDamping.Gevrey.InitialBounds
-- Then the commutator cluster, the four-way split of the 960-line source. Linear:
-- `Symbol` -> `Core` -> (slice 4: `FieldComparison` -> `FieldBridge`).
import LandauDamping.Gevrey.Commutator.Symbol
import LandauDamping.Gevrey.Commutator.Core
import LandauDamping.Gevrey.Commutator.FieldComparison
import LandauDamping.Gevrey.Commutator.FieldBridge
-- `LandauDamping.Gevrey.Commutator` is the thin re-export shell over the four submodules
-- above; it declares nothing itself.
import LandauDamping.Gevrey.Commutator

-- Phase 4 Stage 5 -- the `FieldTrace` layer. Slice 1 completes the `Defs` remainder, split
-- along the D1 **promotion verdict**: `Base/CoordSobolev` is domain-agnostic coordinate
-- calculus plus the three D11 Sobolev/sup norms, a promotion candidate batched with
-- `MultiIndex` and `CountableMinkowskiL2`; `Base/FieldTrace/Field` is the D8/D9 field and
-- pullback over a **minimal pointwise Fourier synthesis**, which is deliberately *not*
-- promotable -- the base's synthesis is an L2 isometry returning an a.e.-class and cannot
-- carry the packet's pointwise sup-norm bounds. The orthogonality/Plancherel half of the
-- source's Fourier layer (548 lines) is refused, per the staging plan.
import LandauDamping.Base.CoordSobolev
import LandauDamping.Base.FieldTrace.Field
-- Slice 2 opens the `FiberSobolev` chain, which is linear. `Plancherel` is the `M006` entry
-- point: it re-points the packet's mixed Plancherel identity at the base's hypothesis-free
-- `weightedFourierSq_one` (constant 1), which closes `eq:P00A-mixed-plancherel`.
-- `BracketWeight` is `M007.a`/`M007.b` -- the Japanese-bracket finiteness factor (base's
-- `C_trace`) and Plancherel-for-derivatives on `EuclideanSpace`.
import LandauDamping.Base.FieldTrace.FiberSobolev.Plancherel
import LandauDamping.Base.FieldTrace.FiberSobolev.BracketWeight
-- Slice 3 finishes `M007` with the S3 Sobolev sup-embedding `W^{q,2} -> C^0_b`, `q > d/2`.
-- `WeightSplit` is `M007.c`/`M007.d` (the Japanese-bracket aggregate and the Cauchy-Schwarz
-- L1 control -- where `d < 2q` first enters); `SupEmbedding` is `M007.e`/`M007.f`/`M007.g`
-- and carries the `X d` / `EuclideanSpace` seam, which reduces to one chain rule through
-- `PiLp.continuousLinearEquiv` plus two inductions.
import LandauDamping.Base.FieldTrace.FiberSobolev.WeightSplit
import LandauDamping.Base.FieldTrace.FiberSobolev.SupEmbedding
-- Slice 4 opens `M008`, the regularized fibre. `SymbolBound` is `M008.a` (the D3 bracket
-- factorization and `S_eps a k` in L1 cap L2, carrying the Gaussian lattice factor);
-- `GaussianKernelBounds` is `M008.b` (the convolution kernel's coordinate-product structure,
-- and integrability of every iterated derivative); `YoungConvolution` is `M008.c`
-- (`L1 * L2 -> L2` on `X d`, which is what puts `J_eps h_k` in L2).
-- Note `GaussianKernelBounds` works on the sup-normed `X d`, not `EuclideanSpace`: the
-- coordinate product needs the literal `Pi` structure, so the velocity re-typing is handled
-- by pullback through the slice-3 `M007.g` bridge rather than by re-deriving on `E`.
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolBound
import LandauDamping.Base.FieldTrace.FiberSobolev.GaussianKernelBounds
import LandauDamping.Base.FieldTrace.FiberSobolev.YoungConvolution
-- Slice 5 is `M008.d`, split on the source's own chunk boundary. `KernelBounds` is chunk A:
-- every iterated Frechet derivative of the Gaussian kernel is globally bounded, which is what
-- REPLACES compact support. `ConvSmoothness` is chunk B plus P3: convolution with such a kernel
-- is C-infinity and the derivative falls on the kernel, reconciled with the packet's coordinate
-- fold. The deliverables are stated for the pulled-back fibre, since `Jeps` convolves on
-- `EuclideanSpace` while `convKernel` lives on `X n`.
import LandauDamping.Base.FieldTrace.FiberSobolev.KernelBounds
import LandauDamping.Base.FieldTrace.FiberSobolev.ConvSmoothness
-- `SymbolDeriv/` is the eta-derivative chain of the regularizer symbol `sigma_eps`, relocated
-- here from `Gevrey/Nonlinear/` on 2026-08-10 (`PROM-P08-sigmaderiv`, and the P08 source's own
-- flag F4): the statements are about `FieldTrace.sepsSymbol`, which this layer owns, and the
-- packet merely consumes them. `Hermite` builds `H_beta` and the constants `kappa_beta`;
-- `GaussianDeriv` proves `d^beta e^{-|y|^2} = (-1)^{|beta|} H_beta e^{-|y|^2}`;
-- `SymbolConstants` is `mu_n` and `Sigma^{(n)}`; `SigmaDeriv` is `lem:P08-sigma-deriv` itself,
-- the eps-UNIFORM bracket gain `|d^beta_eta sigma_eps| <= Sigma^{(|beta|)} <k,eta>^{-|beta|}`
-- that the P04 `O(eps)` commutator bound cannot substitute for. Two namespaces, `Hermite` and
-- `GaussianSymbol`, neither of them `FieldTrace`: none of these objects is field-trace-specific.
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.Hermite
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.GaussianDeriv
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.SymbolConstants
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.SigmaDeriv
-- P11 slice 3: the repaired fibre `Theta_eps * L2`. Everything the flat regularizer needs is
-- paid for by Cauchy-Schwarz -- `norm_Jeps_le` (`lem:P11-field-bound-flat`), the L1 integrand,
-- and the continuity that keeps debt D-2 closed after the S3Reg route was retired.
import LandauDamping.Base.FieldTrace.FiberSobolev.HeatConv
-- Slice 6 was `M008.e`/`M008.f`: the per-derivative L2 bound (S2) and the `S3RegX` regularity
-- bundle. Both were RETIRED by the P11 slice-3 repair (two false, three consumerless); what
-- remains here is the fibre continuity that CLOSES debt D-2, re-proved through `HeatConv`.
import LandauDamping.Base.FieldTrace.FiberSobolev.FiberBounds
-- Slice 6b: `M008.g` aggregates the per-derivative bounds into the W^{q,2} norm of the
-- fibre, in the HONEST single-Gaussian form -- the constant is then explicitly uniform in
-- k, which is what the M010 lattice sum needs. `M013` is the data-side linearity, whose
-- content is the integral split (a Bochner integral of a non-integrable function is 0, so
-- linearity is an analytic fact, not a formal one -- second occurrence in Phase 4).
import LandauDamping.Base.FieldTrace.FiberSobolev.Wq2Aggregate
-- Slice 6c closes M008/M009 with the two labelled deliverables: `M008.h` absorbs the
-- decorative (1+|k|)^{-q} factor into the Gaussian by HALVING its rate (so the two-factor
-- form is strictly weaker than M008.g's), and `M009` evaluates the pointwise sup-embedding
-- at eta = k*t to bound the density trace -- uniform in t, which costs nothing precisely
-- because slice 3's embedding is pointwise rather than an L-infinity estimate.
import LandauDamping.Base.FieldTrace.FiberSobolev.DensityTraceBound
-- Slice 7 opens `FieldBound`. `LatticeSummability` is the one analytic fact the whole field
-- chain rests on (L4): a polynomial weight times a Gaussian is summable over the punctured
-- lattice. `ModeDerivatives` is everything about a SINGLE Fourier mode -- two closed forms
-- and two uniform-in-x bounds, the coordinate one and the Frechet one, which differ by a
-- factor sqrt(d) per order because X d carries the SUP norm. `ModeBounds` multiplies the
-- three per-mode inputs (|k_j|, the kernel decay assumption, slice 6c's density-trace
-- bound) into one coefficient bound, and records that its k-majorant stays summable after
-- any number of derivatives -- the hypothesis slice 8's termwise differentiation needs.
import LandauDamping.Base.FieldTrace.FieldBound.LatticeSummability
import LandauDamping.Base.FieldTrace.FieldBound.ModeDerivatives
import LandauDamping.Base.FieldTrace.FieldBound.ModeBounds
-- Slice 8 closes `FieldBound` with the stage deliverable. `Termwise` licenses differentiating
-- the field's Fourier series term by term, in the two shapes the assembly needs: Mathlib's
-- contDiff_tsum for smoothness, and an induction along the coordinate-derivative fold for the
-- VALUE of each derivative -- the latter running on a summability CLASS (summable against every
-- polynomial weight) rather than one summability statement, because each axis step multiplies
-- the coefficients by (i k_j)^beta_j and the hypothesis has to survive that. `Assembly` proves
-- `field_WNinf_bound` (prop:P00A-field-WNinf-x): a continuous linear map commutes with the
-- iterated coordinate derivative, which reduces the vector field to its components; then the
-- termwise identity, the per-mode bound and the summable majorant give a k-sum independent of
-- the data, so ||h||_{L^2} factors out and max over |beta| <= N becomes a finite sum. Also
-- M013 linearity and the M006/M007 periodic H^N_x density Sobolev norm.
import LandauDamping.Base.FieldTrace.FieldBound.Termwise
import LandauDamping.Base.FieldTrace.FieldBound.Assembly
-- Slice 9 is the phase-space layer, and both of its deliverables are free consequences of the
-- single exact identity in `ChainRule`: for C^inf data, d_z^alpha d_v^beta [Phi(z + t v)] =
-- t^{|beta|} (d_x^{alpha+beta} Phi)(z + t v), with no error term. Getting there needs Clairaut
-- (coordinate derivatives commute for smooth functions, via IsSymmSndFDerivAt), the multi-index
-- additivity d^{alpha+beta} = d^alpha d^beta that Clairaut licenses, and the translation and
-- scaling precomposition chain rules -- the scaling one being where each factor of t comes from.
-- `Bounds` then reads the phase-space W^{N,inf}_{z,v} norm off slice 8's W^{N,inf}_x norm at the
-- single point z + t.v (so the "sup over unbounded v reduces to sup over the torus" step is a
-- projection out of an iSup, not a periodicity argument), absorbs t^{|beta|} <= (max 1 T)^N into
-- the constant, and gets the divergence-free identity 𝒣_t . 𝓕 = 0 and the Lipschitz difference
-- bound with the SAME constant.
import LandauDamping.Base.FieldTrace.PullbackField.ChainRule
import LandauDamping.Base.FieldTrace.PullbackField.Bounds
-- Slice 10 closes the stage. `LandauDamping.Base.FieldTrace` is the thin re-export shell over the
-- twenty-one submodules above; it declares nothing itself, and one import suffices because the
-- layer's import graph has `PullbackField/Bounds` as its unique sink. `Base/CoordSobolev` stays
-- listed separately: it is the promotion candidate and deliberately sits outside the directory.
import LandauDamping.Base.FieldTrace

-- Phase 4 Stage 7 -- the regularized-VP continuation layer. Slice 1 is the `X_*` carrier,
-- and it is deliberately the only part of the stage that depends on nothing but `Mathlib`
-- (plus `Base/MultiIndex`, onto which the source's local copy of the multi-index set is
-- re-pointed). `Carrier/Weight` is the polynomial velocity weight `P_M` and the weighted
-- base measure `mu_M` on the mixed phase space `ZV d = UnitAddTorus x EuclideanSpace`;
-- `Carrier/Graph` is the carrier `Xast d M = L^2(mu_M)` with its Hilbert-space instances
-- (prop:P00B-Xast-Hilbert), the graph operators `A_alpha`, and the two identities that
-- certify the carrier as a realization of `X_*`. The carrier is the weighted-L^2
-- g-parametrization: the element plays the role of `g = m(D)h`, so the Gevrey multiplier
-- is absorbed into carrier coordinates and NO Fourier multiplier is built in this stage.
-- Building it is Stage 7.5 (register entry `DEC-7`); until then the physical recovery is
-- a bundled continuous-linear field, which is sign-off decision Q1-C.
import LandauDamping.RegularizedVP.Carrier.Weight
import LandauDamping.RegularizedVP.Carrier.Graph
-- Slice 2 is the bridge to the physical space `H_phys d = L^2(volume)`, and L1
-- (lem:P00B-base-domination) stated over an abstract physical recovery
-- `physRep : Xast d M ->L[C] H_phys d`. Slice 3 turns that into a bundle field; here it is
-- a plain argument, so the bridge does not wait for the bundle. Bundling it as a CLM makes
-- the lemma's final clause -- operator norm at most 1 -- statable at all, which the source's
-- unbundled `physicalOf` cannot express.
import LandauDamping.RegularizedVP.CarrierBridge
-- Slice 3 is the vector field and the hypothesis bundle. `Field` carries D7
-- (eq:P00B-NL-def) and `ass:P00B-imported-estimates` -- A1-A4, the additive B1-B4 operator
-- enrichment, and the two Q1-C recovery fields. Everything from here on is stated
-- CONDITIONALLY on a bundle `E`, and Stage 7 never instantiates one, so every Stage-7
-- headline is bundle-conditional by design. `LocalLipschitz` is L5. Note the field space
-- `W^{N,inf}` is ABSTRACT here -- neither module imports `Base/FieldTrace`, contrary to the
-- blueprint's description of slice 3; the field-trace layer first enters in slice 5.
import LandauDamping.RegularizedVP.Field
import LandauDamping.RegularizedVP.LocalLipschitz
-- Slice 4 is L6, the Picard-Lindelof layer, and it is a PURE RE-POINT onto the base:
-- `AnalysisBase.FunctionalAnalysis.AbstractODE.BanachContinuation` is byte-identical to the
-- migration source's own copy (verified by diff, both repos on Mathlib 5e932f97dd), so only
-- the import prefix changes. This is also where slice 1's `CompleteSpace (Xast d M)` is
-- USED rather than merely proved -- Mathlib's Picard machinery requires it, which is exactly
-- the role prop:P00B-Xast-Hilbert plays in the paper's own proof. The crux is
-- `regularizedVP_solution_confined`: a-priori confinement of ANY solution by a first-exit
-- bootstrap, which is what makes the uniqueness clause unconstrained.
import LandauDamping.RegularizedVP.LocalExistence
-- Slice 5 is L8 and L4/L9/L10, and it is where BOTH hypotheses the Q1-C trade bought get
-- discharged. `SkewCancellation` is the exact vanishing of the quadratic pairing -- packet-grade
-- D, so it inherits four gates (`ShiftedDivIBP`, `VDecayFlux`, `ZPeriodicLift`,
-- `LiftL2Transport`) rather than obligations, and three of its hypotheses are formally unused
-- because the IBP gate already assumes their consequence. This is also the FIRST Stage-7 module
-- to touch the field-trace layer, via `Base/CoordSobolev`'s shifted derivatives.
-- `EnergyEstimates` carries L9/L10 plus three declarations that are NOT in the source:
-- `physRep_hasDerivAt` discharges `hGderiv` (a CLM composed with a differentiable curve --
-- content the source's unbundled `physicalOf` could not even state), and
-- `regularizedVP_Xast_diffineq_linear_of_solution` discharges `hL2ceil` from L9. The latter is
-- a FIDELITY fix, not a convenience: the paper introduces eq:P00B-Xast-linear-ode by "inserting
-- the finite-interval L2 bound", so assuming the ceiling was weaker than the paper.
import LandauDamping.RegularizedVP.SkewCancellation
import LandauDamping.RegularizedVP.EnergyEstimates
-- Slice 6 closes the stage. `GlobalExistence` is L11/L12: the continuation criterion is one
-- application of the base's `banachContinuationOfBounded`, and L12 runs a right-Dini Gronwall
-- on `1 + ||f||` whose bound is independent of T' < Tmax, which is what makes it usable as the
-- a-priori input L11 needs. `ProfileGWP/Surfaces` is the packet-facing MR1-MR4 / AUX1-AUX3
-- wrapper layer -- and the ONLY consumer in the development of Stage 5 slice 9's
-- `pullbackField_WNinf_bound` and `shiftedDiv_pullbackField_eq_zero`. `ProfileGWP/Headline`
-- carries the capstone `regularizedVP_gwp_headline`, plus the compactness-based overlap
-- uniqueness that lets the base's maximal-solution constructor run.
-- `LandauDamping.RegularizedVP` is the thin re-export shell over the eleven submodules; it
-- declares nothing itself, and one import suffices because `ProfileGWP/Headline` is the sink.
import LandauDamping.RegularizedVP.GlobalExistence
import LandauDamping.RegularizedVP.ProfileGWP.Surfaces
import LandauDamping.RegularizedVP.ProfileGWP.Headline
import LandauDamping.RegularizedVP

-- Register entry MATH-xast-ener: the one-directional domination that lets a coefficient-side
-- Gevrey bootstrap bound feed Stage 7's continuation criterion, whose hypothesis is a bound in
-- the physical carrier. Deliberately NOT D-5's isometry -- see the module docstring, which also
-- records the `MeasureSpace UnitAddCircle` instance diamond it found between `RegularizedVP`
-- and `CylinderFourier` (MATH-torus-instance).
import LandauDamping.Gevrey.CarrierDomination

-- Phase 4 Stage 9 -- P07, the background-forcing energy estimate
-- (`IntakeTex/P07_energy_linear_background_pedantic.tex`). Slices 1-6 in dependency order; the
-- headline is `prop:P07-bg-quantified` with the constant `eq:P07-Cstar` in closed form.
-- `eq:P07-leibniz` sits under `Base/CoordSobolev/` because it is `coordDerivX` calculus with no
-- Landau-damping content, and it travels with the `M4` promotion (register entries `M-batch`,
-- `M-4-pile`).
import LandauDamping.Base.CoordSobolev.Leibniz
import LandauDamping.Base.CoordSobolev.WordDeriv

-- `CoordSobolev/FrechetFromCoord.lean` is the REVERSE of `WordDeriv`'s norm bridge, added at P20.
-- `WordDeriv`'s docstring records that the reverse "is false without a dimensional constant"; this
-- module supplies it WITH the constant (`d^n`, one factor per argument slot, from expanding each
-- argument of the multilinear map in the standard basis). The constant is useless for anything
-- uniform in the order and exactly right for the one thing it is built for: Mathlib's
-- `contDiff_tsum` asks for a majorant summable in the SUMMATION index at each fixed order, so a
-- factor `d^k` costs nothing there. `contDiff_tsum_of_iteratedCoordDerivX_le` is the usable form.
--
-- Why this matters beyond its own file: a Picard iteration is a TELESCOPING SUM, so this is the
-- route to `ContDiff R inf` of a constructed solution -- and `ContDiff R inf` of the P20 solution's
-- velocity fibres is the SINGLE shared blocker of `heqn` at `alpha != 0`
-- (`DEC-P20-moment-construction`) and of Layer G's `S3RegX` (`MATH-P20-s3regx-no-producer`).
-- Mathlib has no "uniform limit of smooth functions is smooth" theorem --
-- `Analysis/Calculus/UniformLimitsDeriv.lean` concludes nothing stronger than `HasFDerivAt` --
-- which is why the route goes through the series rather than the sequence.
import LandauDamping.Base.CoordSobolev.FrechetFromCoord
-- `CoordSobolev/ParamIntegral{,Coord}.lean` is P20b's KEYSTONE 2, and the pair with
-- `FrechetFromCoord` is what makes the eta-derivative hierarchy possible at all.
-- `contDiff_tsum_of_iteratedCoordDerivX_le` handles the LIMIT of a Picard iteration; it needs
-- `ContDiff R inf` of every SUMMAND, and the summands are differences of Duhamel integrals. So the
-- packet additionally needs `ContDiff R inf` of a parametric interval integral from all-order
-- uniform derivative bounds on the integrand -- and Mathlib has NO `contDiff_integral` anywhere:
-- `Analysis/Calculus/Parametric{,Interval}Integral.lean` conclude `HasFDerivAt` and nothing above
-- it (searched 2026-08-23, both repositories). Part 1 is the induction on the order, at general
-- spaces; part 2 restates it in `iteratedCoordDerivX` form (which is what an envelope hierarchy
-- produces, and what no `ContinuousMultilinearMap`-valued class carries) and adds `d_x^beta` under
-- the integral sign. Both are Landau-damping-free and travel as `PROM-P20b-param-integral`; item 1
-- is the `(E, G)`-generalization of `Limit.hasFDerivAt_intervalIntegral_of_uniform_deriv_bound` and
-- therefore moves with `PROM-P20b-analysis-atoms` instead of being filed separately.
import LandauDamping.Base.CoordSobolev.ParamIntegral
import LandauDamping.Base.CoordSobolev.ParamIntegralCoord
-- The `l²`-carrier multi-index derivative family (the codomain-general twin of
-- `Background.coordDerivFamily`) and the multi-index derivative of a coordinate-separable product.
import LandauDamping.Base.CoordSobolev.Separable
-- The torus Fourier coefficient of a translation-line derivative, and the periodic lift that
-- identifies that line derivative with `coordDerivX` of the lift. Both are pure
-- `UnitAddTorus.mFourierCoeff` calculus with no Landau-damping content, so both are promotion
-- candidates (register entries `PROM-P08-torusconv` for the first, `M-4-pile`/`M-batch` for the
-- second); they are here because `AnalysisBase` has no derivative theory on the torus at all and
-- this is what the P08 transport seam needs.
import LandauDamping.Base.TorusLineDeriv.Engine
import LandauDamping.Base.TorusLineDeriv.Multiplier
-- The source-normalized velocity transform of a velocity derivative -- the arrow-reversed mirror
-- of `AnalysisBase`'s `EtaDeriv.lean:208-280`, whose natural home is that file.
import LandauDamping.Base.CoordSobolev.SrcFourierDeriv
-- `LandauDamping.Gevrey.Background` is the thin re-export shell over the twelve submodules; it
-- declares nothing itself and so has no module page -- its docstring carries the layer record.
import LandauDamping.Gevrey.Background

-- Phase 4 Stage 10 -- P08, the nonlinear Gevrey energy commutator estimate
-- (`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`). One more quarantined `Base/` module
-- comes first: `MixedL2Sum` is norm arithmetic for `CylinderFourier.mixedL2` -- a scalar pulls
-- out, countable `l²` Minkowski, and the finite triangle inequality -- which `AnalysisBase`'s
-- `Trilinear/FiberNorm` does not carry. Purely a norm fact, so it is a promotion candidate on the
-- same footing as `CountableMinkowskiL2` (register entry `M-batch`).
import LandauDamping.Base.MixedL2Sum
-- And one more: `CylinderEnvelope` is `L²` membership on the cylinder from an envelope in the
-- velocity alone -- the position factor being a probability measure is the whole content -- plus the
-- transport of that envelope to the torus fibre. No field, no density, no Gevrey radius, so it is a
-- promotion candidate for `AnalysisBase/HarmonicAnalysis/Cylinder/` (register entry
-- `PROM-P08-base`); it is here because nothing in either repository proved a
-- `MemLp _ 2 (cylinderMeasure d n)` from a bound and the P08 `𝒟ₜ` synthesis needs one.
import LandauDamping.Base.CylinderEnvelope
-- Partial landing: slices 1, 2, 3
-- (3a Hermite, 3b the regularizer symbol), **all of slice 4** (`eq:P08-vSeps` at a general
-- multi-index and its three consumers, so `MATH-P08-vSeps-multiindex` is discharged), part of 5
-- (items 45-48; item 49 is a blueprint defect and stays open as `MATH-P08-fieldC1-open`) and 8,
-- the latter including all
-- four trilinear estimates `lem:P08-T0`/`-T2`/`-T3`/`-T4` -- and most of 6, the exact cancellation
-- (`lem:P08-annih`, `lem:P08-real`, `lem:P08-drift`; the realness/conjugate-symmetry equivalence
-- of item 52 is absent, `MATH-P08-conjsym-open`), and slice 7, the P02 Packet C interface, whose
-- gate G2-B is FULLY discharged -- both product displays are proved (`prod_plain_of_shear`,
-- `prod_deriv_of_shear`) and `packetCFourier_of_shear` exhibits a term of the structure -- and
-- items 65 and 66 of slice 9 -- `eq:P08-commfourier`, the commutator's coefficient as a weight
-- difference, carrying the second and final shear-sign check, and `eq:P08-maincomm`, the estimate
-- of that difference, which is the packet's single `ℝ≥0∞`-to-`ℝ` conversion point and therefore
-- concludes the three finiteness clauses alongside the bound. Item 67 of slice 10 landed too, and
-- is the only item of that slice in the tree: `lem:P08-leibniz` (`eq:P08-leibniz`) in
-- `Gevrey/Nonlinear/Decomposition.lean`, the Leibniz rule commuting `v^γ` past `L = 𝓕_ε·𝒟ₜ` with
-- exactly the `d` terms at one order below `|γ|` that `rem:P08-moment-drop` requires. It is an
-- identity: no constant, no estimate. **Item 68 landed 2026-08-07**: `lem:P08-L2`, the four `L^2`
-- memberships of the objects paired in `eq:P08-decomp`, in
-- `Gevrey/Nonlinear/Decomposition/{FieldSum,ShearSum,L2}.lean`. Each of the four is a
-- `MemLp`-and-`Summable` pair in conclusion position, and its constant is `eps`- and `T`-dependent,
-- which `rem:P08-eps-dep` licenses because the lemma justifies identities and enters no estimate.
-- **Items 69, 70 and 71 landed 2026-08-07, completing slice 10**: `prop:P08-decomp`
-- (`eq:P08-decomp`) as `Nonlinear.decomposition` in `Gevrey/Nonlinear/Algebraic.lean`,
-- `eq:P08-topgone` as `Nonlinear.inner_Bw_BLw_eq_commutator` and `eq:P08-vaLg` as
-- `Nonlinear.B_velocityMul_Lg_eq` in `Gevrey/Nonlinear/Algebraic/Steps.lean`, over the
-- coefficient-extensionality layer `Gevrey/Nonlinear/Decomposition/Extensionality.lean`. Item 69 is
-- an identity, not an estimate, and it is **conditional**: it holds for any objects satisfying its
-- coefficient and representative relations, not for `f_eps(t)`, since no datum exhibits them
-- jointly (`MATH-P08-decomp-nonvacuity`); real-valuedness of `B v^alpha S_eps f_eps` is a
-- hypothesis on the lift (`MATH-P08-conjsym-open`). Both are `alignment:` rows.
-- **Item 72 landed 2026-08-08, opening slice 11**: `lem:P08-V` (`eq:P08-V`) as
-- `Nonlinear.abs_V_le` in `Gevrey/Nonlinear/Main/Moment.lean`, over
-- `Gevrey/Nonlinear/Main/Functionals.lean` -- the four functionals of `eq:P08-Efunctional`,
-- `eq:P08-Dfunctional` and `eq:P08-D1` at the source's own families, `eq:P08-Omega` at its defining
-- maximum, and the two bridges that make `cor:P08-maincomm`'s right-hand side and
-- `lem:P08-vSeps-norm`'s the same real number. It is conditional in exactly the sense items 66 and
-- 69 are, its left side carries the `(2 pi)^d` source normalization, and its density norm is the
-- full-lattice one; all three are on its `alignment:` row.
-- **Item 73's four cores and item 74's arithmetic landed 2026-08-08**:
-- `Gevrey/Nonlinear/Main/Mismatch/Cores.lean` has the two displayed pairing bounds of each half of
-- `lem:P08-S`, the slot-one/slot-two split as four separate theorems (the moduli agree, so a wrong
-- slot would build clean), and `Gevrey/Nonlinear/Main/Assembly.lean` has Steps 2-5 of
-- `thm:P08-main`'s proof as pure real arithmetic -- the `eq:P08-Omega` comparison and the
-- `C_sharp`/`C_flat` assembly, where `N_m` enters twice and both constants therefore carry `N_m^2`.
-- **Item 73 completed 2026-08-08**: `abs_Sout_le` and `abs_Sin_le` in
-- `Gevrey/Nonlinear/Main/Mismatch/Sums.lean`, on the per-`beta` bounds of `Summands.lean`; the two
-- halves carry genuinely different weights, `(1 + |alpha-beta|)` against `(1 + |alpha|)`, because
-- `eq:P08-vaLg` is spent at different indices.
-- **Items 74 and 75 landed 2026-08-08, completing the approved P08 blueprint**:
-- `Nonlinear.nonlinear_commutator_estimate` is `thm:P08-main` (`eq:P08-main`) and
-- `Nonlinear.nonlinear_commutator_estimate_absorbed` is `cor:P08-verbatim`, in
-- `Gevrey/Nonlinear/Main.lean`, over the datum bundle `Nonlinear.MainData`
-- (`Gevrey/Nonlinear/Main/Data.lean`) and its per-multi-index consequences
-- (`Gevrey/Nonlinear/Main/Terms.lean`). **Read both halves of what that means.** The theorem is
-- real: every constant is `eq:P08-Csharp`'s character for character, the parameters are free
-- reals, and no `LDParameters` enters -- so `m > d/2`, `s > 1/3`, Penrose and every smallness
-- hypothesis are absent (`rem:P08-unused` at type level). And it is **conditional on `MainData`**,
-- so **it may not be cited as the nonlinear energy estimate for `f_eps(t)`**
-- (`MATH-P08-main-conditional`).
-- **Corrected 2026-08-09.** That sentence read "conditional on `MainData`, which nothing in either
-- repository exhibits at one profile and which the all-zero datum satisfies". Both clauses were
-- falsified by P08 Stage C: `Nonlinear.Witness.witnessMainData` (`Gevrey/Nonlinear/Witness.lean`)
-- is a term of `MainData` at arbitrary `lam`, `sigma`, `eps`, `m`, `t` and field mode `l0`, on
-- `0 < d` and `0 <= s < 2`, and `Witness.witness_nondegenerate` proves eleven nondegeneracy
-- conjuncts that rule the all-zero datum out -- so `MATH-P08-decomp-nonvacuity` is **closed**. The
-- ban on citing the estimate for `f_eps(t)` survives for a different and weaker reason: the datum
-- exhibited is a finite-mode Gaussian packet, not a solution of the regularized system.
-- What changed relative to the
-- sentence this paragraph used to carry is precise: there **is** now a declaration that sums the
-- per-`alpha` bounds over `{|alpha| <= m}` and asserts the result about `T_alpha` -- item 74 is
-- it -- but it does so over a carried bundle rather than for the profile. `MainData` discharges
-- two of `prop:P08-decomp`'s ten hypothesis classes (the `D_t` bundle via
-- `isDtCoeff_of_shiftedVelocityDeriv`, and `hdivfree` via `lem:P08-annih`) and identifies the
-- drift field with the coefficient field, so `calC` is the paper's commutator rather than the more
-- general two-field expression. `cor:P08-verbatim` takes (D) explicitly with `dotlam_neg` a free
-- real; `prop:P08-verbatim` is stated nowhere, being false at `t = 0`. Item 65 still
-- takes a
-- `PacketCFourier` argument, but that structure is now provably inhabited, so its hypothesis is
-- satisfiable rather than vacuous (the exposure filed as `MATH-P08-PacketC-nonvacuity`).
-- The `𝒟ₜ` synthesis bridge landed too (`Gevrey/Nonlinear/DtWitness.lean`): `memLp_dtField` proves
-- `MemLp (fun p => dtField t G Dz j p.1 p.2) 2 (cylinderMeasure d d)` from an `L¹∩L²` velocity
-- envelope, `dtField_boxToTorus` identifies that field with `CoordSobolev.shiftedVelocityDeriv` on
-- the box, and `exists_isDtCoeff_of_mFourier_mul_schwartz` exhibits an `IsDtCoeff` at every `t`,
-- every `d`, an arbitrary lattice mode and an arbitrary Schwartz profile -- so `def:P08-field`'s
-- multiplier identity has a term at nonzero data, which it did not before. `ProfileSliceRegular` is
-- exhibited there too. What is still NOT derived: that bundle for `S_ε f_ε` itself
-- (`MATH-P08-Seps-dtbundle`), `IsWeightCoeff` anywhere, and any joint exhibition of `IsDtCoeff` with
-- `IsWeightCoeff` at one datum. Deliverable B of that blueprint -- the coefficient-side `H¹`
-- characterization on the cylinder -- was deliberately deferred (`MATH-P08-cylinder-H1-char`).
-- `LandauDamping.Gevrey.Nonlinear` is the thin re-export shell over its submodules; it declares
-- nothing itself and so has no module page -- its docstring carries the layer record and names
-- what is missing. The layer's structural invariant is that **no declaration in it takes an
-- `LDParameters`** (`\formal` item 9 of the source).
import LandauDamping.Gevrey.Nonlinear

-- P09 -- the energy bootstrap improvement. Abstract real-scalar analysis with no PDE content:
-- `EnergyScalars` bundles (E), (M) and the sign clauses over `E Q D R G dotlam : ℝ → ℝ`, and the
-- master theorem, its two bootstrap corollaries, the absorption (D) at every time and the two
-- `prop:P09-singleK` negative results are proved from that bundle alone. `Instantiation` reaches
-- P01's `Ener_eps` by instantiation (`rfl`), not redefinition. The layer is deliberately
-- independent of the P01 `λ†` radius change: no declaration in it names `lam`.
import LandauDamping.Gevrey.EnergyBootstrap.Instantiation
import LandauDamping.Gevrey.EnergyBootstrap.Absorption
import LandauDamping.Gevrey.EnergyBootstrap.Multiplier

-- P10 -- the density Volterra reduction. A **sibling** of `Volterra/DensityDecayTransfer/` above,
-- not a continuation of it: the same equation solved by the *resolvent* rather than by a Neumann
-- series, at the repository's time-dependent Gevrey radius `lam P` rather than a frozen `λ`, over
-- `Ioc 0 T` rather than `Ioi 0`, and with **no** smallness hypothesis. The two chains are
-- incomparable at the kernel: `Volterra.ModelKernelBound` forces `K 0 k = 0`, which
-- `ass:P10-resolvent` permits and the witness `eq:P10-witness` requires to be nonzero.
-- Layers, in dependency order: `Scalars` (one-dimensional `rpow` suprema; an `AnalysisBase`
-- promotion candidate, `_formalization/deferrals.yaml#PROM-P10-scalars`), `CausalAlgebra` (the
-- `L¹((0,T))` causal-convolution algebra; likewise, `#PROM-P10-causalconv`) -> `Solve` (the
-- resolvent solve, which uses no uniqueness theorem), `Weights` -> `Transfer` (the transported
-- kernel and its majorization), `Functional` -> `Bound` (the `N_b` functional and
-- `thm:P10-resolvent-bound`), `Reduction` (`cor:P10-reduction` and the `Rho_eps` bridge),
-- `Witness` (`prop:P10-nonvacuity`, with its nondegeneracy conjunct).
import LandauDamping.Volterra.Resolvent.Scalars
import LandauDamping.Volterra.Resolvent.CausalAlgebra
import LandauDamping.Volterra.Resolvent.Solve
import LandauDamping.Volterra.Resolvent.Weights
import LandauDamping.Volterra.Resolvent.Transfer
import LandauDamping.Volterra.Resolvent.Functional
import LandauDamping.Volterra.Resolvent.Bound
import LandauDamping.Volterra.Resolvent.Reduction
import LandauDamping.Volterra.Resolvent.Witness

-- P10a (`IntakeTex/P10a_resolvent_perturbative_pedantic.tex`) -- the perturbative resolvent, i.e.
-- `ass:P10-resolvent` **proved** rather than assumed, for small/weakly-coupled backgrounds. It
-- consumes the P10 layer above and nothing else; in particular it does **not** bridge to the
-- Gaussian `Volterra/` chain (`rem:P10a-no-bridge`), whose kernel bound is provably incompatible.
-- Layers, in dependency order: `Perturbative/Neumann` -- the abstract scalar Volterra Neumann
-- series `R = sum_n K^{*n}` under a pure exponential majorant `||K t|| <= beta e^{-alpha t}`,
-- with **no** Landau-damping object anywhere in it (an `AnalysisBase` promotion candidate,
-- `_formalization/deferrals.yaml#PROM-P10a-neumann`) -> `Perturbative/Kernel` -- the P10 kernel
-- `def:P10a-Kern`, its majorant `lem:P10a-majorant` at a general split `lambda_0 = mu + nu`, both
-- clauses of `ass:P10a-resolvent`, `thm:P10a-existence` and the rewired `prop:P10-volterra` ->
-- `Perturbative/Uniqueness` (`thm:P10a-uniqueness`, whose pointwise form needs an added
-- continuity hypothesis -- source finding M1) and `Perturbative/Witness` (the hypothesis set is
-- inhabited nondegenerately, which is what keeps the packet non-vacuous).
import LandauDamping.Volterra.Resolvent.Perturbative.Neumann
import LandauDamping.Volterra.Resolvent.Perturbative.Kernel
import LandauDamping.Volterra.Resolvent.Perturbative.Uniqueness
import LandauDamping.Volterra.Resolvent.Perturbative.Witness

-- P11 slice 1 (`IntakeTex/P11_density_source_easy_terms_pedantic.tex`) -- the density source's
-- initial-data half. `Base/GevreySymbol/HeatKernel` is the **normalized** velocity heat kernel
-- `Theta_eps` (`def:P11-H`), and it imports Mathlib only: the P11 repair (slice 3) makes
-- `Base/FieldTrace/Defs` import it, so it must stay free of everything downstream of `Defs`.
-- `GaussAbsorption` is the Gevrey-weighted absorption `lem:P11-heat`/`lem:P11-heat-moment` --
-- the only source of eps-smallness in the packet -- and `Split` the two on-line bracket legs of
-- `lem:P11-bracket`. `Base/GevreySymbol/Deriv` is `lem:P11-bracket-deriv`, the derivative gain
-- `|D^N <k,.>^rho| <= c(N,rho) <k,eta>^{rho-N}` uniformly in the mode -- the statement P09
-- declined at its gate G5 and P11's blueprint called its cost centre; `WeightDeriv` is
-- `lem:P11-symbol-deriv` on top of it -- the Gevrey-Sobolev weight is a symbol of order zero,
-- with the monotonicity clause in `mu` and `r` that `lem:P11-profiles` cannot do without.
-- `Gevrey/Density/Initial` carries `lem:P11-Jsup` at an **arbitrary** bounded
-- symbol, which is what makes P11 Layer B independent of the repair. `Gevrey/Density/Splitting`
-- is Layer C: the three-way frequency split, the weight transfer off `HL` (which costs `3^sigma`
-- and no Gevrey constant) and the two pointwise bounds the majorant needs.
import LandauDamping.Base.GevreySymbol.Split
import LandauDamping.Base.GevreySymbol.Deriv
import LandauDamping.Base.GevreySymbol.WeightDeriv
import LandauDamping.Base.GevreySymbol.WeightCoordDeriv
import LandauDamping.Base.GevreySymbol.MomentSup
-- R8 Stage 1b: `Base/GevreySymbol/MomentSupBundle` DERIVES the `S3RegX` bundle that
-- `fiber_sup_le_moment_sum_on` takes as a hypothesis, from `L1` and `L2` control of the weighted
-- moment fibres alone (through the pointwise Leibniz envelope
-- `norm_iteratedCoordDerivX_weightMul_le_on`, which needs only `p <= 1` and smoothness of the BARE
-- fibre). Every landed consumer supplied that bundle from a class field, and no class field
-- carries it at a genuine Gevrey weight -- which is why the sup embedding had only ever been run
-- at `mu = p = 0`, where the weight cancels and no decay survives.
import LandauDamping.Base.GevreySymbol.MomentSupBundle
import LandauDamping.Base.GevreySymbol.MomentSum
-- P14 item 20 (`cor:P14-mu-deriv`): `Base/GevreySymbol/MuInverse` is the same symbol calculus read
-- at a **negative** Gevrey rate, which is what `mu^{-1} = Psi_{0,-r_*,s_*}` is. Nothing else
-- imports it yet; it is listed here so the whole-tree build actually checks it.
import LandauDamping.Base.GevreySymbol.MuInverse
import LandauDamping.Base.DiscreteYoungENN
import LandauDamping.Base.GevreySymbol.HeatKernel
import LandauDamping.Base.GevreySymbol.GaussAbsorption
import LandauDamping.Gevrey.Density.Initial
import LandauDamping.Gevrey.Density.Splitting
import LandauDamping.Gevrey.Density.Easy
import LandauDamping.Gevrey.Density.Profiles
import LandauDamping.Gevrey.Density.InitialNb
import LandauDamping.Gevrey.Density.Lsum
import LandauDamping.Gevrey.Density.Pairing
import LandauDamping.Gevrey.Density.Majorant
import LandauDamping.Gevrey.Density.MajorantBound
import LandauDamping.Gevrey.Density.SchurBridge
-- P11 slice 2's headline, `thm:P11-easy` (item 23), and the three files it needed.
-- `Base/SchurTestENN` is `SchurTest`'s `R>=0inf` restatement: `schur_test_l2` and its core are
-- stated at a **C-valued** density, which enters only through `|h|` and is therefore finite, while
-- every object P11 measures the density source with is `R>=0inf`-valued and TOTAL. It is the same
-- carrier seam `Base/DiscreteYoungENN` crosses for discrete Young, and it is crossed the same way:
-- a hypothesis-free `R>=0inf` restatement beside the original, promotion-staged with it.
-- `Gevrey/Density/EasyHeat` is the `w`-half (item 8 at `r = sigma` and `r = sigma + s alpha`, plus
-- the separation of `eq:P11-mu` that makes a Minkowski inequality in `w` unnecessary);
-- `Gevrey/Density/EasyDensity` is the `L^2(nu)` norm of the Schur density; `Gevrey/Density/EasyBound`
-- is `C_nl` and `thm:P11-easy` itself.
import LandauDamping.Base.SchurTestENN
-- `Base/SchurTestPtwise` is the OTHER Schur test: at one fixed output time, row mass against the
-- POINTWISE-IN-TIME column mass `colSumPt K t tau l = sum_k K(t,tau,k,l)` (no `t`-integration).
-- `lintegral_TKbarE_sq_le` and it consume different column quantities and neither implies the
-- other; BMM's pointwise density estimate needs this one. Promotion candidate, like its parents.
import LandauDamping.Base.SchurTestPtwise
import LandauDamping.Gevrey.Density.EasyHeat
import LandauDamping.Gevrey.Density.EasyDensity
import LandauDamping.Gevrey.Density.EasyBound

-- P11 slice 3, Layer F -- the repaired Volterra reduction of the density. `Gevrey/Density/Repair`
-- carries the two kernels (`def:P10-Kern`, which P10 never landed, and `eq:P11-Kflat`) and
-- `prop:P11-volterra-flat`, the identity that puts `rho` in Volterra form at the
-- **eps-independent** kernel; `Gevrey/Density/RepairKernel` is `lem:P11-Kflat-diff`, the `O(eps)`
-- kernel difference and the only place an `eps` appears; `Gevrey/Density/RepairDefect` is
-- `thm:P11-defect-repaired`; `Gevrey/Density/Assembly` is `lem:P11-repair-inert` and
-- `thm:P11-assembly-flat`, the packet's deliverable.
import LandauDamping.Gevrey.Density.Repair
import LandauDamping.Gevrey.Density.RepairKernel
import LandauDamping.Gevrey.Density.RepairDefect
import LandauDamping.Gevrey.Density.Assembly

-- P12 slice 2, Layer C -- the pointwise majorant of the reaction term.
-- `Gevrey/Density/Reaction/Transfer` carries the two forced coefficients `c_*`/`theta_0`
-- (`eq:P12-cstar`, `eq:P12-thz`), the strict bracket subadditivity they come from, the mirrored
-- `HL` weight transfer `lem:P12-transfer` (the `HL` sibling of `Density.symbolA_le_of_not_HL`, with
-- genuinely different constants), the prefactor identity and bound `lem:P12-prefactor`, the
-- sup-profile `Phi_infty` and its energy bound, and `def:P12-THL` -- the **first** definition of
-- `T_HL` in the tree, which `Density.assembly_flat` has so far only taken abstractly.
-- `Gevrey/Density/Reaction/Majorant` is `eq:P12-Rem`, the remainder kernel carrying the `O(|w|)`
-- half of the prefactor split; its `0 <= tau` guard is decision D1-A built in from the start.
-- `Reaction/MajorantSteps` and `Reaction/MajorantSummand` are the two seams `lem:P12-majorant`
-- was split at: Steps 1-5 of its proof (the weight move, the sup-profile and the two exponent
-- shifts) and then Step 6 collected into the per-`ell` summand bound. Both are kernel-free --
-- only Step 7's identification mentions `SchC`/`RemK` -- which is why the split is at that seam
-- and not elsewhere. `Reaction/Majorant` keeps `eq:P12-Rem` and the headline `lem:P12-majorant`.
import LandauDamping.Gevrey.Density.Reaction.Transfer
import LandauDamping.Gevrey.Density.Reaction.MajorantSteps
import LandauDamping.Gevrey.Density.Reaction.MajorantSummand
import LandauDamping.Gevrey.Density.Reaction.Majorant

-- P12 slice 3, Layer D -- the remainder kernel's two Schur suprema. `Remainder/Split` carries the
-- four rate constants and `lem:P12-driftsplit`, the ONLY thing the row and the column share.
-- `Remainder/Row` and `Remainder/Col` are then independent, which is the point: the source's
-- sec:P12-machine(5) records a sibling packet checking one direction and asserting the other, and
-- the two genuinely differ -- the row is closed by the drift window, the far-tail column by the
-- gain. `Remainder` itself is `thm:P12-rem` and the `varrho_T` L2 identity. Layer D uses only
-- `a < s`, never the stronger eq:P12-athreshold, exactly as the source claims.
import LandauDamping.Gevrey.Density.Reaction.Remainder.Split
import LandauDamping.Gevrey.Density.Reaction.Remainder.Row
import LandauDamping.Gevrey.Density.Reaction.Remainder.Col
-- `Remainder/ColPtwise` is `Col`'s fixed-time twin: the remainder kernel's column mass on ONE time
-- slice. It carries no `<t>` at all, because `RemK` has no `t - tau` factor -- the only source of
-- the `<t>` in the reaction kernel's pointwise column mass.
import LandauDamping.Gevrey.Density.Reaction.Remainder.ColPtwise
import LandauDamping.Gevrey.Density.Reaction.Remainder

-- P12 Layer E -- the packet's deliverable. `Reaction/Main` is `thm:P12-main` (in the two-constant
-- form, so the `O(eps)` structure of rem:P12-eps0 is visible in the STATEMENT and not only in the
-- proof) and `cor:P12-P11-closed`. The latter discharges `hHL` from `Density.assembly_flat` and
-- nothing else: `hfin`, `hres`/`hid` and the new `hsplitHL` all survive, the last of them a P13
-- seam. The source's "unconditionally in T" wording is deliberately not reproduced anywhere.
-- P14 item 1 edited this landed statement (`HYG-P12-eps0-before-CHL`): `cor:P12-P11-closed` used
-- to read `... (C_R gamma C_W C_W' eps0 : R) ... : exists C_HL, 0 <= C_HL and forall (eps G0 M),
-- ...`, binding `eps0` BEFORE the `exists C_HL`; `eps0` is now bound inside it. Pure quantifier
-- reordering -- the witness is `Nb_THL_le`'s `C0 + C1`, which never saw `eps0`.
import LandauDamping.Gevrey.Density.Reaction.Main

-- P13 -- the density bootstrap improvement. `BootstrapImprovement/Regions` and `.../Split` are
-- `lem:P13-split`: the region indicators, the `ell`-summand of `eq:P13-Hnl` and the identity
-- `H_nl = T_HL + T_LH + T_HH` that makes `assembly_flat_of_P12`'s `hsplitHL` `rfl` at the
-- instantiation `THL := Density.THL` (flag F2: the hypothesis is NOT dropped at the source, so
-- `MATH-P11-THL` narrows and does not close). `BootstrapImprovement` itself is `def:P13-KRho`,
-- `thm:P13-main` and `cor:P13-verbatim` -- the `(H3)` arithmetic `Rho_eps <= 2 K_Rho eps0` that
-- `assembly_flat_of_P12`'s own docstring names as missing, in the two-constant form
-- `DEC-P09-twoK` asks for. P14 items 2-4 edited all three landed headline statements
-- (`HYG-P12-eps0-before-CHL`): each used to read `... (C_R gamma C_W C_W' eps0 : R) ...
-- (heps00 : 0 <= eps0) : exists C_HL, 0 <= C_HL and forall (eps G0 M K_Ener), ...`, binding
-- `eps0` BEFORE the `exists C_HL`; the binder and its `0 <= eps0` now sit inside it, so the type
-- states `rem:P13-quantifiers`' dependency ledger. Content unchanged.
import LandauDamping.Gevrey.Density.BootstrapImprovement.Regions
import LandauDamping.Gevrey.Density.BootstrapImprovement.Split
import LandauDamping.Gevrey.Density.BootstrapImprovement

-- The multi-index Leibniz (product) rule for `CoordSobolev.iteratedCoordDerivX`, found missing
-- during the P11 item-11a attempt and filed as `MATH-coordderiv-leibniz`. It formalizes no
-- labelled statement: it is the product rule for coordinate multi-index derivatives on
-- `Fin d -> R` at an arbitrary real normed algebra, with no mode, weight, parameter, field or
-- Fourier transform anywhere in it, so it sits beside `Base/CoordSobolev/{Leibniz,Separable}.lean`
-- and travels with the `M-batch`/`M-4-pile` promotion of the `CoordSobolev` layer. Its
-- combinatorial half -- `MultiIndex.sum_Iic_prod_choose`, the total mass `2^|beta|` of the
-- multi-index binomial coefficients -- went into `Base/MultiIndex.lean` beside Pascal's rule, on
-- the same reasoning that put Pascal's rule there. The two one-step rules `coordDerivX_mul` and
-- `coordDerivX_finset_sum` were **moved** here from `Gevrey/Nonlinear/Witness/{Drift,Lift}.lean`
-- and generalized, rather than left as a second copy.
import LandauDamping.Base.CoordSobolev.LeibnizProduct

-- P14 Part 4 -- continuity and monotonicity of the bootstrap quantities. Split in two, and the
-- split is content rather than line count: the ENERGY half is conditional on a modulus-of-continuity
-- hypothesis (`LandauDamping.EnerModulus`, register entry `DEC-P19-ener-modulus`), because
-- `Ener_eps`' coefficient family is an abstract input with no function space attached, while the
-- DENSITY half needs no bridge at all -- with measurability and local finiteness of the time density
-- in hand, continuity of `Rho_eps` is absolute continuity of the Lebesgue integral in its domain of
-- integration. That is the packet's finding (III), and `BootstrapContinuity/Density.lean` imports
-- nothing from the bridge so the claim stays checkable. `LandauDamping.Gevrey.BootstrapContinuity`
-- is the thin re-export shell over the two submodules; it declares nothing and so has no module
-- page.
-- P19 Layer A replaced the ENERGY half's `X_*`-curve triple `(x, hxcont, hdiff)` by the
-- `Tendsto` it was used to build: `BootstrapContinuity/Modulus.lean` names that predicate and the
-- fixed-radius surrogate norm `gevreyNormBAt` it is stated in when the radius is frozen at `lam1`.
import LandauDamping.Gevrey.BootstrapContinuity.Modulus
import LandauDamping.Gevrey.BootstrapContinuity.Energy
import LandauDamping.Gevrey.BootstrapContinuity.Density
import LandauDamping.Gevrey.BootstrapContinuity

-- P14 Part 3 -- the `X_*` bridge. `lem:P14-bridge` is the scalar estimate `B(t,k,eta) mu^{-1} <=
-- Xi_br` with the source's own closed-form constant (gate G-C, branch B: the sharp
-- `Analysis.rpow_mul_exp_neg_le`); `lem:P14-Xast-domination` sums it over `k` and integrates over
-- `eta` to dominate `gevreyNormB` by the carrier norm, the converse direction to
-- `Gevrey/CarrierDomination.lean`. `LandauDamping.Gevrey.XastBridge` is the thin re-export shell
-- over the two submodules; it declares nothing and so has no module page.
import LandauDamping.Gevrey.XastBridge.Bridge
import LandauDamping.Gevrey.XastBridge.Domination
import LandauDamping.Gevrey.XastBridge

-- P14 Parts 5-6 -- the closure and the headline. `Gevrey/Dissipation.lean` names the `D` factor
-- of `def:P01-quantities`' dissipation and derives `Diss_eps^2 = int (-lamdot) D`, which is what
-- lets `EnergyScalars.dissipation_le` be read at `Diss_eps` rather than at an anonymous integral.
-- `Gevrey/GlobalClosure.lean` carries `def:P14-admissible` and the four headline constants; the
-- `GlobalClosure/` submodules carry the plumbing the packet's gate G-A ruled must be REAL rather
-- than abstracted: `Data` bundles the standing regularity of sec:P14-conv, `Derived` proves
-- everything the closure needs about the two bootstrap quantities FROM that bundle, `Improvement`
-- DERIVES `hH2`/`hH3` by calling P09's `energy_improvement` and P13's
-- `density_improvement_toReal`, and `Main` runs the abstract closure and states `thm:P14-main`
-- and `cor:P14-verbatim`. These five modules were not reachable from this aggregator before
-- (`Dissipation` and `GlobalClosure` landed in an earlier P14 slice without an import line here),
-- so `lake build` did not compile them; the omission is repaired in the same commit that adds
-- their successors.
import LandauDamping.Gevrey.Dissipation
import LandauDamping.Gevrey.GlobalClosure
import LandauDamping.Gevrey.GlobalClosure.Data
-- P19 Layer A: `GlobalDataEner` carries the modulus of continuity itself, so `GlobalData` no longer
-- names any `RegularizedVP` object and lost the parameters `Mx`, `rstar`, `sstar`. The two
-- sufficient conditions for the field live here -- the superseded `X_*`-curve form (which is what
-- keeps `Gevrey/XastBridge/` with a live consumer) and the fixed-radius Gevrey form.
import LandauDamping.Gevrey.GlobalClosure.EnerModulus
import LandauDamping.Gevrey.GlobalClosure.Derived
import LandauDamping.Gevrey.GlobalClosure.Improvement
import LandauDamping.Gevrey.GlobalClosure.Main

-- P15 -- the epsilon limit and scattering. Layers A/B/C (the classes, the epsilon-uniform
-- field bound, the regularizer estimates) and Layers F/G (scattering and Landau damping),
-- the latter stated against the `Limit.ScatteringData` hypothesis bundle rather than against
-- the limit object of `thm:P15-limit`, which is not formalized (gate G-2 branch (b); register
-- entries `MATH-P15-cauchy-derivloss` and `MATH-P10-regprofile`).
import LandauDamping.Limit.Classes
import LandauDamping.Limit.Domination

-- The one-extra-velocity-moment parameter shift, made public. `Limit.extraMomentParameters P` moves
-- `P.m` to `⌊P.m⌋ + 1` and NOTHING else, so `lam`, `sobolevGevreyWeight (σ+1) (lam P t) s` and
-- `gevreyNormB` are definitionally unchanged and only the finite index set
-- `multiIndexLeDeg d ⌊P.m⌋` moves. `Limit.Jeps_sub_xlow_le_of_extra_moment` used exactly this device
-- privately; `Limit.exists_regProfileSolution_globalData13_extraMoment` is what it is public for.
import LandauDamping.Limit.MomentShift

import LandauDamping.Limit.BareField
import LandauDamping.Limit.FieldUniform
import LandauDamping.Limit.FieldModeSum
import LandauDamping.Limit.FieldApplications
import LandauDamping.Limit.RegularizerBounded
import LandauDamping.Limit.RegularizerError
import LandauDamping.Limit.RegularizerError.CutoffDiff
import LandauDamping.Limit.RegularizerError.HeatDiff
import LandauDamping.Limit.RegularizerError.Combined
import LandauDamping.Limit.RegLicence.Class
import LandauDamping.Limit.RegLicence.Cancel
import LandauDamping.Limit.RegLicence.Pair
import LandauDamping.Limit.RegLicence.S3Fibre
import LandauDamping.Limit.RegCauchy.FieldDiff
import LandauDamping.Limit.RegCauchy.FieldDiffMode
import LandauDamping.Limit.RegCauchy.LinComm
import LandauDamping.Limit.RegCauchy.LinTransport
import LandauDamping.Limit.RegCauchy.Lin
import LandauDamping.Limit.RegCauchy.Energy
import LandauDamping.Limit.RegCauchy.Rem
import LandauDamping.Limit.RegCauchy.CrossScaleSymbol
import LandauDamping.Limit.RegCauchy.CrossScaleMoment
import LandauDamping.Limit.RegCauchy.RemAssembly
import LandauDamping.Limit.RegCauchy.Main
import LandauDamping.Limit.RegCauchy.Tendsto
import LandauDamping.Limit.RegCauchy.Nonvacuous
import LandauDamping.Limit.RegCauchy.Uniform
import LandauDamping.Limit.EpsilonLimit.Carrier
import LandauDamping.Limit.EpsilonLimit.Existence
import LandauDamping.Limit.EpsilonLimit.Moments
import LandauDamping.Limit.EpsilonLimit.Bounds
import LandauDamping.Limit.EpsilonLimit.DissBounds
import LandauDamping.Limit.EpsilonLimit.Main
import LandauDamping.Limit.EpsilonLimit.Setup
import LandauDamping.Limit.EpsilonLimit.Family
import LandauDamping.Limit.EpsilonLimit.MomentClosure
import LandauDamping.Limit.EpsilonLimit.Field
import LandauDamping.Limit.EpsilonLimit.Equation
import LandauDamping.Limit.EpsilonLimit.Test
import LandauDamping.Limit.EpsilonLimit.PointwiseRep
import LandauDamping.Limit.EpsilonLimit.PointwiseLinear
import LandauDamping.Limit.EpsilonLimit.PointwiseShear
-- P15 Layer E, Stage D' (`_formalization/p15e_nonlinear_graph_pointwise_replan.md`).  The
-- packet's deliverable: `eq:unreg-profile` as a literal pointwise `HasDerivAt` at the canonical
-- representative, at `alpha = 0`.  The route is NOT the plan's dominated-convergence-plus-FTC
-- one: FTC-1 needs the limiting right-hand side continuous in time, which needs JOINT continuity
-- of `(s, eta) -> a_eps(s, 0, k, eta)`, and `RegClass` supplies only separate continuity
-- (`hareg` in `eta` at frozen `s`, `heqn` in `s` at frozen `eta`) with no equicontinuity in `eta`
-- available -- the moment hierarchy stops at `floor m` and `RegClass.hq` is tight at `alpha = 0`.
-- `hasDerivAt_of_tendstoUniformlyOn` needs no continuity at all, so every convergence here is
-- upgraded to `TendstoUniformlyOn` on `[0,T]` instead.  `PointwiseUniform.lean` supplies the
-- joint-in-`(t,k,eta)` uniformity (the landed Cauchy estimate's constant already depends on the
-- two scales alone) and hence the moving-evaluation-point form the field trace and the shear both
-- need; `PointwiseQuad.lean` removes all three Gaussian regularizers of `regQuad` at once.
-- `Base/UniformConvergence.lean` is the general uniform-limit algebra this needs and Mathlib
-- lacks (products, finite sums, and the uniform Tannery theorem); it is a promotion candidate.
import LandauDamping.Base.UniformConvergence
import LandauDamping.Limit.EpsilonLimit.PointwiseUniform
import LandauDamping.Limit.EpsilonLimit.PointwiseQuad
import LandauDamping.Limit.EpsilonLimit.PointwiseEquation
-- P15 Layer E, Stage E' (same replan).  Assembly and closeout, all inside
-- `EpsilonLimit/Main.lean`: `FiniteMomentGevreyLimitOn` gains `zeroMomentPointwiseEqn`, verbatim
-- `UnregProfileSolution.heqn`'s body at `alpha = 0` at the canonical representative, IN ADDITION
-- to `closedEquation`, which is untouched and remains the equation notion at every retained
-- `alpha != 0`.  Two Stage-D' disclosures were investigated here rather than accepted.  (i) The
-- equilibrium sup bound `hf0sup` is DISCHARGED, not assumed: it is `ass:P10a-analytic` read at the
-- zero mode (`EquilibriumClass.norm_f0_zeroMode_le`, from `hf0dec` and the naming equation
-- `hf0hat`), so `EpsilonLimitEquationSetup` carries the already-accepted `EquilibriumClass` as its
-- `equil` field and the record field has no analytic hypothesis.  (ii) The interval restriction is
-- NARROWED to `t = 0`: `GlobalEpsilonLimitSetup.lt_horizonCeil` puts every real `t` strictly below
-- the horizon `ceil t + 1`, so the equation holds at every `t > 0` of the global family.  `t = 0`
-- stays out because `RegClass.hbound` and the whole sup-norm Cauchy estimate live on `[0,T]` and
-- control nothing at negative times -- unlike `RegProfileSolution.heqn`, which reaches `t = 0`
-- only because the P20 Picard construction solves on a two-sided window around it.
-- R5 (blueprint `_formalization/r5_mean_zero.blueprint.md`), the COEFFICIENT half only:
-- `EpsilonLimit/MeanZero.lean` proves that the canonical pointwise representative is CONSTANT in
-- time at the total mass mode `(k, eta) = (0, 0)` -- unconditionally, no datum hypothesis -- and
-- that a datum whose total mass mode vanishes keeps it vanishing at every nonnegative time.  Two
-- things it deliberately does NOT prove.  (i) The blueprint's math-check claimed the right-hand
-- side vanishes at `k = 0` for EVERY `eta`; that is true of the background summand (homogeneity of
-- `f0` collapses the mode sum onto `l = 0`, where the field's `k_j` factor kills it) and FALSE of
-- the quadratic one, whose streaming symbol at `k = 0` is `i eta_j`, nonzero off the total mass
-- mode.  So every statement is at `(0,0)`, which is exactly the mode `thm:MV`'s `int h_in = 0`
-- constrains.  (ii) The physical-to-coefficient translation is out of scope -- no physical `h_in`
-- object exists in the tree (`InitialClass` is Fourier-side) -- so `MATH-MAIN-mean-zero` stays
-- open, narrowed to that half, and the mean-zero hypothesis enters as a coefficient identity.
import LandauDamping.Limit.EpsilonLimit.MeanZero
import LandauDamping.Limit.Profile.FiniteUnreg
import LandauDamping.Limit.ScatteringData
import LandauDamping.Limit.Scattering
import LandauDamping.Limit.Damping

-- R6 -- `cleanLD.tex`'s scattering conclusion in its own Gevrey-weighted norm
-- (`_formalization/main_theorem_repairs_handoff.md` SS R6, `_formalization/r6_scoping.md`).
-- `Carrier.lean` builds the missing object: `xscatGevNorm`, i.e. `xscatNorm` at the bare Gevrey
-- weight `exp(lam <k,eta>^s)` rather than at `sobolevWeight 0 = 1`. `RadiusGap.lean` is the
-- frequency split that converts a bound at the large radius into one at the small radius; its one
-- new ingredient is the pointwise weight dichotomy, since AnalysisBase's
-- `Weighted/FrequencySplit.lean` already had the generic tool that `r6_scoping.md` reported
-- missing (it had grepped this repo only). `Interp.lean` runs the split at a `ScatteringData`
-- bundle, off `enerPointwise` -- already a uniform-in-`t` Gevrey bound at radius
-- `lam(t) >= lamInf > lam2`, so only `hlam2inf` is spent and no `lam1`/`lamInf` relation appears.
-- `Inherit.lean` carries that bound to the scattering profile by lower semicontinuity of
-- `weightedCoeffSq`. `Rate.lean` and `Assembly.lean` spend the gap against `<t>^s`: convergence
-- in the printed norm is UNCONDITIONAL, and `PuncturedField.lean`/`Decay.lean`/`Close.lean`
-- (landed 2026-09-05) then discharge the rate as well: the zero mode is deleted from the density
-- before the field mode sum -- which the field never sees, since `E = -ikWrho` carries the factor
-- `k` -- and on the punctured lattice `<k,ktau> >= <tau>`, so dropping the Gevrey radius from
-- `lam(tau)` to `lam(tau) - g` buys `e^{-g<tau>^s}` outright for every `g <= lamInf`. The printed
-- exponent `(lam1-lam2)/10` follows under the radius-budget inequality
-- `lam1 + 9 lam2 <= 10 lamInf`; without it, `weighted_scattering_stretched` is unconditional at
-- the exponent `lamInf - lam2`.
import LandauDamping.Limit.WeightedScattering.Carrier
import LandauDamping.Limit.WeightedScattering.RadiusGap
import LandauDamping.Limit.WeightedScattering.Interp
import LandauDamping.Limit.WeightedScattering.Inherit
import LandauDamping.Limit.WeightedScattering.Rate
import LandauDamping.Limit.WeightedScattering.Assembly
import LandauDamping.Limit.WeightedScattering.PuncturedField
import LandauDamping.Limit.WeightedScattering.Decay
import LandauDamping.Limit.WeightedScattering.Close

-- P17 -- `thm:P15-damping` refined (blueprint `_formalization/p17_modewise_decay.blueprint.md`).
-- Two additions on top of `Limit/Damping.lean`, neither of which changes a landed statement.
-- `DampingLipschitz.lean` discharges `damping`'s Lipschitz hypothesis `hlip` as a theorem: the
-- mean-value inequality in the finite-dimensional `EuclideanSpace C S` for each finite mode set
-- `S`, all with `current_bound`'s own constant, then the full norm as the supremum of the partial
-- ones. `DampingModewise.lean` is the packet's headline: the `<t>^{-2b/3}` rate of
-- `thm:P15-damping` is the `k`-uniform shadow of a MODE-WISE Gevrey rate that the same inputs
-- already carry, and `damping_modewise` states that rate, at the Gevrey radius frozen at its
-- limit `lamInf` (which `lamInf_pos` makes a positive constant, so the exponential factor is
-- genuine decay). Register entry `MATH-P17-modewise-rate`.
import LandauDamping.Limit.DampingLipschitz
import LandauDamping.Limit.DampingModewise

-- P15a -- the Cauchy-repair packet (`IntakeTex/P15a_cauchy_repair_pedantic.tex`, blueprint
-- `_formalization/p15a_cauchy_repair.blueprint.md` items 1-27). The sheared product algebra and
-- the mechanisms of `lem:P15a-divfree` / `lem:P15a-exact-cancel` / `lem:P15a-commutator` /
-- `lem:P15a-aniso` / `lem:P15a-product`, all unconditional in `gamma_W`. Layers F and G -- the
-- repaired product estimate (`Product.lean`, items 23-24) and the repaired commutator bound
-- (`Commutator.lean`, items 25-27), which are the packet's actual repairs of sub-gaps (b) and
-- (a) -- landed in a second formalizer pass and were never gated by GATE-C. Layer H
-- (`prop:P15a-cauchy-repaired`,
-- `thm:P15a-uniqueness`) is deliberately NOT here: it waits on `MATH-P10-regprofile`, per the
-- blueprint's GATE-C, and is to be stated unconditionally once that lands rather than against a
-- hypothesis bundle.
import LandauDamping.Limit.CauchyRepair.Shear
import LandauDamping.Limit.CauchyRepair.Symbol
import LandauDamping.Limit.CauchyRepair.NormBridge
import LandauDamping.Limit.CauchyRepair.MixedNorm
import LandauDamping.Limit.CauchyRepair.Cancellation
import LandauDamping.Limit.CauchyRepair.FieldXlow
import LandauDamping.Limit.CauchyRepair.Regularizer
import LandauDamping.Limit.CauchyRepair.Product
import LandauDamping.Limit.CauchyRepair.Commutator

-- P10 regprofile -- the coefficient-carrier realization of `eq:reg-profile` and
-- `eq:unreg-profile` (blueprint `_formalization/p10_regprofile_coefficient_carrier.blueprint.md`,
-- items 1-23 plus Layers S/M/V). This is what `MATH-P10-regprofile` was waiting for: the
-- regularized profile equation as a seven-field solution concept on `MixedCoeffField d d`,
-- explicit at every velocity moment (`GATE-A(c)`), its bilinear-difference algebra, its mild
-- form and density trace, `Density.volterra_flat`'s `hprofile` slot discharged (`GATE-C(b)`),
-- and the unregularized twin exact at every moment. Downstream of
-- `Limit/CauchyRepair/Shear.lean` throughout (`GATE-B(a)`); the one residual is the term-by-term
-- differentiation license of the shear's lattice sum (`GATE-E(gamma)`,
-- `MATH-P10-shear-momentderiv`), carried as a named hypothesis on `QuadMoment.lean`'s
-- identification lemmas alone.
import LandauDamping.Limit.Profile.Defs
import LandauDamping.Limit.Profile.Moments
import LandauDamping.Limit.Profile.QuadMoment
import LandauDamping.Limit.Profile.Solution
import LandauDamping.Limit.Profile.Algebra
import LandauDamping.Limit.Profile.Mild
import LandauDamping.Limit.Profile.Volterra
import LandauDamping.Limit.Profile.Unreg

-- P15a Layer H-A/H-B -- the sheared-convolution and pairing algebra the Cauchy/uniqueness
-- assembly runs on (blueprint `_formalization/p15a_cauchy_repair.blueprint.md`, re-planned Layer
-- H, items 28-34, gates GATE-H2(a) and GATE-H3(A)). `VectorProduct.lean` is the product estimate
-- at the shape the profile difference equation actually has -- the landed `Product.lean` is
-- stated for the SCALAR shear `shearDot t E (fun _ => g)` and every term of
-- `unreg_diff_hasDerivAt` is genuinely `Fin d`-indexed (blueprint finding N3) -- and
-- `Pairing.lean` names the signed coefficient pairing and its Cauchy-Schwarz, which is what makes
-- `eq:P15a-exact-cancel` (Cancellation.lean) and `lem:P15a-commutator` (Commutator.lean) two ends
-- of one estimate. Neither file mentions a field, a potential or a profile; both are
-- `PROM-P15a-shear` promotion candidates.
import LandauDamping.Limit.CauchyRepair.VectorProduct
import LandauDamping.Limit.CauchyRepair.Pairing

-- P15a Layer H-C, and Layer H-D's enablers (blueprint
-- `_formalization/p15a_cauchy_repair.blueprint.md`, re-planned Layer H, items 35-42, gates
-- GATE-H1(beta) and GATE-H3(A)). `Energy.lean` resolves the packet's one genuine analytic gap:
-- every `HasDerivAt` in `Limit/Profile/` is pointwise in `(k, eta)` and the Groenwall is field
-- level, so `sq_sobolevNormQ_hasDerivAt` differentiates the squared `H^{q_0}` norm under
-- `sum'_k int d eta` by dominated differentiation on `coeffMeasure d d` -- proved, not assumed,
-- which is why `MATH-P15a-energy-fieldlevel` closes here and `MATH-P09-frozen` narrows.
-- `sqXlow_le_gronwallBound` is the engine, and item 38 is the ONE place `Limit/Classes.lean`'s
-- sum-of-norms convention is traded against a root-sum-of-squares. `DiffFamily.lean` and
-- `Streaming.lean` are Layer H-D's enablers: what the difference of two velocity-moment families
-- inherits (`isVelocityMomentFamily_sub` is the whole moment-class content Layer H needs, and it
-- carries no `hcomm` -- blueprint finding N1) and the price of the streaming multiplier
-- (`sobolevNormQ_dtMoment_le`, one Sobolev order and a `(1+|t|)`). The assembly itself -- items
-- 43-46, `unreg_lin_pairing_le` through `thm:P15a-uniqueness` -- is in `Uniqueness.lean` below.
import LandauDamping.Limit.CauchyRepair.Energy
import LandauDamping.Limit.CauchyRepair.DiffFamily
import LandauDamping.Limit.CauchyRepair.Streaming

-- P15a Layer H-D, the assembly (blueprint `_formalization/p15a_cauchy_repair.blueprint.md`,
-- re-planned Layer H, items 41 and 43-46, gates GATE-H3(A) and GATE-H4(beta)).
-- `Finiteness.lean` supplies what the four labelled estimates of items 23/25/27/31 do not assert:
-- `weightedCoeffSq ... != top` for their left-hand sides, which is what makes the Cauchy-Schwarz
-- of `Pairing.lean` non-vacuous (`sobolevNormQ` is a `toReal`). It changes no landed statement --
-- each companion is read off the same `ennMixedL2` majorant the estimate already computes.
-- `UniqClass.lean` is the uniqueness class `U` of `thm:P15a-uniqueness` (size and regularity only,
-- no equation) together with the pair-level analytic licences the assembly threads.
-- `Uniqueness.lean` is `thm:P15a-uniqueness` itself, unconditional in the equation, plus its
-- non-vacuity witness on the stationary homogeneous family.
import LandauDamping.Limit.CauchyRepair.Finiteness
import LandauDamping.Limit.CauchyRepair.Order
import LandauDamping.Limit.CauchyRepair.PairingAlgebra
import LandauDamping.Limit.CauchyRepair.UniqClass
import LandauDamping.Limit.CauchyRepair.UniqDerived
import LandauDamping.Limit.CauchyRepair.UniqData
import LandauDamping.Limit.CauchyRepair.LinPairing
import LandauDamping.Limit.CauchyRepair.Uniqueness
import LandauDamping.Limit.CauchyRepair.UniqWitness

-- P19 Layer B, the Coulomb repair's instantiation certificate: `UnregClass` no longer carries
-- `hside` as a field (the commutator group's data order is pinned at the landed intermediate order
-- `Limit.pmidOf q0 d`, `eq:P15-pmid`, where the side condition is the theorem
-- `Limit.hside_pmidOf`), so `thm:P15a-uniqueness` covers `d = 3`, `gamma_W = 1` unconditionally.
-- `Limit.unreg_uniqueness_coulomb` is that instantiation, at `q0 = 4`, `N = 5`, `C_W = 1/4` and
-- the landed `witnessPotential 3`; `Limit.unreg_uniqueness_no_gamma_threshold` states the
-- corresponding negative fact.
import LandauDamping.Limit.CauchyRepair.Coulomb

-- P19 Layer C, the two admissibility classes `landau_damping` quantifies over.
-- `Limit/Admissible.lean` bundles `ass:P07-f0` + `ass:P10a-analytic` + `eq:P10a-star` as
-- `Limit.EquilibriumClass` and P13's H27-H31 as `Limit.InitialClass`; the equilibrium class
-- carries the velocity-fibre pair `(f0hat, gradf0hat)` and the landed naming equation
-- `forall v, f0hat v = f0 0 0 v` because P13's four equilibrium hypotheses are about the fibre
-- and `RegProfileSolution.f0` is the moment family, and the two meet only there. P13's H30
-- (`hintin`) is NOT a field: `InitialClass` is eps-free and `hintin` is derived at every
-- `eps > 0`. `Limit/AdmissibleWitness.lean` inhabits both -- degenerately at the all-zero datum
-- (which is a WARNING: the nondegeneracy conjunct is the headline's obligation, not the class's)
-- and nondegenerately at the Gaussian `f0hat` with its forced velocity-moment family.
import LandauDamping.Limit.Admissible
import LandauDamping.Limit.AdmissibleWitness

-- R3, the equilibrium topology and threshold bridge (blueprint
-- `_formalization/r3_equilibrium_bridge.blueprint.md`, items 1-6).
-- `Limit/EquilibriumBridge.lean` constructs `Limit.EquilibriumClass` from `cleanLD.tex`
-- `thm:MV`'s own displayed equilibrium hypothesis -- the physical analytic moment bound
-- `sum_{|alpha| <= M0} ||e^{lam0 |grad_v|}(v^alpha f0)||_{L2} <= delta0` -- rather than from the
-- Fourier-side class fields directly.
-- THE ESTIMATE THE BLUEPRINT CALLED "the packet's one genuinely novel estimate" WAS ALREADY
-- LANDED, under a different name: `FieldTrace.fiber_sup_le_moment_sum` (`lem:P11-sup`) is stated
-- at the general Sobolev-Gevrey weight `<k,eta>^r e^{mu <k,eta>^p}`, and at
-- `(r, mu, p, k) = (0, lam0, 1, 0)` that weight IS the exponent-1 analytic weight
-- `e^{lam0 <eta>}`. So the exponential-weight sup embedding is the polynomial one's own sibling,
-- and item 1 is its specialization (`Limit.norm_zeroMode_le_analyticMomentSum`).
-- CONSEQUENCE FOR R1: **no radius is spent.** The weight sits on both sides of `lem:P11-sup`, so
-- dividing by it at the single point `eta` returns the FULL rate: `hf0dec` holds at cleanLD's own
-- `lam0`, not at some `lam0' < lam0`, and R1's radius budget has nothing to reserve here. What
-- the embedding costs is the ORDER (`d < 2q`, plus one extra moment order for the gradient leg of
-- `hG0bd`), so cleanLD's `M0` is this file's `q + 1`.
-- TWO THINGS R1 AND R2 STILL OWE. (i) `hlam1 : P.lam1 < lam0` is an added hypothesis with no
-- counterpart in `thm:MV`'s list, and it is unavoidable: `hG0bd` wants a Gevrey budget at the
-- SOLUTION's radius `lam1`, and exponent-1 analytic decay at radius `lam0` dominates
-- Gevrey-`sstar` decay at radius `lam1` only for `lam1 < lam0`. Placing it in the parameter
-- budget is R1's job. (ii) The coefficient family is CARRIED with its naming equation (at two
-- levels, `Limit.AnalyticMomentDatum.hvel`), on `IsVelocityMomentFamily`'s own landed convention,
-- not constructed from a physical `f^0` by mixed Fourier transform; that construction is the
-- remaining half of `MATH-MAIN-equilibrium-public-bridge`, which this packet NARROWS rather than
-- closes.
-- Four files on the item seams: `Embedding.lean` (item 1), `Datum.lean` (item 2),
-- `Constants.lean` (items 3 and 5), and the headline shell (items 4 and 6).
import LandauDamping.Limit.EquilibriumBridge.Embedding
import LandauDamping.Limit.EquilibriumBridge.Datum
import LandauDamping.Limit.EquilibriumBridge.Constants
import LandauDamping.Limit.EquilibriumBridge

-- R3 follow-up: THE VACUITY RISK ON THE R3 BRIDGE, CLOSED (blueprint
-- `_formalization/r3_physical_datum_bridge.blueprint.md`, item 1).
-- `Limit.equilibriumClass_of_analyticMomentDatum` was conditional on `Limit.AnalyticMomentDatum`,
-- which nothing in the tree inhabited -- so the public bridge could have been vacuously true, the
-- same failure mode `Limit/AdmissibleWitness.lean`'s own docstring warns about.
-- `Limit.analyticMomentDatum_gaussian` supplies all four fields at the landed Gaussian moment
-- family, at EVERY order `q` and EVERY radius `0 <= lam0` (a Gaussian beats every
-- exponential-linear weight, so no radius is reserved), and
-- `Limit.gaussianMomentFamily_zero_zero_ne_zero` is the nondegeneracy. `hreg` -- the `S3RegX`
-- bundle for `e^{lam0<eta>}` times a Gaussian, the field R3 could not supply -- is Leibniz against
-- the LANDED weight-derivative bound
-- `CylinderFourier.norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le` (which bounds
-- `d^delta Psi` by `Psi` itself) over `GaussianTails.lean`'s `L1 cap L2` tails.
-- `SmallGaussian.lean` finishes the job on the CONJUNCTION: the constructor also wants cleanLD's
-- smallness `physicalMomentSum <= delta0 <= bridgeDelta0`, which the all-zero family satisfies
-- trivially, so the witness above alone left "non-vacuous but possibly only degenerately so".
-- `physicalMomentSum` is homogeneous of degree one, so scaling the Gaussian family by
-- `bridgeDelta0 / (1 + physicalMomentSum ...)` lands the sum AT the threshold with the zeroth
-- moment still nonzero: `Limit.nonempty_equilibriumClass_nondegenerate`.
-- WHAT DID NOT LAND: the general "for every smooth `f0`" construction (blueprint item 2), so
-- `MATH-MAIN-equilibrium-public-bridge` is narrowed a second time, not closed. Its residual is now
-- exactly the source's QUANTIFIER, with no vacuity component left.
import LandauDamping.Limit.EquilibriumBridge.GaussianTails
import LandauDamping.Limit.EquilibriumBridge.PhysicalDatum
import LandauDamping.Limit.EquilibriumBridge.SmallGaussian

-- R3 closeout: THE QUANTIFIER, CLOSED (blueprint
-- `_formalization/r3_schwartz_bridge.blueprint.md`, items 1-7). `thm:MV` quantifies over a
-- physical equilibrium `f^0` of `v`, which the human author's locked semantic decision 10
-- (`_formalization/main_theorem_repairs_handoff.md`, 2026-09-04) reads as SCHWARTZ-CLASS rather
-- than merely `C^infty`. `Limit.analyticMomentFamilyOfSchwartz` BUILDS the velocity-moment family
-- from such an `f^0` by mixed Fourier transform, `Limit.isVelocityMomentFamily_schwartz` PROVES
-- `ass:P07-f0`'s naming equation of it rather than assuming it, and
-- `Limit.equilibriumClass_of_schwartz` is the retyped bridge.
-- WHERE THE SCHWARTZ HYPOTHESIS IS SPENT: exactly one place, `hreg`'s `C^infty` conjunct, through
-- "the Fourier transform of a Schwartz function is Schwartz"
-- (`SchwartzMap.fourierTransformCLM`). `hvel` and `AnalyticMomentDatum.continuousMoment` are
-- quantified over UNBOUNDED multi-index order (`EquilibriumClass.hf0vel`'s own convention), so
-- arbitrarily many `eta`-derivatives of `f^0hat` must exist -- which a merely-`C^infty`,
-- non-decaying `f^0` does not supply, and which is NOT Paley-Wiener.
-- THE ONE RADIUS MARGIN, AND IT IS NECESSARY: the datum is delivered at any `0 <= lam` STRICTLY
-- below the radius `lam0` of cleanLD's displayed `L2` bound. The margin is spent once, in
-- `hreg`'s `L1` leg, and `MomentProfile.lean`'s docstring carries the counterexample --
-- `F(eta) = e^{-lam0<eta>}<eta>^{-(d+1)/2}` is Schwartz with `e^{lam0||eta||}d^alpha F` in `L2` at
-- every order while `e^{lam0<eta>}F` is not in `L1` for `d >= 1`. cleanLD's own
-- `lam0 > lam1 > lam2 > 0` supplies the margin, so nothing downstream is strengthened; recorded
-- as `MATH-R3-hreg-radius-margin`.
-- THE `(2pi)^{|alpha|}` NORMALIZATION IS NOW PROVED, not asserted:
-- `Limit.analyticMomentFamilyOfSchwartz_eq_fourier_moment` identifies the constructed family with
-- `(-2pi)^{|alpha|} 𝓕(v^alpha f^0)` against Mathlib's convention, by iterating
-- `SchwartzMap.lineDerivOp_fourier_eq`.
import LandauDamping.Limit.EquilibriumBridge.MomentProfile
import LandauDamping.Limit.EquilibriumBridge.SchwartzDatum
import LandauDamping.Limit.EquilibriumBridge.SchwartzMoments

-- R3 follow-up: A GENUINE `SchwartzMap` THROUGH THAT INTERFACE (blueprint
-- `_formalization/r3_gaussian_schwartz_connector.blueprint.md`). `SchwartzDatum.lean` retypes the
-- equilibrium hypothesis over a physical `f^0 : 𝓢(R^d_v, C)` and `Parameters/PublicBridge.lean`
-- consumes it, but no `SchwartzMap` TERM had been fed through it -- the nondegenerate witness of
-- `SmallGaussian.lean` lives directly at the Fourier-moment level.
-- `Limit.nonempty_equilibriumClass_at_schwartz_gaussian` closes that: an explicit
-- `SchwartzMap (EuclideanSpace R (Fin d)) C`, nonzero, whose moment family has nonzero zeroth
-- moment, satisfying `hfin`/`hmom`/`hdelta0` of
-- `Limit.equilibriumClass_of_schwartz_of_bound_at_lam0` with NO remaining hypothesis on `f^0`.
-- THE FOURIER NORMALIZATION, PINNED: Mathlib's `𝓕 g(w) = int e^{-2 pi i <v,w>} g(v) dv` makes no
-- Gaussian self-dual at width 1. `fourier_gaussian_innerProductSpace` forces `b = 2 pi^2` for the
-- landed profile `witnessGaussian d eta = e^{-||eta||^2/2}`, hence the physical equilibrium
-- `(2 pi)^{d/2} e^{-2 pi^2 ||v||^2}` -- which is AnalysisBase's `velocityGaussianSchwartz` at the
-- single heat-kernel width `tau = 1/(8 pi^2)`, where `(4 pi tau)^{-d/2}` IS `(2 pi)^{d/2}`, so
-- `Limit.fourier_physicalGaussian` lands on `witnessGaussian` with NO residual constant.
import LandauDamping.Limit.EquilibriumBridge.GaussianSchwartz

-- P15a Layer H-E, the part of `prop:P15a-cauchy-repaired` that is available (blueprint
-- `_formalization/p15a_cauchy_repair.blueprint.md`, items 47-50, gates GATE-H3(B) and GATE-F-bis).
-- `Profile/AlgebraMoment.lean` removes the `alpha = 0` restriction from the five-term bilinear
-- difference and from `eq:P15-diff-eqn` -- the extension P10's item 14 declined as "bookkeeping,
-- not new mathematics" -- so `Limit.diff_hasDerivAt_moment` now holds at every velocity moment.
-- `CauchyRepair/RegSymbol.lean` spends GATE-F-bis: BOTH landed `sigma_eps`-derivative conventions
-- are named, the bracket-gain form (ii) for the `gamma != 0` Leibniz remainders where the
-- `<k,eta>^{-|gamma|}` gain is what pays for the derivative `D_t` costs, and the bracket-dropped
-- form (iii) for `gamma = 0` where the exact cancellation does the work; and it proves item 50,
-- `||Phi . D_t g||_{H^{q_0-1}} <= (1+|t|) . (the product estimate at order q_0)`, the packet's one
-- genuinely new inequality. Items 51-52 are NOT here: they need an eps-uniform mode-sum bound for
-- the REGULARIZED field, which this repository does not have (see `MATH-P15-cauchy-derivloss`).
import LandauDamping.Limit.Profile.AlgebraMoment
import LandauDamping.Limit.CauchyRepair.RegSymbol

-- P18 -- `A3` (the smoothing bound for `S_eps` and `D_t S_eps`) on the COEFFICIENT carrier, at
-- arbitrary velocity-moment budget, plus the closure table for `eq:reg-profile`'s right-hand side
-- (blueprint `_formalization/p18_carrier_smoothing.blueprint.md`, items 1-14). This is the
-- empirical confirmation of GATE G-A (`DEC-GA-carrier`, now closed): the same estimate that
-- `MATH-P16-smoothing-xast` prices at 900-1400 lines on `Xast d M` -- needing a mixed-transform
-- convolution theorem absent from both repositories and from Mathlib -- is here `Finset.Iic`
-- bookkeeping over the landed `Limit.sepsMoment` plus one sharp Gaussian sup bound, because on
-- this carrier the velocity moments are explicit INDICES rather than a weight in the measure.
--
-- Layer A (`Smoothing/GaussianGain.lean`) is the order gain
-- `sigma_eps <= C_N(eps) <k,eta>^{-N}` at the SHARP constant, off
-- `Analysis.rpow_mul_exp_neg_le`; it is the only eps-dependent constant the packet introduces, and
-- `Limit.sobolevNormQ_Seps_le_of_gain` re-derives the landed contraction from it at `N = 0` as a
-- falsifiable consistency check. Layers B (`Smoothing/Term.lean`, `Smoothing/MomentSum.lean`) and
-- C (`Smoothing.lean`) are the two halves of A3: the `S_eps` half is **eps-free**, the
-- `D_t S_eps` half is `O(1/eps)`, and the eps enters at exactly ONE summand of the moment Leibniz
-- expansion -- `gamma = 0`, the only one whose symbol carries no derivative and hence no bracket to
-- spend. Any wording that calls A3 eps-free on this carrier without the `D_t` qualification is
-- false. GATE G-C was answered `N = 1` (`MATH-P18-sepsMoment-gain-N`).
--
-- Layer D (`ClosureTable/FieldFactor.lean`, `ClosureTable.lean`) is `run_acceleration.md` 1.1's
-- closure table as Lean rather than prose, so that P20 starts from a machine-checked statement: the
-- vector field of `eq:reg-profile` is QUADRATIC in `||b||_{X_low(q)}` and consumes `q+1` of the
-- EQUILIBRIUM only, the `b` side collapsing `q+1 -> q` through the `N = 1` Gaussian gain. That is
-- the favourable resolution of the blueprint's risk P18-R2. `Limit.ShearSummable` is an INPUT
-- there and is discharged nowhere except at the zero field (`MATH-P18-shearsummable-reg`).
import LandauDamping.Limit.ClosureTable

-- P16a -- the concrete instantiation layer for `ImportedRegularizedEstimates`. Five modules,
-- in dependency order, plus the linearity theory of the coordinate derivatives they need.
--
-- `Base/CoordSobolev/Linearity` is the engine: it generalizes `coordDerivX` to a directional
-- derivative `dirDeriv`, from which the `C^infty`-closure, additivity, homogeneity and the norm
-- axioms of `phaseSupSobolevNorm` all follow by one CLM-commutation lemma. It is
-- domain-agnostic and travels with the `M-batch`/`M-4-pile` promotion of the `CoordSobolev`
-- layer. Smoothness is not optional there: `coordDerivX` is a junk-tolerant `fderiv`, so
-- additivity of `iteratedPhaseDeriv` -- and hence the triangle inequality for
-- `phaseSupSobolevNorm` -- is FALSE without it.
import LandauDamping.Base.CoordSobolev.Linearity
-- `Concrete/Carrier` closes the carrier/coefficient seam (`MATH-torus-instance`), so that
-- `Aalpha` lands in `CylinderL2 d d` on the nose and the `hF` idiom of `Gevrey/CarrierDomination`
-- becomes `rfl`. `Concrete/Recovery` then builds the physical recovery as the plain
-- INCLUSION of a.e.-classes `L^2(P_M mu) -> L^2(mu)` -- gate G3 branch (P-A). It was briefly
-- the source's inverse Gevrey multiplier `m(D)^{-1}` (branch (P-B), 2026-08-21) and was
-- reverted the same day: a nontrivial frequency multiplier does not commute with
-- multiplication by the field, which makes the skew bridge of `Concrete/Quadratic`
-- unsatisfiable. `DEC-7` stays OPEN and the semantic content of `m(D)^{-1}` is outside this
-- packet; nothing downstream consumes it, the project's Gevrey propagation living entirely
-- in `Gevrey/**`.
import LandauDamping.RegularizedVP.Concrete.Carrier
import LandauDamping.RegularizedVP.Concrete.Recovery
-- `Concrete/FieldSpace` makes `W^{N,infinity}_{z,v}` a genuine normed space; `Concrete/Section`
-- is the measurable section of the `2*pi`-cover (gate G4(b)); `Concrete/Product` builds A4 and
-- `Concrete/Field` builds the field functional with A1/A2.
import LandauDamping.RegularizedVP.Concrete.FieldSpace
import LandauDamping.RegularizedVP.Concrete.Section
import LandauDamping.RegularizedVP.Concrete.Product
import LandauDamping.RegularizedVP.Concrete.Field
-- `Concrete/Continuity` proves B3' -- joint continuity of the vector field in the INTEGRAL `X_*`
-- norm -- by dominated convergence, after the sup-norm form was found false
-- (`MATH-P16-feps-continuity`). `Concrete/Ceiling` supplies the `L^2` ceiling: when the transport
-- term vanishes (which is what lets the P16a headline be reached without the skew cancellation)
-- and, since P16b items 35-36, for ANY bundle given the skew bridge -- that second half is
-- `DEC-8`, closed, over `AnalysisBase`'s new one-sided energy identity
-- `AbstractODE.normSq_hasDerivWithinAt`. `Concrete/Assemble` then builds the bundle term
-- and lands `regularizedVP_linearized_gwp`: the P00 headline for the linearized regularized
-- profile equation, with no bundle hypothesis and no `hL2ceil` hypothesis.
import LandauDamping.RegularizedVP.Concrete.Continuity
import LandauDamping.RegularizedVP.Concrete.Ceiling
import LandauDamping.RegularizedVP.Concrete.Assemble
-- `MATH-P16-nondegeneracy`, closed. `Concrete/SingleMode` builds the `M = 0` single-mode carrier
-- witness -- a prescribed coefficient family realized through `Fcyl.symm` -- and proves its
-- concrete field nonzero at EVERY point; `Concrete/Nondegeneracy` reads that at the bundle, so
-- `linearizedBundle` is provably not the `scatteringData_zero`-style vacuous instance.
import LandauDamping.RegularizedVP.Concrete.SingleMode
import LandauDamping.RegularizedVP.Concrete.Nondegeneracy

-- Phase 4 P16b -- the quadratic term's three inputs. `Concrete/Smoothing` builds the honest
-- smoothing operator `S_eps` on the carrier and proves A3 (`lem:P00-Smap`) -- at budget `M = 0`
-- only, where the carrier's polynomial velocity weight is trivial and `S_eps` is a bounded mixed
-- Fourier multiplier; general `M` needs a velocity-fibre bridge that exists in neither repo nor
-- in Mathlib, which is `MATH-P16-smoothing-xast`. `Concrete/IBP` turns the integration-by-parts
-- GATE `ShiftedDivIBP` into a THEOREM, and in doing so retires `VDecayFlux` as a necessary input:
-- Mathlib's whole-space IBP at `g = 1` needs two integrability conditions and NO decay
-- hypothesis, so the source's own `MISSING_HYPOTHESIS` was not needed for that step.
-- `Concrete/ContinuityQuadratic` is B3' with BOTH slots of the tame product moving, which is what
-- the quadratic term needs and the fixed-slot version of `Concrete/Continuity` does not cover.
import LandauDamping.RegularizedVP.Concrete.Smoothing
import LandauDamping.RegularizedVP.Concrete.IBP
import LandauDamping.RegularizedVP.Concrete.ContinuityQuadratic
-- `Concrete/Quadratic` assembles them into `quadraticBundle`: a term of
-- `ass:P00B-imported-estimates` with a GENUINE, injective `S_eps`, so `NL_eps` is the full
-- `eq:reg-profile` right-hand side and not just its linear part. Stage 7's existence machinery is
-- generic over any such term, so `regularizedVP_quadratic_gwp` is pure assembly -- conditional
-- only on the skew-bridge datum (`MATH-P16-seps-smooth-lift`), since `DEC-8` now derives the `L^2`
-- ceiling from it. Two disclosed narrowings: budget `M = 0`, and the inclusion `physRep` in place
-- of the Gevrey recovery -- see that module's docstring for why each is forced.
-- `Concrete/QuadraticNondegeneracy` closes HALF of `MATH-P16-quadratic-nondegeneracy`: `Feps != 0`
-- for the quadratic bundle, which is now a wrapper over P16a's witness because both bundles share
-- the one recovery. `NL_eps != 0` stays open -- `L1 + L2` with both summands nonzero does not give
-- `NL_eps != 0`, and no `L^2`-independence machinery exists here.
import LandauDamping.RegularizedVP.Concrete.Quadratic
import LandauDamping.RegularizedVP.Concrete.QuadraticNondegeneracy
-- `Concrete/SkewBridge` builds the per-time skew-bridge datum `L2SkewBridgeData` from the analytic
-- inputs that stay open, and in doing so closes the SECOND obstruction of
-- `MATH-P16-seps-smooth-lift`: the triple `hf_rep`/`hL2_eq`/`htransport` was UNSATISFIABLE while
-- `physRep` was a nontrivial Fourier multiplier, and is coherent now that it is the inclusion.
-- Six of the structure's twelve fields are derived (`hu_per`, `hF_smooth`, `hdivfree`, `hIBP`,
-- `htransport`, `hL2_eq`); the residual is the smooth `2*pi`-periodic representative of
-- `S_eps A_0 f(t)` that nothing supplies, plus realness of the field (`MATH-P08-Wreal`,
-- `MATH-P08-conjsym-open`) and the integrability package.
import LandauDamping.RegularizedVP.Concrete.SkewBridge

-- P20 -- local existence for `eq:reg-profile` on the coefficient carrier, at fixed `eps > 0`.
-- Nineteen modules under `Limit/Existence/` in this packet's own layers (P20a Part C's
-- `Extend.lean` and `Continuation.lean` are the last two); the P20b hierarchy below adds fourteen
-- more there plus seven under `Existence/Gevrey/`, and the P20 barrier packet twenty under
-- `Existence/Barrier/` (thirteen at order `0`, plus the seven of the graded layer) --
-- thirty-three directly under `Existence/`, ten under `Existence/Gevrey/` and twenty under
-- `Existence/Barrier/` today.
-- THIS IS THE PACKET THAT CONSTRUCTS A SOLUTION: before
-- it, the only inhabitants of `Limit.RegProfileSolution` were the zero datum and the stationary
-- zero-mode family, both of which generate NO field, so the equation degenerated to `d_t a = 0`.
--
-- Layer A (`Existence/FiniteMode.lean`) is the finding that reprices the whole packet:
-- `FieldTrace.Pieps` is a SHARP cutoff, so the regularized field has FINITE mode support, so
-- (i) `Limit.ShearSummable` at the regularized field is unconditional
-- (`Limit.shearSummable_reg`, no hypothesis on the datum -- this discharges
-- `MATH-P18-shearsummable-reg` on the regularized side) and (ii) `GATE-E`'s term-by-term
-- differentiation license is a THEOREM (`Limit.regQuadComm_of_reg_field`,
-- `Limit.gradVComm_of_reg_field`), which restates `MATH-P10-shear-momentderiv` to the
-- unregularized side only. `Limit.iteratedCoordDerivX_finset_sum` is the one new general lemma
-- (`PROM-P10-coordderiv-linear`'s batch).
--
-- ⚠ The contraction runs in a POINTWISE WEIGHTED ENVELOPE (`Limit.EnvBound`), not in
-- `Limit.xlowNorm`. That is a deviation from the blueprint's Layers B/C and it is FORCED, twice
-- over: the `Jeps`-side regularity slots of `Limit.regField_modeSums_le` rest on a `Jeps`
-- convolution calculus this repository deliberately retired (`FiberSobolev/ConvSmoothness.lean`'s
-- disposal note, priced there at 400-600 lines), and the `X_low` route to `henv`'s Duhamel step
-- needs Minkowski's INTEGRAL inequality, which Mathlib does not have. The envelope needs neither:
-- `Limit.norm_fieldCoeff_le_of_envBound` consumes the envelope alone, and
-- `Limit.envBound_intervalIntegral` moves the weight inside the time integral because it is a
-- constant there. Registered as `MATH-P20-envelope-not-xlow`.
--
-- Layers B'/C (`Existence/Envelope*.lean`, `Existence/Rhs.lean`) are the closure table in that
-- envelope: ball and Lipschitz forms, with the two `eps > 0`-only mechanisms the blueprint
-- identified -- `Pi_eps`'s finite support (no lattice decay needed anywhere) and
-- `Limit.bracket_mul_sepsSymbol_le` (the Gaussian symbol pays back the order `D_t` spends, at the
-- price `eps^{-1}`). Layer D (`Existence/Class.lean`, `Continuity.lean`, `Picard.lean`) is the
-- iterate class `Limit.RegIterZero` -- envelope, time-Lipschitz, fibrewise continuity, and NOTHING
-- ELSE -- and the proof that the Duhamel map preserves it. Layers E/F
-- (`Existence/Moments.lean`, `Local.lean`, `LocalExistence.lean`, `SolutionOn.lean`) are the
-- moment family (`hvel` is FREE by construction), the fixed point, `eq:reg-profile` at `alpha = 0`
-- as a two-sided `HasDerivAt`, its nondegeneracy, and `Limit.RegProfileSolutionOn`.
--
-- ⚠ `heqn` at `alpha != 0` is NOT delivered. `Existence/Interchange.lean` is GATE P20-B's
-- DISCRIMINATOR, run per `DEC-P20-moment-construction`, and its verdict is that the analytic steps
-- of blueprint item 35 all close -- the `d_eta`/`int dt` interchange
-- (`hasFDerivAt_intervalIntegral_of_uniform_deriv_bound`), the shear fibre's smoothness
-- (`contDiff_shearDot_reg_fibre`), the identification AT EVERY `alpha` AT ONCE
-- (`iteratedCoordDerivX_regQuad_momentOf`) and the derivative's passage to the limit
-- (`hasFDerivAt_limit_of_uniform_deriv_convergence`) -- while their shared INPUT does not:
-- `ContDiff` velocity fibres for the constructed solution, i.e. a per-order envelope hierarchy on
-- `Limit.RegIterZero`. The equation cannot supply it (`eq:reg-profile` is transport-type in `eta`
-- with no smoothing; `J_eps` acts on the field, at the single point `eta = t.k`), so it must be
-- propagated. Consequence for the cost model: branch (B-beta)'s advertised saving over (B-alpha) --
-- avoiding the hierarchy -- does not exist, but the hierarchy is needed as regularity INPUT rather
-- than as `alpha`-by-`alpha` proof effort. Layers G and H stay out of scope.
--
-- GATE P20-B was then resolved to branch (B-gamma) by the human: `Limit.RegProfileSolution`'s
-- `hvel`/`heqn` now quantify over the FINITE `multiIndexLeDeg d (floor P.m)` via the new
-- `Limit.IsVelocityMomentFamilyOn`. A deliberate edit to a landed audited structure, disclosed in
-- the module docstrings, in three `alignment:` divergences and on
-- `DEC-P20-moment-construction`. Measured blast radius: five declarations across four files
-- (`Profile/{Solution,Mild,Algebra,AlgebraMoment}.lean`) plus `Existence/SolutionOn.lean`;
-- `Profile/{Volterra,QuadMoment}.lean` and `ScatteringData.lean` needed NO code change, which the
-- blueprint's own (B-gamma) scope had not predicted. `Existence/MomentEnvelope.lean` is the
-- per-order envelope calculus the truncated hierarchy runs on -- `S_eps`'s moment family at every
-- order (`eps`-FREE) and the composite `D_t S_eps` at the SAME `q0`, with the whole
-- `eps`-dependence isolated in one Leibniz summand
-- (`abs_dtSymbol_mul_abs_sepsDerivSymbol_le`, the module's content).
--
-- ⚠ `heqn` at `alpha != 0` is STILL not delivered, and the truncation moved the residual rather
-- than removing it: what remains is the IDENTIFICATION of `d_eta^alpha` of the vector field with
-- its `alpha`-th moment form, whose landed route consumes `ContDiff R inf` (all orders at once)
-- and whose finite-order replacement needs the `coordDerivX` fold to commute -- itself a
-- smoothness fact. `DEC-P20-moment-construction`.
import LandauDamping.Limit.Existence.MomentEnvelope

-- Layer F's uniqueness and Layer H's assembly. `Existence/Uniqueness.lean` is blueprint item 38,
-- and it is the one place where the envelope's being a `Prop` rather than a norm costs NOTHING:
-- there is no Gronwall and no supremum, because the CONTRACTION supplies uniqueness directly --
-- the difference of two Duhamel solutions admits an envelope bound, the Lipschitz estimate
-- improves it by the factor `theta = L(T).r <= 1/2`, and a quantity bounded by `theta^n . D` for
-- every `n` is zero. (`Limit.sqXlow_le_gronwallBound`, the landed harness, is stated in
-- `xlowNorm`, which the constructed solution is not controlled in --
-- `MATH-P20-envelope-not-xlow`.)
import LandauDamping.Limit.Existence.Uniqueness

-- `Existence/Glue.lean` is GATE P20-A branch (A-i)'s global headline at `alpha = 0`: a coherent
-- exhausting family of local solutions glues to ONE field on all of `R` satisfying
-- `eq:reg-profile` at every `t` as a two-sided derivative, and coherence is NOT an extra
-- hypothesis -- `glue_coherent_of_unique` derives it from `duhamel_unique_long`.
--
-- ⚠ P20a Parts A+B (`DEC-P20a-window-parameterization` branch (A-i), GATE P20a-B branch (B-i)).
-- The whole `Limit/Existence/` Picard surface is now BASE-TIME GENERAL: `RegIterZero q0 S L t0 r`,
-- `PicardSetup d eps q0 t0 r T ...`, `duhamelMapZero eps W f0 t0 c_in`,
-- `picardIterZero eps W f0 t0 c_in`, `picardLimitZero eps W f0 t0 c_in`, all on the window
-- `[t0 - r, t0 + r]`. The single landed `T` was carrying THREE roles that coincide only at base
-- time `0` -- the ABSOLUTE bound the shear's envelope constants grow with, the ELAPSED bound the
-- Duhamel integral contributes, and the window itself -- and separating the first two (`hwin :
-- |t0| + r <= T`) is the whole content: collapsing them makes the elapsed time inside the window
-- up to `2r`, which confines the base point near `0` and buys nothing. Every landed statement is
-- the present one at `(t0, r, T) := (0, T, T)`, so no fidelity verdict changed.
--
-- ⚠ AND a defect in landed, audited work, repaired here. `picardSetup_all_horizons_degenerate`
-- PROVES that the landed global headline's hypothesis (`P : forall n : N, PicardSetup d eps q0 n
-- ...`) is satisfiable only at the zero datum over the zero equilibrium once `1 <= d`: `hcontr`
-- reads `L(n).n <= 1/2` with `L` growing in the horizon and `shearEnvConst >= 1`
-- (`one_le_shearEnvConst`), so the Archimedean property forces `Sf0 = S = Sin = 0` and then
-- `c_in = 0`, `f0 0 = 0`. `glue_coherent_of_unique` and `exists_global_regProfileRhsZeroSolution`
-- are restated against the base-point-uniform STEP FAMILY of `exists_picardSetup` -- one step
-- length per absolute horizon -- which `exists_stepFamily` shows is inhabited at every datum.
-- Recorded as `MATH-P20a-global-headline-vacuous`.
--
-- ⚠ Here the exhausting family is still HYPOTHESIZED, not continued; P20a Part C (the two modules
-- below) constructs it and `exists_global_regProfileRhsZeroSolution` becomes the ASSEMBLY STEP
-- rather than the headline. Note that a big ball cannot substitute for continuation:
-- `PicardSetup.hball` reads `Sin + C(T)(S).r <= S` with `C(S) ~ S^2` for a QUADRATIC
-- nonlinearity, so NO choice of `S` satisfies it at large elapsed time.
--
-- ⚠ AND a SECOND defect in landed, audited work, repaired 2026-08-28 (GATE P20-A branch (A-i),
-- `DEC-P20-barrier-horizon-uniform`). The barrier `B` was a single real bound BEFORE the horizon --
-- one envelope ball on every finite window at once -- while `eq:P00-continuation`'s constant GROWS
-- with the horizon, so the landed hypothesis was a strictly stronger theorem than the source
-- proves, dischargeable nowhere in the tree but at `W = 0`. It is now a monotone `B : R -> R` read
-- at the horizon, with `exists_global_regProfileRhsZeroSolution` concluding
-- `EnvBound q0 (B (glueIndex t)) (C t)`. `glue_solves` needed NO change (it was already graded, and
-- both call sites had been defeating that with `Sn := fun _ => B`), and `envBound_glue_of_barrier`
-- is no longer used here -- `glue_solves`' own second conjunct is the conclusion.
-- `exists_stepFamily_all_radii` and `glue_coherent_of_unique_graded` are the graded forms;
-- `exists_stepFamily`, `glue_coherent_of_unique` and `envBound_glue_of_barrier` are RETAINED at
-- their horizon-uniform statements, as specializations, because `Existence/Gevrey/` still consumes
-- them (regrading those is deferred, same entry). `Existence/ContinuationHi.lean` used to consume
-- the first two and no longer does: its own regrading, 2026-08-28, moved it onto the graded forms.
import LandauDamping.Limit.Existence.Glue

-- P20a Part C (GATE P20a-D, approved as structured) -- CONSTRUCTING the exhausting family, which
-- is what `MATH-P20-basetime-picard` blocked on. `Existence/Extend.lean` is the stitching
-- apparatus: `stitch u wm wp rho` glues a solution on `[-rho, rho]` to two local solutions hung on
-- its ends, `regIterZero_stitch` keeps it in the iterate class and `duhamel_stitch` keeps the
-- Duhamel identity FROM 0 across both junctions. The two matching hypotheses `wp rho = u rho`,
-- `wm (-rho) = u (-rho)` are what make the overlaps CLOSED, so the integrand is rewritten by
-- `intervalIntegral.integral_congr` with no null-set argument anywhere.
--
-- ⚠ `regIterZero_stitch`'s `hlip` is the one substantive field: the three pieces must share ONE
-- Lipschitz constant, and they do only because every piece produced at a common ABSOLUTE horizon
-- `T` carries `L = rhsEnvConst d heps q0 T C_W Sf0 S`, which does not move with the base time.
-- That is a payoff of GATE P20a-A branch (A-i) over (A-ii), where the constant follows the base
-- point and the pieces would not share it.
--
-- `Existence/Continuation.lean` iterates. `exists_duhamel_extend` consumes the a-priori barrier
-- TWICE -- once to know the junction data `u (+-rho)` lie inside it, once on the STITCHED field to
-- pull its envelope from the ball radius `B + 1` back down to `B` -- and the second use is what
-- makes the induction close: without it the radii would be `B, B+1, B+2, ...` and no fixed step
-- family would serve. `exists_duhamel_radius` iterates to radius `j.r`, `exists_duhamel_on_Icc`
-- to any radius via `j := ceil (rho/r)`, and `exists_family_regProfileRhsZeroSolution` runs the
-- local theory at absolute horizon `T := n + 1` for each `n : N` (there is room for the last step
-- because `exists_picardSetup` returns `r <= 1`).
--
-- `exists_global_regProfileRhsZeroSolution_of_barrier` is now THE HEADLINE: one field on all of
-- `R` satisfying `eq:reg-profile` at `alpha = 0` at every `t`, from the BARRIER ALONE. Exactly one
-- hypothesis remains where two stood (`MATH-P20-apriori-barrier`); `MATH-P20-basetime-picard` and
-- `DEC-P20a-partC-checkpoint` close here. ⚠ As of 2026-08-29 that last hypothesis is DISCHARGED:
-- `Barrier/Main.lean`'s `barrier_regProfileRhsZero` fills the slot and
-- `Barrier/Unconditional.lean`'s `exists_global_regProfileRhsZeroSolution_unconditional` is the
-- barrier-free instance. The `_of_barrier` form stays, because it is the general statement.
--
-- ⚠ The barrier is HORIZON-GRADED here too (GATE P20-A branch (A-i), 2026-08-28): `B : R -> R`
-- monotone, `hbarrier` concluding `EnvBound q0 (B sigma)`, the datum inside `B 0`, the headline
-- concluding `EnvBound q0 (B (glueIndex t)) (C t)`, and `barrier_of_zero_potential` discharging the
-- graded shape at `W = 0` exactly as before. `exists_duhamel_extend`/`_radius`/`_on_Icc` keep a
-- SINGLE real -- the graded barrier's value at their own absolute horizon `T` -- and merely
-- restrict `hbarrier` to `sigma <= T`, a weakening of the hypothesis and hence a strengthening of
-- those three. The family member at horizon `n` is built at `B (n + 1)` and then sharpened back to
-- `B n` by one further application of the graded barrier to the solution just built.
--
-- ⚠ The barrier's quantified `w` is REGULARITY-QUALIFIED here too (GATE P20-C branch (C-i),
-- 2026-08-28): `hbarrier` additionally asks `w` for continuous velocity fibres on `[-sigma, sigma]`
-- and interval-integrability of `regProfileRhsZero ... (w s)` from `0` there, alongside the Duhamel
-- identity. The landed form quantified over an ARBITRARY `w` with no measurability, continuity,
-- integrability or a-priori finiteness -- under which the Duhamel identity does not even mean what
-- it says, since Lean's `int_0^t` returns `0` on a non-integrable integrand and a `w` integrable at
-- some `(k, eta)` and not at others satisfies it with junk. Two added conjuncts on a hypothesis is
-- a strict WEAKENING of that hypothesis, so every one of these five declarations is strictly
-- STRONGER than its landed version and nothing in any conclusion moved. The blueprint's "both call
-- sites can supply what is missing, at no cost" was checked by doing it, and it holds: all three
-- applications (two inside `exists_duhamel_extend`, one inside
-- `exists_family_regProfileRhsZeroSolution`) have a `RegIterZero` class already in hand, whose
-- `hfib` field IS the first conjunct and whose membership feeds
-- `intervalIntegrable_regProfileRhsZero` for the second -- and inside the family the two facts
-- supplied are literally the family's own third and fourth conclusion clauses.
-- `barrier_of_zero_potential` proves the stronger shape ignoring both
-- (`DEC-P20-barrier-regularity-hypotheses`). `Glue.lean` is NOT touched by this gate: its
-- `hbarrier` is a different proposition with the same nickname -- the already-constructed family's
-- per-member envelope bound, which quantifies over nothing.
--
-- ⚠ And it carries an A-PRIORI LOCAL ENVELOPE BOUND (GATE P20-C branch (C-i'), 2026-08-29), the
-- third and last refinement of `hbarrier` and the one that makes it PROVABLE: a further conjunct
-- `exists S, forall t in [-sigma, sigma], EnvBound q0 S (w t)`, with `S` absent from the
-- conclusion -- the Lean transcription of the source's standing `f_eps in C([0,T]; X_*)`. C-i's
-- two slots do not supply it and cannot: both are pointwise in `(k, eta)`, so
-- `Limit.envSup q0 (w .)` is lower semicontinuous but need not be locally finite, and the openness
-- half of a continuous induction has no input. As with C-i, a further conjunct strictly weakens the
-- hypothesis and strictly strengthens all six declarations, and nothing in any conclusion moved.
-- The "free at all three call sites" claim was verified by doing it and HELD: each application has
-- a `RegIterZero` in hand whose `henv` field IS the slot (at `S := B + 1` inside
-- `exists_duhamel_extend`, at `S := B (n + 1)` inside `exists_family_regProfileRhsZeroSolution`,
-- where it is the member's own returned bound), and `barrier_of_zero_potential` proves the
-- stronger shape ignoring it. `DEC-P20-barrier-local-boundedness` closes here.
import LandauDamping.Limit.Existence.Continuation

-- P20b Part A, Layers I2-I4 -- the ETA-DERIVATIVE HIERARCHY, up to the graded Picard setup.
-- `Existence/MomentRhs.lean` + `MomentRhsLip.lean` are Layer I2's per-order closure table: the
-- landed `Rhs.lean`/`EnvelopeLipschitz.lean` close the envelope at the multi-index `alpha = 0`,
-- these close it at EVERY `alpha`. Nothing there is a new estimate (blueprint 0.2/0.9) except one
-- necessary sharpening, `envBound_dtMoment_sepsMoment_lower`: the landed `hR` hypothesis is
-- over-strong for a GRADED budget because `beta - Pi.single i 1` is truncated `N` subtraction, so
-- at an `i` with `beta i = 0` it demands the one-step-lower parameter dominate the budget at the
-- SAME total order -- which would put an order-dependent factor on the TOP-order coefficient and
-- make "one horizon serves every order" false. `MomentIdent.lean` is Layer I2's identification,
-- the whole of what `DEC-P20-moment-construction` named: `d_eta^beta` of the `alpha = 0` vector
-- field IS `i^{|beta|}` times the vector field at index `beta`, a composition of two already-landed
-- general-`alpha` halves.
--
-- `Existence/Budget.lean` + `BudgetRec.lean` are Layer I3. The collapse `C_rhs(beta) <= Top .
-- Shat(|beta|) + Low(|beta|) . Shat(|beta|-1)` with **`Top` independent of the order** is what lets
-- the budget be a plain `Nat.rec` on the TOTAL order (blueprint 0.3, the largest simplification of
-- the planning pass: one previous value, monotone by `max`, no well-founded recursion over
-- `Fin d -> N` and no factorial ansatz). `momentBudget_ball` is the content of "one horizon serves
-- every order", and under the base-time generalization it says something sharper: the smallness is
-- on the ELAPSED radius at a FIXED absolute horizon, so one budget serves every order AND every
-- base time sharing `T`. There IS one new smallness condition (`htop`, blueprint 0.4): the graded
-- top constant carries an extra `<T>` from `abs_dtSymbol_mul_abs_sepsDerivSymbol_le`'s `gamma != 0`
-- branch, invisible at order zero, so the landed `PicardSetup` does NOT suffice.
--
-- `Existence/HiClass.lean` + `HiSetup.lean` are Layer I4. `RegIterHi` is the landed `RegIterZero`
-- graded, with `hsm` (`ContDiff R inf` of every velocity fibre) PREPENDED and `hfib` DERIVED -- one
-- field fewer, not one more. `MomentData` records what the landed admissibility classes do not
-- supply: of its eight fields `EquilibriumClass`+`InitialClass` give two outright and one after
-- dividing out the Gevrey weight, and the all-order POINTWISE velocity-moment envelopes are added
-- hypotheses (GATE P20b-B; the source states them in `L^2` for every `N`, and its datum class
-- `def:P00-Xast` only up to order `M`). `exists_picardSetupHi` is the non-vacuity theorem, in the
-- `exists r, forall t0` order, with two further minimands beside the landed two: `PicardSetupHi`
-- carries the graded order-`0` ball condition `hzero` and `hone : 1 <= S0` as FIELDS (a disclosed
-- addition to blueprint item 24's three), so that no consumer of items 26-38 gains a hypothesis.
--
-- `Existence/HiParam.lean` is Layer I4's last item (23) and the packet's flagged risk R-A3: the
-- per-order time-continuity of the Duhamel integrand, which had NO landed general-`beta`
-- counterpart -- `Existence/Continuity.lean`'s two `continuousOn_*_time` lemmas are
-- hard-specialized to `alpha = 0` (through `gradVCoeff_zero_apply` and through
-- `regQuadMoment ... 0 = regQuad ...`). What generalizes verbatim, as the blueprint predicted, is
-- the `hlip`+`hfib` decomposition, landed at index `beta` as `RegIterHi.continuousOn_comp`. The
-- general-`beta` re-run is SHORTER than the landed pair, because factoring the shear out
-- (`continuousOn_shearDot_time`, one lemma for both terms) removes the duplicated `Finset`-sum
-- bookkeeping, and because continuity along the shear path needs no `dtSymbol_shift`.
--
-- `Existence/HiPicard.lean` + `HiContract.lean` are Layer I5. `momentOf_duhamelMapZero` (item 26)
-- is the identity the whole of Part A exists to prove -- the Duhamel formula at EVERY velocity
-- moment -- and it is three landed pieces: additivity of `d_eta^beta` on the two `C^inf` summands,
-- the naming predicate on the datum, and item 5 moving `d_eta^beta` through the interval integral
-- at item 23's package, after which item 12 identifies the differentiated integrand.
-- `regIterHi_duhamelMapZero` and `picardIterZero_mem_classHi` then run the graded iteration inside
-- one budget, and the output's Lipschitz budget does not depend on the input's, exactly as at
-- order 0.
--
-- ⚠ Blueprint risk R-A4 FIRED at item 30 and `HiContract.lean` carries the pre-approved repair.
-- The per-order contraction ratio `r . (Top + Low n)` the blueprint states is UNBOUNDED in the
-- order: the Lipschitz constant at order `n` contains the solution budget `Shat(n)` (the
-- differenced FIELD multiplies the un-differenced DATA), and `Shat` grows, so at fixed `r` the
-- ratio exceeds 1 for large `n` and `D(n).theta(n)^i` is not summable in `i`. The repair is the one
-- the blueprint pre-approved: absorb the growth into a second `Nat.rec` budget (`diffBudget`) and
-- keep the ratio a CONSTANT. Realized ratio `3/4` rather than the repair note's `1/2`, because the
-- landed `htop : r . Top <= 1/2` leaves exactly `1/4` of headroom -- disclosed rather than
-- tightening item 24's field. At total order 0 the recursion does not descend, so that branch is
-- the landed `picardIterZero_diff_env` verbatim; that is why no third smallness field is needed.
--
-- `Existence/HiLimit.lean` is Layer I6. `contDiff_picardLimitZero_fibre` is the packet's headline
-- analytic step and the input `DEC-P20-moment-construction` named as missing: the limit's velocity
-- fibre is `C^inf`. Mathlib has no "uniform limit of smooth maps is smooth", so the route runs
-- through the telescoping SERIES and keystone 1
-- (`CoordSobolev.contDiff_tsum_of_iteratedCoordDerivX_le`), whose only summability requirement --
-- in the ITERATE index at each fixed order -- is exactly what item 30's constant ratio delivers.
--
-- Risk R-A6 (getting the VALUE of `d_eta^beta` of the limit, not just its existence) is discharged
-- by a new base-layer lemma landed beside the keystone:
-- `CoordSobolev.iteratedCoordDerivX_tsum_of_iteratedCoordDerivX_le`, its evaluation companion,
-- under identical hypotheses. It is Mathlib's `iteratedFDeriv_tsum_apply` plus the EVALUATION
-- direction of the word/multi-index bridge, and it belongs to the same promotion batch as the
-- keystone.
--
-- `Existence/MomentEqn.lean` is Layer I7 and closes `DEC-P20-moment-construction`:
-- `momentOf_picardLimitZero_hasDerivAt` is `eq:reg-profile` at EVERY velocity moment, as a
-- two-sided `HasDerivAt` on the open window, and `exists_regProfileSolutionOn` assembles a
-- `RegProfileSolutionOn` whose `heqn` field is no longer restricted to `alpha = 0` -- the single
-- field `Existence/SolutionOn.lean` listed as open.
--
-- ⚠ One defect in blueprint item 37, disclosed rather than patched: `RegProfileSolutionOn.hvel`
-- and `.hmeas` are quantified over EVERY real `t`, while `picardLimitZero` off the window is a
-- `Filter.limUnder` junk value of a possibly divergent sequence -- nothing about it is measurable.
-- The item's `a := momentOf (picardLimitZero ...)` therefore does NOT satisfy `hmeas`. The landed
-- field clamps the time into the window (`windowClamp`); on the window, hence on a neighbourhood of
-- every point of `Set.Ico 0 T'`, the clamp is the identity, so `heqn` is untouched and the
-- `hvel`/`hmeas` conclusions are strictly stronger than the item's.
import LandauDamping.Limit.Existence.MomentEqn

-- P20b "Tier 2" (the graded generalization of P20a Part C), File 1 -- `Existence/ExtendHi.lean` is
-- the GRADED stitching apparatus and one graded continuation step (blueprint items Cg1, Cg2, Cg3,
-- Cg5, plus `RegIterHi.mono_radius` which item Cg8 consumes). `Limit.stitch` itself is reused
-- VERBATIM from `Existence/Extend.lean`: it selects among three `R -> MixedCoeffField d d` by
-- comparing `t` to `+-rho` and never mentions a multi-index, and `Limit.momentOf` reads its field
-- at ONE time only, so a field equality `stitch ... t = wm t` transports to every moment at once.
-- The same holds of `envBound_sub_trans`/`envBound_sub_symm`, already generic over
-- `MixedCoeffField d d`, so the junction-insertion algebra needs no graded restatement.
--
-- ⚠ The a-priori barrier is a HYPOTHESIS here too (`hbarrierHi`), order-graded -- the same
-- disclosure `Existence/Extend.lean` already carries (`MATH-P20-apriori-barrier`), and the only
-- one: unlike order-`0`'s `exists_duhamel_extend`, `exists_duhamelHi_extend` is NOT restricted to
-- `alpha = 0` and NOT truncated in `beta`. The graded analogue of order-`0`'s ball radius `B + 1`
-- is the whole budget FUNCTION `Limit.momentBudget d heps q0 r T C_W (B 0 + 1) Sf0 B`, whose value
-- at order `0` is `B 0 + 1`; the blueprint's Cg5 signature wrote `B` in that slot, which no wing
-- produced -- corrected at the landing.
--
-- ⚠ BOTH 2026-08-28 gates reach this file, in their graded form. GATE P20-A branch (A-i): the
-- order-graded `B : N -> R` here is now read as the value at the ABSOLUTE horizon `T` of the
-- bi-graded barrier `B : R -> N -> R` that `Existence/ContinuationHi.lean` carries, so
-- `exists_duhamelHi_extend`'s `hbarrierHi` gains `sigma <= T` -- a weakening of the hypothesis and
-- hence a strengthening of the theorem (`DEC-P20-barrier-horizon-uniform`). GATE P20-C branch
-- (C-i): `hbarrierHi` additionally asks its `w` for SMOOTH velocity fibres (the graded class's own
-- `hsm` field, not mere continuity) and interval-integrability of the order-`beta` right-hand side
-- at EVERY `beta`, ahead of the Duhamel identity; both are free at both applications from the
-- `RegIterHi` already in hand (`DEC-P20-barrier-regularity-hypotheses`). One hypothesis moved the
-- other way: `hf0cont` is now explicit rather than read off `Pp.hdata`, because the first barrier
-- application needs the graded integrability conjunct BEFORE the wing setup exists -- exactly the
-- shape order-`0`'s `exists_duhamel_extend` already had, and free at the sole call site.
--
-- ⚠ AND GATE P20-C branch (C-i') reaches this file, in its graded form (2026-08-29). `hbarrierHi`
-- gained a THIRD conjunct on its quantified `w`, in the same position: `exists S : N -> R, forall t
-- in Icc (-sigma) sigma, forall beta, EnvBound q0 (S (sum_j beta_j)) (momentOf w t beta)` -- an
-- a-priori GRADED envelope on the window, `S` absent from the conclusion, the graded mirror of the
-- slot the order-`0` `hbarrier` gained the same day and the Lean transcription of the source's
-- standing `f_eps in C([0,T]; X_*)`. Its shape is `Limit.RegIterHi.henv` verbatim, which is also
-- why it is free at both applications, at `S := momentBudget d heps q0 r T C_W (B 0 + 1) Sf0 B`:
-- two forwarding `have`s, no new lemma (`DEC-P20-barrier-local-boundedness-graded`).
import LandauDamping.Limit.Existence.ExtendHi

-- P20b "Tier 2", File 2 -- `Existence/ContinuationHi.lean` is the GRADED exhausting family and the
-- graded global headline (blueprint items Cg6-Cg12, plus Cg13, the non-vacuity trio the File-1
-- execution log flagged as owed). `exists_duhamelHi_radius` iterates `exists_duhamelHi_extend` to
-- radius `j*r`, `exists_duhamelHi_on_Icc` reaches any radius below the horizon, and
-- `exists_family_regProfileHiSolution` runs that at absolute horizon `T := n + 1` for every `n` --
-- its second and third conjuncts are exactly GATE P20b-F(F-iii)'s `hgradenv` and `hgradsm`, at
-- every `n`, discharged unconditionally except for the graded barrier.
-- `exists_global_regProfileHiSolution_of_barrier` is the headline: ONE field on all of `R` whose
-- EVERY velocity moment solves `eq:reg-profile` as a two-sided derivative.
--
-- Coherence of the graded family costs nothing (`momentOf_coherent_of_unique`): `Limit.momentOf`
-- reads its field at one time only, so order-`0` coherence -- the landed
-- `Limit.glue_coherent_of_unique_graded`, applied to the family's ZEROTH moment, which literally IS
-- an order-`0` Duhamel family -- is coherence of every moment. No graded analogue of
-- `Limit.duhamel_unique_long` exists or is needed.
--
-- ⚠ The a-priori barrier is the ONE hypothesis (`hbarrierHi`, `MATH-P20-apriori-barrier` one grade
-- up), and it is not vacuous: `barrierHi_of_zero_potential` proves it outright at `W = 0`, so
-- `exists_global_regProfileHiSolution_of_barrier_nonvacuous` applies with no constraint on the
-- datum or the equilibrium beyond `Limit.MomentData`. The Gevrey hypothesis `hgradgev` of
-- (F-iii) is NOT discharged here -- out of scope by GATE 3, `MATH-P20-gevrey-upgrade`.
--
-- ⚠ AND the graded chain's own half of the 2026-08-28 barrier repair lands here (GATE P20-A branch
-- (A-i) + GATE P20-C branch (C-i), `DEC-P20-barrier-horizon-uniform`,
-- `DEC-P20-barrier-regularity-hypotheses`). The barrier is now BI-graded, `B : R -> N -> R`,
-- monotone in each slot, read at the horizon `sigma` AND at the total velocity-moment order; the
-- headline concludes `EnvBound q0 (B (glueIndex t) (sum beta))`. The landed order-only grading
-- asserted one envelope ball on every finite window at once, which `eq:P00-continuation` does not
-- prove. THE ONE STRUCTURAL ITEM is the decoupling: every landed call site passed
-- `D : MomentData d q0 Sf0 B f0 f_in`, so the barrier WAS the datum's own budget; the datum now
-- carries its own `Sin : N -> R` with `hSinB : forall sigma n, 0 <= sigma -> Sin n <= B sigma n`
-- bridging, and `momentBudget`/`gevRhsConst`/`PicardSetupHi` needed no definitional change at all.
-- Because member `n`'s zeroth-moment envelope now moves with the horizon, order-`0` coherence is
-- `glue_coherent_of_unique_graded` fed by `exists_stepFamily_all_radii`; the single-constant
-- `glue_coherent_of_unique` and `exists_stepFamily` are no longer used by this file. GATE C's
-- claim held at all THREE applications of `hbarrierHi` (two in `exists_duhamelHi_extend`, one the
-- envelope sharpening inside `exists_family_regProfileHiSolution`), and
-- `barrierHi_of_zero_potential` proves the stronger shape using neither new conjunct.
--
-- ⚠ AND GATE P20-C branch (C-i') lands here too (2026-08-29,
-- `DEC-P20-barrier-local-boundedness-graded`). `hbarrierHi` carries a third conjunct on its `w`,
-- the a-priori GRADED envelope `exists S : N -> R, forall t in Icc (-sigma) sigma, forall beta,
-- EnvBound q0 (S (sum_i beta_i)) (momentOf w t beta)`, with `S` absent from the conclusion. Free at
-- all three applications, verified by doing it -- but the family's sharpening site is NOT free in
-- the cheap way order `0` turned out to be: `exists_duhamelHi_on_Icc` returns its envelope at the
-- BARRIER, not at the budget, so that site reads the member's own `hclass.henv` instead. A fourth
-- site, the `hbarT` horizon-coarsening lambda, forwards the slot unchanged.
-- `barrierHi_of_zero_potential` proves the stronger shape using none of the three conjuncts.
--
-- ⚠ AND WHAT IT DOES NOT BUY, stated so it cannot be over-read. There is still NO graded analogue
-- of `Limit.exists_global_regProfileRhsZeroSolution_unconditional`, and none can be built from what
-- is landed. `Limit.barrier_regProfileRhsZero` concludes an envelope for the FIELD -- the order-`0`
-- moment alone -- and says nothing at any `beta != 0`; the moments genuinely grow with the order,
-- which is why `hbarrierHi`'s `B` is order-graded. The graded estimate is the P20 blueprint's items
-- 12-20, left unwritten there by design. This repair is that estimate's PREREQUISITE, not a
-- substitute for it (`MATH-P20-apriori-barrier`).
--
-- ⚠ `Existence/Gevrey/FieldsGlobalHi.lean` and `Gevrey/ClosureGlobalHi.lean` consume
-- `exists_family_regProfileHiSolution` and were briefly RED against the (C-i') repair, which landed
-- in those two files' own scope a few hours later: two files, one call site each, one identical
-- application type mismatch, because their own `hbarrierHi` lacked the new arrow. Neither file
-- APPLIES `hbarrierHi` -- both forward it verbatim -- so the repair was a pure signature mirror
-- with no proof-body change and no conclusion moved, and that prediction was VERIFIED by doing it.
-- `Gevrey/ClosureGlobal.lean` was never affected (it consumes the order-`0` glue only). The tree is
-- green again and `DEC-P20-gevrey-chain-red-build-2` is CLOSED.
import LandauDamping.Limit.Existence.ContinuationHi

-- P20b Part B, Layers G1-G2 -- the Gevrey upgrade's analytic atoms, the Gevrey envelope predicate
-- and the three term estimates of `eq:reg-profile` at the Gevrey weight (blueprint items 39-49).
--
-- `Gevrey/Gain.lean` (items 39-41) is pure analysis over the reals: the Gaussian-beats-Gevrey
-- inequality, the stretched-exponential lattice sum and the fibre integral.
-- `Gevrey/Envelope.lean` (items 42-45) is the predicate `Limit.GevBound`, its algebra, and the two
-- data readings -- `gevBound_equilibrium_zero` off `EquilibriumClass`, and `Limit.GevData`.
-- `Gevrey/Terms.lean` (items 46-49) proves that each of `eq:reg-profile`'s two terms carries a
-- Gevrey envelope whose right-hand side uses only Part A's POLYNOMIAL envelope -- which is why
-- Part B needs no Gevrey fixed point.
--
-- ⚠ Two disclosed narrowings, both pre-approved in the blueprint: `Limit.gevBound_datum` is
-- per-mode (`InitialClass.hbddin` has no uniformity in `k`), so the mode-uniform form is carried
-- as `Limit.GevData.hingev`; and `Limit.GevData` covers the truncated range `|alpha| <= floor m`
-- only, the same divergence as item 18's `Limit.MomentData`.
import LandauDamping.Limit.Existence.Gevrey.Terms

-- P20b Part B, Layer G3 -- the a-posteriori Gevrey upgrade of the constructed limit's velocity
-- moments (blueprint items 50-51).
--
-- `Gevrey/Closure.lean` integrates `Gevrey/Terms.lean`'s right-hand-side envelope along item 35's
-- Duhamel identity: `gevBound_intervalIntegral` is the Gevrey twin of the landed
-- `Limit.envBound_intervalIntegral` (the weight is a constant in the integration variable, which is
-- the ONLY property the proof uses), and `gevBound_momentOf_picardLimitZero` reads the result back
-- as `Gev(a_alpha(t)) <= G_in + |t - t0| * C_gev(T, alpha)` -- affine in the ELAPSED time against
-- an ABSOLUTE-horizon constant, with no fixed point and no smallness condition.
--
-- ⚠ One disclosed deviation, pre-approved and recorded on `DEC-P20b-gevrey-gradient-radius`:
-- blueprint item 50 states its conclusion at the full radius `Pp.lam1`, which the background term
-- makes unattainable (the equilibrium gradient's stray `eta_j` can only be paid for with radius,
-- via `Limit.gevBound_gradVCoeff`). Both items are landed at EVERY `0 <= lam' < Pp.lam1`,
-- universally quantified rather than committed to one value. Layer G4 instantiates at
-- `Limit.gevUpgradeRadius Pp tau = (3*Pp.lam1 + lam Pp tau)/4`, NOT at the midpoint this comment
-- and `Closure.lean`'s docstring originally predicted: the midpoint commits the whole radius
-- surplus to item 52's stated gap and leaves nothing to absorb the Sobolev factor
-- `<k,eta>^{sigma+1}`. Item 52's stated gap `(Pp.lam1 - lam Pp tau)/2` is unchanged either way;
-- see `Gevrey/Weighted.lean`'s module docstring and `DEC-P20b-gevrey-gradient-radius`.
import LandauDamping.Limit.Existence.Gevrey.Closure

-- P20b Part B, Layer G4 -- `GlobalData13`'s three solution-side fields at the constructed limit
-- (blueprint items 52-56).
--
-- `Gevrey/Weighted.lean` (item 52) is the single estimate all three fields are read off: the
-- Sobolev-Gevrey weight `sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s` that `GlobalData13`
-- is stated at is strictly beaten by item 50's envelope, with a stretched-exponential margin
-- `exp(-((Pp.lam1 - lam Pp tau)/2) * <k,eta>^{Pp.s})` left over -- a pure RADIUS gap, at the single
-- exponent `Pp.s`, since `MATH-MAIN-same-exponent` moved the carrier chain off `Pp.sstar`. The
-- Leibniz step is the landed
-- `FieldTrace.norm_iteratedCoordDerivX_weightMul_le`; the polynomial absorption is
-- `Analysis.rpow_mul_exp_neg_rpow_le`.
-- `Gevrey/Fields.lean` (items 53-56) spends that margin three times: `hL2` (H35) squared against
-- item 41, `hreg` (H34) as an `S3RegX` bundle whose smoothness conjunct is Part A's item 32, and
-- `hfinA` (H36) via the bracket split `Limit.half_add_le_mixedBracket_rpow` into item 40's lattice
-- sum times item 41's fibre integral. `Limit.S3RegX_gevrey_picardLimit` is the first from-scratch
-- `S3RegX` producer in either repository (`MATH-P20-s3regx-no-producer`).
--
-- ⚠ One disclosed narrowing, pre-approved as GATE P20b-F branch (F-i)
-- (`DEC-P20b-gevrey-fieldset`): item 56 produces the three fields on the bounded interval
-- `Set.Icc 0 T'` under `hcover`, for the WINDOW-CLAMPED family, which is the constructed solution
-- itself on `Set.Ico 0 T'` (the theorem's fourth conjunct). Branch (F-ii) is deliberately NOT
-- written: it was refused at the gate.
import LandauDamping.Limit.Existence.Gevrey.Fields

-- R11 Part A, items A4-A5. `Gevrey/Weighted.lean` and `Gevrey/Fields.lean` are hard-wired to the
-- Sobolev order `sigma + 1` and to the radius pair `(lam Pp tau, gevUpgradeRadius Pp tau)`;
-- `WeightedAbstract.lean` restates the same estimate at a free `(r, mu, lamBig, q)` so that the
-- INITIAL DATUM's order `sigma + b + 5` and radius pair `(lam', lam1)` can spend it too. The
-- landed forms are not instances of the abstract ones (the landed split of the radius surplus is
-- 2:1, the abstract one is 1:1), so both are kept.
import LandauDamping.Limit.Existence.Gevrey.WeightedAbstract

-- P20b Layer G4c -- GATE P20b-F branch (F-iii), landed once `DEC-P20a-partC-checkpoint` closed.
-- `Gevrey/FieldsGlobal.lean` states the same three clauses on ALL of `Set.Ici 0`, at the GLUED
-- global solution rather than the window-clamped local family, and pays for the time set with two
-- GRADED hypotheses on the exhausting family that it does not discharge: `C^inf` velocity fibres
-- and one Gevrey envelope at radius `Pp.lam1` for every moment of order `<= floor Pp.m`, on each
-- member's own horizon. Both are order-`beta` facts about P20a Part C's order-`0` construction,
-- so discharging them is a graded continuation (`MATH-P20-gevrey-upgrade`, still open). Branch
-- (F-i) remains the unconditional deliverable. The transport is `Limit.momentOf_glue`, which is
-- definitional: `Limit.momentOf` reads its field at one time only.
import LandauDamping.Limit.Existence.Gevrey.FieldsGlobal

-- P20b Layer G4d -- the wiring step that composes branch (F-iii) with the GRADED exhausting family
-- of `Existence/ContinuationHi.lean`. `Gevrey/FieldsGlobalHi.lean` discharges EIGHT of
-- `Limit.globalData13_solution_fields_glued`'s nine hypotheses by construction: the seven order-`0`
-- ones are the graded family's own conjuncts read at `beta = 0` (`Limit.momentOf_zero`,
-- `Limit.regProfileRhs_zero_eq`, and `B n (sum_i 0_i) = B n 0`) together with
-- `Limit.exists_stepFamily_all_radii` at the same standing data, and `hgradsm` is the family's
-- third conjunct character for character. Only `hgradgev` -- the Gevrey envelope on the family's
-- velocity moments -- survives, and it is untouched by design (`MATH-P20-gevrey-upgrade`). Because
-- `hgradgev` speaks about the CONSTRUCTED family, the headline exhibits that family and quantifies
-- `Pp`/`Ghat` inside the existential; the graded barrier `hbarrierHi` is the only substantive
-- assumption left, and it needed NO bridging lemma to imply the order-`0` barrier.
-- REGRADED 2026-08-28 (GATE P20-A(A-i) + GATE P20-C(C-i), closing
-- `DEC-P20-gevrey-chain-red-build`): the barrier is BI-graded `B : R -> N -> R` with
-- `hBorder`/`hBhorizon`, the datum carries its own budget `Sin` bridged by `hSinB`, `hbarrierHi`'s
-- quantified `w` carries smooth fibres and an interval-integrable graded RHS, and the glued
-- order-`0` envelope reads `B (glueIndex t) 0` where it read a single real `B 0`. That last one
-- MOVES THE CONCLUSION, deliberately: the horizon-uniform form asserted a global-in-time invariant
-- ball that `prop:P00-continuation` does not claim. The bridge consequently no longer routes
-- through `Limit.globalData13_solution_fields_glued`, whose `B` is a single real bound before the
-- horizon; it assembles the same seven clauses from `Limit.glue_solves` at `Sn := fun n => B n 0`,
-- `Limit.glue_coherent_of_unique_graded`, and the three Gevrey consumers of `Gevrey/Fields.lean`.
-- MIRRORED 2026-08-29 (GATE P20-C(C-i'), graded form, closing `DEC-P20-gevrey-chain-red-build-2`):
-- `hbarrierHi` gained the a-priori GRADED envelope conjunct on its `w`, `exists S : N -> R, forall
-- t in Icc (-sigma) sigma, forall beta, EnvBound q0 (S (sum_i beta_i)) (momentOf w t beta)`, `S`
-- absent from the conclusion. Unlike the 2026-08-28 regrading this moved NOTHING: the file applies
-- `hbarrierHi` zero times, so it was two added lines in one signature, no proof-body change, and
-- the headline is strictly STRONGER with every conclusion clause character for character unchanged.
import LandauDamping.Limit.Existence.Gevrey.FieldsGlobalHi

-- P20b "Tier 3", File 1 -- the Gevrey envelope of the GRADED exhausting family, which is what
-- `hgradgev` above was waiting on. `Gevrey/ClosureGlobal.lean` re-states `Gevrey/Closure.lean`'s
-- two a-posteriori estimates at FLAT hypotheses instead of a `Limit.PicardSetupHi`, then runs them
-- on the family and on the glued field. There is NO stitch and NO induction here: the Gevrey
-- estimate takes the solution only through POLYNOMIAL envelopes (its one Gevrey input is the fixed
-- equilibrium gradient's), so it is an affine triangle-inequality read-off valid on whatever
-- interval the Duhamel identity is given on -- and the family's identity is already based at `0`
-- on all of `[-n, n]`. The deliverable is at radius `Limit.gevUpgradeRadius Pp tau`, strictly
-- below `Pp.lam1`, which is exactly the radius the three `GlobalData13` consumers use
-- (`DEC-P20b-gevrey-gradient-radius`); the full radius is unattainable because
-- `Limit.gevGradConst` is junk there.
import LandauDamping.Limit.Existence.Gevrey.ClosureGlobal

-- P20b "Tier 3", File 2 -- branch (F-iii) with NO Gevrey hypothesis left.
-- `Gevrey/FieldsGlobal.lean` gains `Limit.globalData13_solution_fields_glued_of_gevBound`, which
-- is the landed `globalData13_solution_fields_glued` at the Gevrey hypothesis its own proof
-- actually spends: a TIME-GRADED constant at radius `Limit.gevUpgradeRadius Pp tau`, not one
-- constant uniform in horizon, time and order at the full `Pp.lam1`. The landed theorem keeps its
-- exact statement and becomes the corollary at a constant `Ghat`. `Gevrey/ClosureGlobalHi.lean`
-- then wires that to Tier 2's construction: `globalData13_solution_fields_glued_of_family_gev`
-- mirrors `FieldsGlobalHi.lean`'s bridge with `hgradgev` replaced by the DATA bundle
-- `Limit.GevData`, and `exists_globalData13_solution_fields_glued_of_barrierHi_gev` is the
-- headline -- conditional on the bi-graded a-priori barrier `hbarrierHi`
-- (`MATH-P20-apriori-barrier`) and the standing `MomentData`/`GevData` bundles, and on nothing
-- about the constructed solution. NOTE what was proved is NOT `hgradgev`: that proposition is
-- unattainable at radius `Pp.lam1` with a uniform constant, and the two are interchangeable only
-- because every consumer binds its constant implicitly at one fixed time.
-- REGRADED 2026-08-28 alongside `FieldsGlobalHi.lean`, same gates, same closure of
-- `DEC-P20-gevrey-chain-red-build`. Two landed declarations have NO instantiation at the bi-graded
-- barrier and are replaced in-file rather than edited upstream:
-- `Limit.gevBound_momentOf_glue` (which binds one `B : N -> R` at EVERY horizon, while the graded
-- family supplies a different order-graded function at each) becomes
-- `Limit.gevBound_momentOf_glue_graded`, the same composition run at the single horizon it needs,
-- `n := glueIndex tau`, straight off `Limit.gevBound_momentOf_of_duhamel`; and
-- `Limit.globalData13_solution_fields_glued_of_gevBound` is bypassed for the same reason its
-- sibling is in `FieldsGlobalHi.lean`.
-- MIRRORED 2026-08-29 alongside `FieldsGlobalHi.lean`, same gate (P20-C(C-i'), graded form), same
-- closure of `DEC-P20-gevrey-chain-red-build-2`, same nil cost: only T3-9 carries `hbarrierHi`, it
-- forwards it verbatim, and the two added signature lines moved no conclusion. `T3-8` and
-- `Limit.gevBound_momentOf_glue_graded` never mention the barrier hypothesis and were not touched.
import LandauDamping.Limit.Existence.Gevrey.ClosureGlobalHi

-- P20 barrier, items 1-8 -- the FIRST mathematically new content of `MATH-P20-apriori-barrier`
-- (everything before it in this packet was the GATE A(A-i)/C(C-i) signature repair). Six modules
-- under `Existence/Barrier/`, and their single subject is the two-norm structure of
-- `prop:P00-continuation`: the source propagates the high norm `X_*` by a Gronwall whose RATE is
-- controlled by the LOW norm `||f_eps||_{L^2}`, and both norms have landed counterparts here --
-- `Limit.EnvBound` and `FieldTrace.mixedL2Norm`.
--
-- `Barrier/L2Class.lean` is the bridge the source does not need. `X_*` dominates `L^2` by
-- definition (`:142`); the high norm HERE is a weighted SUP, so the domination costs a convergent
-- lattice-times-fibre integral and holds **exactly above `q0 = d`**, `envBound_mixedCoeffL2`. That
-- threshold is a genuine translation-induced hypothesis with no counterpart in the source
-- (`MATH-P20-barrier-q0-threshold`), and it is the one place where this carrier changes WHICH
-- estimate is needed rather than only how it is phrased. It runs envelope => `L^2`, so it does NOT
-- re-enter `MATH-P20-envelope-not-xlow`, whose blocked direction is the other one. ⚠ NEITHER of
-- the two candidate lemmas the blueprint named supplies its half:
-- `Volterra.memLp_mixedBracket_neg_rpow` is the ONE-dimensional profile along the ray
-- `eta = t k`, and `Limit.summable_latticeBracket_rpow_mul`
-- ASSUMES the summability it would have to supply. The suppliers are
-- `CylinderFourier.summable_latticeBracket_rpow_neg` and Mathlib's
-- `integrable_rpow_neg_one_add_norm_sq`, both confirmed by elaboration first.
--
-- `Barrier/FieldL2.lean` is `lem:P00-field-bound` with the field factor in the low norm. The cited
-- `FieldTrace.densityTrace_bound` was READ, not assumed: it supplies the bound only on
-- `t in Icc 0 T`, while the barrier is two-sided, so this module calls the engine underneath it,
-- `FieldTrace.norm_Jeps_le`, which is uniform in `eta` and hence `t`-free. Nothing is re-derived.
--
-- `Barrier/ClosureLow.lean` re-runs the closure table at the free field-bound parameter `M` that
-- `Limit.envBound_shearDot_of_support` already exposes, so NO closure proof is re-run -- only
-- re-applied at `M := C_fld . N`. The point is the assembled constant: `Limit.rhsEnvConstLin` is
-- **affine** in the datum's envelope where the landed `Limit.rhsEnvConst` is **quadratic**. The
-- blueprint's math-check measured what that difference buys -- `Y' = A Y + D Y^2` blows up at
-- `t* = A^{-1} log(1 + A/(D Y_0))` -- so the barrier is NOT obtainable from the landed table by any
-- Gronwall, and this is the estimate that replaces it.
--
-- `Barrier/Cancellation.lean` is items 5-6, the two SYMMETRIES `eq:P00-L2-identity` runs on, and
-- the last purely algebraic ingredients of the barrier. `Limit.coeffPairing_Seps_symm` is the
-- self-adjointness clause of `lem:P04-S-basic` on the coefficient pairing -- the whole content is
-- `Complex.conj_ofReal` at `FieldTrace.sepsSymbol`, and it needs NO hypothesis at all, the two
-- integrands being equal as functions. ⚠ The blueprint's named precedent
-- `CylinderFourier.inner_multiplier_real_symm` does NOT transport: it is the same fact on
-- `CylinderL2 d d`, for four elements under four `ProfileSliceRegular` bundles, routed through
-- Plancherel and cancelling a `(2 pi)^d` -- all three costs artefacts of starting from an `L^2`
-- class, and the `w` this packet quantifies over has no regularity bundle. It is a PATTERN.
-- `Limit.fieldCoeff_conj` is the field's conjugate symmetry from `hWconj` alone; the `Jeps` half is
-- the landed `Nonlinear.conjSymmetric_Jeps` (the `xi |-> -xi` change of variables on
-- `thetaepsHeat_neg`/`Pieps_neg`) and `Limit.fieldCoeff_eq_bareFieldCoeff` was CHECKED to be `rfl`,
-- not assumed. It is strictly stronger than the landed `Nonlinear.fieldCoeff_conjSymmetric`, which
-- assumes `W-hat` real AND even; `MATH-P08-Wreal`'s second live consumer.
--
-- `Barrier/Energy.lean` is item 7, `lem:P00-L2` -- the EXACT skew-cancellation, and the packet's
-- flagged risk **R1**. The blueprint's central prediction is CONFIRMED: the landed P15a
-- cancellation `Limit.re_inner_sobolev_shear_eq_re_inner_comm` specializes verbatim at `q := 0`,
-- where `Limit.commCoeff 0 = 0` by `Real.rpow_zero` and its right-hand side vanishes identically,
-- so `Re <c, S_eps(F_eps[c] . D_t S_eps c)> = 0` is one application plus item 5's symbol slide.
-- Nothing about that identity had to be built.
--
-- ⚠ THE EIGHT ANALYTIC LICENCES ARE DISCHARGED, not assumed, and this is the one place the
-- blueprint's prediction was WRONG about the route. Predicted: `h1`/`h2`/`hint`'s `l`-side from
-- `Pi_eps`'s finite support (CORRECT), and the `k`-summability plus `eta`-integrability from item
-- 1's envelope-to-`L^2` bridge at `q0 > d` (WRONG -- `D_t`'s symbol costs one power of the bracket
-- MORE than the envelope's order pays for, so that route would need `q0 > 2d + 1`). What closes
-- instead is the GAUSSIAN REGULARIZER: `Limit.bracket_pow_mul_sepsSymbol_le` extends the landed
-- one-power gain `Limit.bracket_mul_sepsSymbol_le` to every EVEN power, giving
-- `<k,eta> . sigma_eps(k,eta) <= C(d,eps) . <k,eta>^{-2(d+1)}` -- the bracket `D_t` spends, paid,
-- with `2(d+1)` orders of decay left over for item 1's own convergence machinery at the FIXED
-- order `d + 1`. CONSEQUENCE: item 7 carries NO `q0` threshold, so
-- `MATH-P20-barrier-q0-threshold` binds items 1 and 8 and NOT the `L^2` identity. Three further
-- licences (`h2`, `hIC`, `hSC`, plus the unconsumed `hcommmeas`) are FREE at order `0`. This is
-- `MATH-P15a-uniqueness-assembly` residual (a), priced there at 400-600 lines and refused, closed
-- HERE for the regularized field only; the unregularized side of that entry is untouched.
-- Both shapes are landed: `Limit.re_coeffPairing_regQuad_eq_zero_of_license` is the blueprint's
-- approved statement (licences as hypotheses) and `Limit.re_coeffPairing_regQuad_eq_zero` is the
-- discharged one items 8-11 will consume.
--
-- `Barrier/EnergyDeriv.lean` is item 8, the FIELD-LEVEL energy derivative: from the pointwise
-- `HasDerivAt` at a frozen `(k, eta)` -- all the Duhamel identity gives -- to
-- `d/ds ||w(s)||^2_{L^2} = 2 Re <w(t), R_eps(t, w(t))>`, which is what the Gronwall of items 9-11
-- runs on. The interchange of `d/ds` with `sum_k int d_eta` is NOT rebuilt: the general engine at
-- arbitrary Sobolev order is the landed `Limit.sq_sobolevNormQ_hasDerivAt` (P15a Layer H-C), and
-- everything here is its specialization to `q = 0`, where `Limit.sobolevMulCoeff_zero` collapses
-- the rescaling and `sobolevNormQ 0` IS `FieldTrace.mixedL2Norm`
-- (`Limit.sobolevNormQ_zero_eq_mixedL2Norm`).
--
-- ⚠ THE ONE HYPOTHESIS THAT ENGINE COULD NOT DISCHARGE IS BUILT HERE: an integrable dominating
-- function for the frequency-wise energy derivative, `Limit.energyDomFun`, with
-- `Limit.integrable_energyDomFun` and `Limit.abs_energyDeriv_zero_le`. That object is
-- `MATH-P15a-uniqueness-assembly` residual (b), which says in as many words that "the assembly does
-- not construct that function" and discharges the slot only at a STATIONARY family. It is
-- constructible here because only the envelope class gives a `(k, eta)`-uniform pointwise majorant.
-- The entry is NARROWED, not closed -- the construction is at the REGULARIZED field at order `0`,
-- and `thm:P15a-uniqueness` needs it unregularized at `q0` -- and it is restated in this commit,
-- exactly as item 7 narrowed residual (a).
--
-- ⚠ AND THE `q0` THRESHOLD IS THE BLUEPRINT'S `q0 > d`, MEASURED RATHER THAN COPIED. Item 7's
-- precedent said to check: there, the predicted `q0 > d` was actually `q0 > 2d + 1`, because
-- `D_t`'s symbol spends a power of the bracket the envelope had already paid for. It does NOT
-- recur here -- `D_t` sits inside `Limit.regQuad`, whose bracket cost `Limit.envBound_dtMul_Seps`
-- already discharges INSIDE item 4's constant, so item 4 concludes an envelope at the plain order
-- `q0` and the two factors of the energy derivative decay symmetrically at `<k,eta>^{-2q0}` --
-- which is exactly item 1's own convergence integrand. `MATH-P20-barrier-q0-threshold` binds this
-- module.
--
-- P20 barrier, items 9-11 -- the TWO GRONWALLS and the headline. Six further modules under
-- `Existence/Barrier/`, and they close the order-`0` estimate of `prop:P00-continuation` except
-- for one hypothesis, named below.
--
-- `Barrier/Regularity.lean` resolves what item 8 left open: its `hderiv` slot (a pointwise
-- `HasDerivAt` in time at a frozen `(k, eta)`) was a HYPOTHESIS because the landed producer
-- `Limit.hasDerivAt_of_duhamel` consumes a whole `Limit.RegIterZero`. ⚠ GATE C(C-i)'s two slots do
-- NOT produce it, and the reason is structural: `continuousOn_regQuad_time` needs
-- `s |-> w s (k-l) (eta - s l)` -- a MOVING velocity argument -- and C-i's fibre continuity is at a
-- FROZEN `t`, while the time-continuity the Duhamel identity gives is at a FROZEN `(k, eta)`.
-- What does produce it is ONE uniform envelope bound on the window, and it produces it for free:
-- items 1+4 give the vector field a uniform envelope along the curve, and
-- `Limit.envBound_intervalIntegral_sub` reads the Duhamel increment as `L |t - t'|` -- which IS
-- `hlip`. So `Limit.regIterZero_of_duhamel`: C-i's slots PLUS one envelope bound ARE class
-- membership, and `Limit.hasDerivAt_of_duhamel_of_envBound` follows in one line.
--
-- `Barrier/L2Growth.lean` is item 9, `eq:P00-L2-growth`. The point is that the differential
-- inequality it integrates is CLOSED -- its rate never sees the solution's envelope -- which is
-- item 7's exact cancellation doing the only thing it can do: `Re <w, R_eps(w)> = -Re <w, F.grad f0>`
-- (`Limit.re_coeffPairing_regProfileRhsZero_eq_neg_regBg`, the splitting licensed by
-- `Limit.coeffPairing_sub_right` from `L^2` membership of all three fields), then Cauchy-Schwarz
-- against item 3's LOW-norm background bound. Two Mathlib Gronwalls, forward and reflected, since
-- the estimate is on the MODULUS of the derivative. ⚠ `Limit.l2GrowthRate` carries the horizon `T`
-- and the bridge mass `sqrt(K(d,q0))`, which the source's `kappa_eps` does not: the background term
-- is measured through the ENVELOPE here rather than in `L^2` directly. Inside a horizon-graded
-- barrier that costs nothing, and it is recorded rather than hidden.
--
-- `Barrier/Gronwall.lean` is the two tools item 10 runs on, neither of them about Landau damping:
-- an INTEGRAL-form scalar Gronwall with a closed-form conclusion (Mathlib's is stated for a
-- function with a right derivative; the barrier's envelope is a supremum and has none, so the
-- primitive is differentiated instead, after CLAMPING the curve to the interval to remove the
-- endpoint problem), and `Limit.envSup`, the least constant of `Limit.EnvBound` as a real number.
-- The two scalar lemmas are promotion candidates (`PROM-P20-barrier-atoms`).
--
-- `Barrier/EnvGrowth.lean` is item 10, `eq:P00-continuation`. Item 9's `L^2` bound goes into item
-- 4's AFFINE closure constant, and the resulting `Y' <= a + b Y` has coefficients fixed in advance
-- by the parameters and the DATUM. ⚠ The blueprint's proposed continuous induction is NOT what is
-- done and CANNOT be: `Limit.envSup q0 (w .)` is lower semicontinuous, so `{Y <= M}` is closed --
-- the half the blueprint names -- but nothing makes it UPPER semicontinuous, and C-i's slots are
-- pointwise in `(k, eta)` and supply no modulus uniform in the frequency, so a bound on `[0,t]`
-- gives none on `[t, t+delta]`. What replaces it is one uniform envelope hypothesis whose constant
-- does NOT appear in the conclusion.
--
-- `Barrier/ConjSymmetry.lean` closes what the blueprint's Section 5 left open. Item 7 needs the
-- SOLUTION conjugate-symmetric; that is propagated from the datum rather than assumed, and the
-- propagation needs EQUIVARIANCE of the vector field for `(Cc)(k,eta) = conj(c(-k,-eta))`, not the
-- PRESERVATION that `Gevrey/Nonlinear/Cancellation/Realness.lean` proves. Equivariance implies
-- preservation and not conversely, so the chain is re-run: the `xi |-> -xi` change of variables,
-- the two even real symbols, the sign flip of the streaming symbol, and -- the one new step -- the
-- reindexing `l |-> -l` of the shear `tsum`. `MATH-P08-Wreal`'s seventh consumer.
--
-- `Barrier/Main.lean` is item 11, the headline, plus `Limit.conjSymmetric_of_duhamel` (the
-- reflected field solves the same Duhamel problem, so `Limit.duhamel_unique_long` identifies the
-- two). It FILLS `Limit.exists_global_regProfileRhsZeroSolution_of_barrier`'s `hbarrier` slot --
-- but only after GATE C(C-i'), decided 2026-08-29, added the ONE hypothesis it needs:
-- `exists S, forall t in [-sigma, sigma], EnvBound q0 S (w t)`, the Lean transcription of the
-- source's standing `f_eps in C([0,T]; X_*)`, with `S` absent from the conclusion. That slot is a
-- strictly weaker repair than GATE C's own declined branch (C-ii), and its "free at every call
-- site" claim was verified by DOING it: all three applications in the order-`0` chain have a
-- `Limit.RegIterZero` in hand whose `henv` field IS the slot. `DEC-P20-barrier-local-boundedness`
-- is closed by that landing.
--
-- `Barrier/Unconditional.lean` is the composition, and it is the point of the packet:
-- `Limit.exists_global_regProfileRhsZeroSolution_unconditional` -- one field on all of `R` solving
-- `eq:reg-profile` at `alpha = 0` with NO barrier hypothesis, obeying
-- `EnvBound q0 (Limit.barrierConst d heps q0 (glueIndex t) ...)` at every time. The only glue is
-- that `hbarrier`'s grading must be `Monotone` on all of `R` while `Limit.barrierConst` is
-- monotone in the horizon only on `[0, infinity)` (its `(1 + sigma)` streaming factor and
-- `Limit.shearEnvConst` both turn around below `0`), so the grading handed over is the clamp
-- `Limit.barrierGrade ... sigma = Limit.barrierConst ... (max sigma 0) ...`; the CONCLUSION is
-- stated at `barrierConst` itself, so the clamp weakens nothing. `MATH-P20-apriori-barrier`'s
-- order-`0` form is discharged here; its graded (`Hi`) and Gevrey forms are NOT.
import LandauDamping.Limit.Existence.Barrier.L2Class
import LandauDamping.Limit.Existence.Barrier.FieldL2
import LandauDamping.Limit.Existence.Barrier.ClosureLow
import LandauDamping.Limit.Existence.Barrier.Cancellation
import LandauDamping.Limit.Existence.Barrier.Energy
import LandauDamping.Limit.Existence.Barrier.EnergyDeriv
import LandauDamping.Limit.Existence.Barrier.Regularity
import LandauDamping.Limit.Existence.Barrier.L2Growth
import LandauDamping.Limit.Existence.Barrier.Gronwall
import LandauDamping.Limit.Existence.Barrier.EnvGrowth
import LandauDamping.Limit.Existence.Barrier.ConjSymmetry
import LandauDamping.Limit.Existence.Barrier.Main
import LandauDamping.Limit.Existence.Barrier.Unconditional

-- P20 blueprint section 10, the GRADED barrier -- items 12-15, the first of four planned
-- invocations. No estimate content lands here: these two modules are the vocabulary the graded
-- Grönwall of the unwritten `Barrier/GradedGrowth.lean` needs before it can be stated.
--
-- `Barrier/OrderSup.lean` is items 12-13. `Limit.envSupOrder` is `Limit.envSup` with the index set
-- enlarged by the subtype slot `{beta // sum_j beta j = n}`, because the graded barrier controls
-- every multi-index of one total order by a single real. `Limit.monoHull` is the monotone,
-- nonnegative, `>= 1` hull of a real sequence, and it exists because GATE P20-C branch (C-i')
-- hands `hbarrierHi` an a-priori local envelope `S : N -> R` with none of those three properties
-- while `Limit.rhsMomentEnvConst_le_of_order` needs all three. The `d = 0` degeneracy is real and
-- was measured, not argued: `{beta : Fin 0 -> N // sum beta = n}` is EMPTY at every `n >= 1`, so
-- `envSupOrder q0 n b = sSup empty = 0` against a vacuous hypothesis -- `envSupOrder_le` carries
-- `0 <= S` and is false without it, `envSupOrder_le_add_of_sub` carries `0 <= D` (a correction to
-- the blueprint's printed signature), and `envSupOrder_nonneg` needs neither.
--
-- `Barrier/GradedBudget.lean` is items 14-15, the bi-graded constant. The recursion
-- `Bhat(n+1) = max (Bhat n) ((S_in(n+1) + step(n+1).Bhat(n).sigma).exp(Top.sigma))` is
-- `Limit.momentBudget`'s shape with one difference that is an improvement: the barrier's step is a
-- GRÖNWALL, not a ball estimate, so it absorbs any `Top` at any horizon and carries NO smallness
-- condition at any order. `Limit.barrierGradeHi` is the clamped grading, `Limit.barrierGrade` one
-- level up and for the identical reason, and its three lemmas are the `hBorder` / `hBhorizon` /
-- `hSinB` slots of all four `hbarrierHi` consumers, verified against their live signatures. The
-- one disclosed divergence is the `max 1` at order `0`, forced by
-- `Limit.rhsMomentEnvConst_le_of_order`'s `hone : 1 <= Sh 0`, which `Limit.barrierConst` does not
-- supply; blueprint section 10.6 item 7 files `DEC-P20-graded-order0-clamp` with the graded
-- headline, where the weakened conclusion first appears.
import LandauDamping.Limit.Existence.Barrier.OrderSup
import LandauDamping.Limit.Existence.Barrier.GradedBudget

-- P20 blueprint section 10, the GRADED barrier -- items 16-18, the second of four planned
-- invocations, and the whole ESTIMATE content of the graded layer.
--
-- `Barrier/GradedClosure.lean` is items 16-18. Item 16 restates
-- `Limit.RegIterHi.envBound_regProfileRhs_momentOf` at FLAT hypotheses, because the barrier
-- quantifies over an arbitrary `w` and cannot build a `Limit.PicardSetupHi` -- it has no `r`, no
-- base time and no budget; no new estimate, just the setup's fields spelled out. Item 17 is the
-- order-`0` slice, and it is the ONLY place the order-`0` packet's two-norm layer (the exact
-- skew-cancellation, the L2 energy identity, its Grönwall) enters the graded chain -- once,
-- through `Limit.barrier_regProfileRhsZero`, by the four-conjunct translation at `beta = 0`.
--
-- Item 18 is the architectural crux and was probe-elaborated FIRST, per the blueprint's own
-- instruction (risk R-H1). `Limit.gradedMix` is the mixed budget family that item 16's GLOBALLY
-- quantified budget hypothesis forces: the barrier below the top order, `Bhat n + Y` AT it, and
-- the barrier plus the arbitrary a-priori constant `S_ap` above it. R-H1's three checks all hold,
-- and were each verified against the landed declarations rather than inferred from a type: the
-- family is monotone across both seams (`0 <= Y` is free, from `Limit.envSupOrder_nonneg`);
-- `S_ap` appears NOWHERE at index `n + 1`, which is what keeps the arbitrary solution-dependent
-- constant out of the barrier and the estimate from being a tautology; and
-- `Limit.rhsMomentEnvConst` really reads its budget only at indices `<= beta`, read off
-- `Limit.sepsMomentEnv`'s `sum over Finset.Iic alpha of ... * S (alpha - gamma)` -- so the values
-- above `n + 1` are inert in the constant and exist only to make the global hypothesis
-- satisfiable. The conclusion is AFFINE in the order-`(n+1)` unknown with constant coefficients,
-- which is exactly what `Limit.le_mul_exp_of_integral_le` consumes.
import LandauDamping.Limit.Existence.Barrier.GradedClosure

-- P20 blueprint section 10, the GRADED barrier -- items 19-21, the third of four planned
-- invocations, and the hard half: the time regularity of a graded solution and the per-order
-- Grönwall that runs on it. Item 20 is an EDIT to the landed, audited `Barrier/Regularity.lean`
-- (GATE P20-F branch (F-i), decided): `Limit.envBound_of_envBound_interior` took a whole
-- `Limit.RegIterZero` and spent exactly ONE of its three fields, so the class is replaced by that
-- field, the unused implicit `{S}` disappears, the proof body is unchanged, and the single call
-- site in `Barrier/EnvGrowth.lean` now passes `hclass.hlip` through the `Limit.window_zero`
-- rewrite it previously did internally. Strictly more general; nothing else referenced it.
--
-- `Barrier/GradedLip.lean` is item 19. `Limit.envBound_momentOf_sub_of_duhamel` is
-- `Limit.RegIterHi.hlip` WITHOUT the class -- the barrier quantifies over an arbitrary `w` and can
-- build neither a `Limit.RegIterZero` nor a `Limit.PicardSetupHi`, so the one field that is
-- actually spent downstream is produced directly from the `hbarrierHi` conjuncts, exactly as
-- `Limit.regIterZero_of_duhamel` does at order `0`. `Limit.monoHull` is what makes the a-priori
-- `S : N -> R` usable at all. `Limit.continuousOn_envSupOrder_momentOf` is the consequence the
-- scalar Grönwall actually asks for, and it is ALL it asks for -- no differentiability, which is
-- the point, since a supremum over `(beta, k, eta)` has none.
--
-- `Barrier/GradedGrowth.lean` is item 21, the blueprint's risk R-H3, and the induction needed one
-- real correction. The blueprint prints the induction statement at total order EXACTLY `n`; that
-- does not close, because item 18's `hlow` slot asks for every order `<= n` and
-- `Limit.barrierHiConst_monotone` runs the wrong way to recover the lower ones. What is proved is
-- the CUMULATIVE form, `sum beta <= n`, which is the blueprint's own prose intent and whose
-- induction hypothesis IS `hlow` verbatim; no statement is weakened and no constant changes.
-- Two further findings, both simplifications: the graded step never differentiates, so item 18's
-- estimate already holds on the CLOSED window and item 20's open-to-closed transfer is NOT
-- consumed here (it remains the order-`0` chain's own tool); and with that gone the horizon
-- hypothesis relaxes from the blueprint's `0 < sigma` to `0 <= sigma`, which removes the
-- degenerate case item 22 was scheduled to write separately.
import LandauDamping.Limit.Existence.Barrier.GradedLip
import LandauDamping.Limit.Existence.Barrier.GradedGrowth

-- P20 blueprint section 10, the GRADED barrier -- items 22-23, the fourth and CLOSING invocation.
-- No estimate content lands here either: this is the assembly that turns item 21's estimate into a
-- discharge, and the point of the packet.
--
-- `Barrier/MainHi.lean` is item 22: item 21 with its `sigma` and its `w` moved into the
-- conclusion, in `hbarrierHi`'s exact character-for-character shape. The blueprint scheduled a
-- separate degenerate `sigma = 0` branch here (mirroring `Limit.barrier_regProfileRhsZero`'s
-- `rcases eq_or_lt_of_le hsigma`); it is NOT needed and is not present, because item 21 landed at
-- `0 <= sigma` -- the graded step never differentiates, so it needs no open-to-closed transfer and
-- hence no strict horizon. Item 22 is therefore a single `exact`.
--
-- `Barrier/UnconditionalHi.lean` is item 23, GATE P20-G branch (G-i) as decided: ALL FOUR
-- consumers of `hbarrierHi`, not one. `Limit.exists_family_regProfileHiSolution_unconditional`,
-- `Limit.exists_global_regProfileHiSolution_unconditional`,
-- `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_unconditional` and
-- `..._of_barrierHi_gev_unconditional` carry NO barrier hypothesis. The gate's claim that all four
-- take `hbarrierHi` character for character was verified by doing it: one shared glue lemma
-- (`Limit.barrier_regProfileHi_grade`, item 22 read at the clamped grading
-- `Limit.barrierGradeHi`) fills all four slots unchanged, and the three grading slots
-- `hBorder`/`hBhorizon`/`hSinB` are item 15's `barrierGradeHi_order`/`_horizon` and
-- `Sin_le_barrierGradeHi` verbatim. Every conclusion is restated at `Limit.barrierHi` itself, so
-- the clamp appears in no statement.
--
-- ⚠ WHAT "UNCONDITIONAL" MEANS HERE: unconditional IN THE BARRIER, and in nothing else. The four
-- keep `Limit.MomentData`, GATE P20-E branch (E-i)'s five order-`0`-inherited hypotheses
-- (`q0 > d`, `MATH-P08-Wreal`'s three conjugate symmetries, the datum's L2 size), and -- for the
-- two Gevrey bridges -- their own still-open Gevrey hypothesis (`hgradgev` /`Limit.GevData`,
-- `MATH-P20-gevrey-upgrade`), which is not a barrier hypothesis and is untouched. At order `0`
-- these theorems are STRICTLY WEAKER than
-- `Limit.exists_global_regProfileRhsZeroSolution_unconditional` by the `max 1` clamp
-- (`DEC-P20-graded-order0-clamp`), so they supersede nothing; the two grades are complementary.
import LandauDamping.Limit.Existence.Barrier.MainHi
import LandauDamping.Limit.Existence.Barrier.UnconditionalHi

-- P21 Part A -- the P09 forcing/trace layer at the constructed solution.
--
-- `Limit/Forcing/Trace.lean` proves `eq:P08-T` on the COEFFICIENT carrier at the BARE density
-- trace: the streaming line `eta = t.k` is one point of the velocity-frequency fibre
-- (`le_iSup`), so `Background.streamNormA` is dominated by the `l^2(k)` norm of the fibre
-- suprema, which `FieldTrace.tsum_fiber_sup_le` bounds by `Csup . enerFun`. The constant is made
-- `t`-uniform by `Csup_mono_mu` at `lam(t) <= lam(0)`, and it is eps-FREE. This is why `hTr` is a
-- short derivation rather than `MATH-P08-trace`'s open item: that entry's obstruction (b), the
-- uniform-in-eps `theta_eps` transfer, is about the `J_eps`-regularized trace and is BYPASSED on
-- this carrier, not solved (GATE P21-B branch (B-i), `DEC-P21-trace-regularizer`).
--
-- `Limit/Forcing/TraceR.lean` packages the P09 density scalar `Limit.traceR` (`eq:P09-Rfun`,
-- `GlobalData09.R`), its nonnegativity (`Rnn`) and the trace bound at a time-dependent family
-- (`hTr`), and then instantiates all of it at the solution the P20 graded barrier packet
-- constructs: `Limit.traceR_of_globalData13_clauses` is the FIRST statement in this development
-- putting a `GlobalData09` field at an unconditionally-constructed solution. Its witness is
-- `momentOf (glue c)` from
-- `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional`, whose last
-- three conjuncts fill `hreg`/`hL2`/`hfin` character for character and whose `hvel` is free.
--
-- ⚠ ONE DISCLOSED DEPARTURE remains at `Limit.traceR`, gated and on the register: the trace is
-- BARE (no `J_eps`) where the source's `rho_eps` is the trace of `J_eps f_eps`
-- (`DEC-P21-trace-regularizer`). Two others are GONE, both repaired at P22 Layer B: the mode sum
-- is now over the punctured lattice `Rho_eps` itself uses (`DEC-P21-zero-mode`, `LBL-P07-F4`) and
-- the Sobolev order is `eq:P09-Rfun`'s own `sigma` (`DEC-P22-density-order`). The remaining one is
-- retired at `Limit.traceRreg` (`Limit/Forcing/TraceReg.lean`), which is `Limit.traceRof` at the
-- regularized field.
import LandauDamping.Limit.Forcing.Trace
import LandauDamping.Limit.Forcing.TraceR

-- P21 Part B, branch (beta) -- the exact skew cancellation at an ARBITRARY REAL WEIGHT.
--
-- `Limit/Forcing/Commutator.lean` generalizes `Limit/CauchyRepair/Cancellation.lean`'s
-- `eq:P15a-exact-cancel` off the Sobolev weight `<k,eta>^q` onto an arbitrary real weight
-- function `Psi`, and specializes the result to the Gevrey symbol `symbolB P t`. That
-- specialization, `Limit.re_inner_symbolB_shear_eq_re_inner_comm`, is `lem:P08-drift`(ii) on the
-- coefficient carrier: the exact cancellation that `Nonlinear.MainData`'s H7/H8/H10 block --
-- `hIBP`, `hdecay`, `hper`, `hureal`, `htransport` -- exists to produce, obtained here with NO
-- integration by parts, NO smooth `2pi`-periodic representative, NO box lift and NO descent.
-- This is what GATE P21-A branch (beta) turns on (`DEC-P21-forcing-carrier`).
--
-- The generalization cost zero new proof lines, and that was MEASURED before it was written
-- (blueprint risk 2, `run_acceleration.md` section 8.1): the landed bodies of
-- `sobolevWeight_shearDot_dt_eq` and `re_inner_sobolev_shear_eq_re_inner_comm` touch the weight
-- only through `Complex.ofReal_sub` and `ring`, and through
-- `re_tsum_integral_shear_pairing_eq_zero`, which is stated at an ARBITRARY coefficient field.
-- `Limit.weightMulCoeff_bracket_rpow` and `Limit.commCoeffW_bracket_rpow` record by `rfl` that the
-- landed order-`q` objects are the `Psi`-forms at `Psi = <.,.>^q`, so the two cannot drift apart.
import LandauDamping.Limit.Forcing.Commutator

-- P21 Part B, branch (beta) -- the POINTWISE commutator majorant at the Gevrey symbol `B`.
--
-- `Limit/Forcing/CommutatorBound.lean` bounds one lattice term of the commutator coefficient
-- `commCoeffW (symbolB P t) t E w` that the exact cancellation above leaves behind, in each of
-- the two frequency regions of `eq:P08-regions` and then in both at once. Region II
-- (`<Z> <= (1/8)<Y>`) is the landed symbol core `abs_symbolB_sub_commutator_le` times the
-- streaming symbol, and it loses ONE derivative on the datum side, in the single summand
-- `lam(t)<Y>^s` that becomes the dissipation term of `eq:P08-main`. Region I (`<Y> <= 8<Z>`) is
-- the complement, where the core estimate's support hypothesis fails: there the two symbols are
-- bounded crudely by their sum and the Gevrey triangle inequality `symbolB_prod_le` absorbs the
-- outer one into the shifted one, so NO derivative is lost on the datum side and the whole price
-- is a pure lattice factor `<Z>^{sigma+2} e^{lam(t)<Z>^s}` paid by the field's Gevrey-weighted
-- density norm.
--
-- PROVENANCE CORRECTION, recorded because it changes an `alignment:` row. The blueprint cites the
-- complement region as `lem:P08-V`/`lem:P08-S`; those labels resolve to the velocity-moment
-- commutator and the regularizer-mismatch terms, which are different lemmas and are not
-- region-split. Region I's estimates are `lem:P08-T2` and `lem:P08-T3`, which is what the module
-- page cites.
import LandauDamping.Limit.Forcing.CommutatorBound

-- P21 Part B, branch (beta) -- the two LATTICE SUMS of the field, and the `<t>^{-kappa}` refund.
--
-- `Limit/Forcing/Lattice.lean` turns the pure lattice factor of a commutator majorant,
-- `L_r(l) = W_{r,lam(t),s}(l, t.l) * sum_j ||E(t,l)_j||`, into the Gevrey-weighted density norm
-- `Limit.traceR`, in the two shapes the assembly needs: the `l^1` mass of `L_1` and the `l^2`
-- mass of `L_{sigma+2}`. THE TIME DECAY `forcingPre` NEEDS LIVES HERE AND NOWHERE ELSE: the
-- density weight carries `<l,tl>^{sigma+1}` of which lattice summability spends only `<l>^q`
-- with `q = floor(d/2)+1`, and the surplus `kappa = sigma+1-q` converts to `<t>^{-kappa}` because
-- `<l,tl> >= <t>` off the zero mode (`lem:P08-Zlower`, FALSE at `l = 0`, which is legitimate only
-- because `bareFieldCoeff_zero` kills that term). At `r = sigma+2` there is no surplus left and
-- the estimate grows like `<t>` instead -- which is why the assembly must keep the two frequency
-- regions apart. `latticeFactorL2_le` is the only statement in the packet that consumes
-- `gamma_W >= 1`.
import LandauDamping.Limit.Forcing.Lattice

-- P21 Part B, branch (beta) -- the commutator majorant in the SHAPE the assembly consumes.
--
-- `Limit/Forcing/Region.lean` replaces `CommutatorBound.lean`'s two region forms (and its
-- region-free dichotomy) by a single region-free majorant that is a sum of THREE products, each a
-- lattice factor times a shifted datum: `L_1 * ||B w||`, `lam(t) L_1 <X>^{s/2} ||<grad>^{s/2}B w||`
-- and `L_{sigma+2} * ||e^{lam<.>^s} w||`. The case split happens inside the proof.
--
-- MEASURED HERE, AND IT IS A FINDING: `norm_commCoeff_symbolB_lattice_term_le_dichotomy` and
-- `norm_commCoeff_symbolB_lattice_term_le_lowHigh` are NOT usable by the assembly. Both put
-- `B(t;Z)` on the lattice side while keeping the datum at `B w`, which spends the surplus that the
-- `<t>^{-kappa}` refund needs (so `forcingPre`'s dissipation coefficient becomes unattainable at
-- ANY constant) and leaves the datum with no unused weight (so the `l^1_k` embedding would demand
-- `gamma_W > 1 + d/2`, excluding Coulomb). Region I is therefore re-derived along the source's own
-- route, `lem:P08-regionI` + `lem:P08-T2`.
import LandauDamping.Limit.Forcing.Region

-- P21 Part B, branch (beta) -- the `[0,infinity]` pairing layer.
--
-- `Limit/Forcing/Pairing.lean` supplies Cauchy-Schwarz for `sum_k int ||F|| ||G||` in `[0,oo]`,
-- the descent from the signed pairing `|Re <a,b>|` to that absolute one (at the single cost of
-- the absolute convergence of the mode series), `S_q` read as an `l^2` norm, and the `l^1_k`
-- embedding `||e^{lam<.>^s} w||_{l^1_k L^2} <= S_q ||B w||_{l^2_k L^2}` that lets Region I's
-- lattice factor be measured in `l^2` rather than `l^1`. The landed real-valued
-- `abs_re_coeffPairing_le` cannot be used instead: the three majorant pieces pair against TWO
-- different left factors, and one application of Cauchy-Schwarz to the pairing as a whole cannot
-- see that split.
import LandauDamping.Limit.Forcing.Pairing

-- P21 Part B, branch (beta) -- `eq:P08-main` on the coefficient carrier, and `GlobalData09`'s
-- `forcingPre` DISCHARGED.
--
-- `Limit/Forcing/Assembly.lean` composes the three-piece majorant, the two lattice sums and the
-- pairing layer into `Limit.sum_comm_pairing_symbolB_le` (`eq:P08-main`), then adds P07's landed
-- background pairing to obtain `Limit.forcingPre_of_solution` -- which is `GlobalData09.forcingPre`
-- in shape, character for character, with `R := Limit.traceR`, `G := Limit.forcingG`,
-- `Cstar := Background.Cstar`, `Csharp := Limit.Csharp'`, `Cflat := Limit.Cflat'` and
-- `kap := Limit.kapOf P`, the last satisfying `4 <= kap` (`Limit.four_le_kappa`), which is
-- `GlobalData09.hkap`. The dissipation term is carried PRE-ABSORPTION, which is what keeps
-- `forcing_of_absorption` a theorem rather than an assumption.
import LandauDamping.Limit.Forcing.Assembly

-- P22 MOMENT-CANCELLATION Layer A (blueprint `_formalization/p22_moment_cancellation.blueprint.md`
-- section 3, items A1-A9; NOT the P22 `GlobalData` packet whose Layer A is
-- `GlobalData/Solution.lean` further down) -- `lem:P08-vSeps-norm` on the GEVREY-WEIGHTED
-- coefficient carrier.
--
-- `Limit/Forcing/MomentNorm.lean` re-runs `Limit/Smoothing/Term.lean`'s `Finset.Iic alpha`
-- combinatorics against the carrier the bootstrap functionals are actually built from. The landed
-- prices were measured in the UNWEIGHTED `sobolevNormQ`; `EnergyBootstrap.enerFun`,
-- `EnergyBootstrap.enerSqFun` and `LandauDamping.dissD` are all `weightedCoeffSq` at
-- `sobolevGevreyWeight r (lam P t) P.s`, so `eq:P08-main` at the TRUE nonlinearity cannot quote
-- them. `gevreyNormB_sepsMoment_le` (`||B v^alpha S_eps b|| <= Gamma_m E(t)`),
-- `dissNormB_sepsMoment_le` (the `M = <grad>^(s/2)` twin) and the two quadratic conversions
-- `enerSqFun_sepsMoment_le` / `dissD_sepsMoment_le` (`<= N_m^2 Gamma_m^2` each) are what
-- Layers B-D consume. The whole chain is FREE OF `eps` -- `0 < eps` is spent only inside
-- `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one`, never in a constant, which is
-- `lem:P08-sigma-deriv`'s point and is visible in every signature.
--
-- Two findings a later reader should not have to reconstruct. (i) The blueprint's item A2, a
-- `Finset` triangle inequality for `ennMixedL2`, was ALREADY LANDED as
-- `Limit.ennMixedL2_finsetSum_le` in `Limit/CauchyRepair/VectorProduct.lean`; it is quoted, not
-- restated, and `PROM-P22-mixedL2-atoms` therefore covers only the two atoms that really are new.
-- (ii) `Limit.aestronglyMeasurable_gevreyMul` and `Limit.aemeasurable_enorm_gevreyMul` MOVED from
-- `Limit/Forcing/Assembly.lean` to `Limit/Forcing/Pairing.lean` in the same commit, names and
-- statements unchanged, so that this module reaches them without importing the P21 assembly.
import LandauDamping.Limit.Forcing.MomentNorm

-- P22 MOMENT-CANCELLATION Layer B (blueprint section 4, items B1-B6) -- `lem:P08-T0` on the
-- coefficient carrier.
--
-- `Limit/Forcing/ShearPairing.lean` prices the ONE pairing shape that all three error families of
-- `prop:P08-decomp` reduce to: `|Re <B x, B (E *_t mu.y)>|` at a bounded outer multiplier `mu`.
-- It is the landed pair `norm_commCoeff_symbolB_term_le_three` + `ofReal_abs_re_comm_pairing_le`
-- with the commutator difference `B(X) - B(Y)` replaced by the bare `B(X)`, hence TWO pieces
-- rather than three: no `lam(t)<Y>^s` factor is produced, so `lem:P08-split-s` never fires and the
-- dissipation summand is absent. Region I absorbs `B(X)` onto the lattice at order `sigma+1` and
-- leaves the datum bare Gevrey (`l^2` lattice sum, `l^1_k` embedding at `r = 0`); Region II keeps
-- the energy carrier and sums the lattice in `l^1`, discarding its `<t>^(q-sigma+1) <= 1`.
--
-- Two findings a later reader should not have to reconstruct. (i) The region split still CANNOT be
-- skipped here -- the region-free `symbolB_prod_le_of_bare` pairs an order-`sigma+1` lattice
-- factor with an order-`sigma+1` datum, so the `l^1_k` embedding would demand `q <= 0`, which is
-- `DEC-P21-region-dichotomy-unusable` in its second form. (ii) `Limit.shearMulCoeff` evaluates
-- `mu` at the OUTER frequency, where `eq:P08-Sindef`/`eq:P08-Soutdef` put it;
-- `shearMulCoeff_dtSymbol_eq_shearDot_dtMul` is the `Nonlinear.dtSymbol_shift` bridge that keeps
-- P21's Bbeta5 quotable against it, and it costs nothing.
import LandauDamping.Limit.Forcing.ShearPairing

-- P22 MOMENT-CANCELLATION Layer C, part 1 (blueprint section 5, items C1-C2 plus the splitting
-- infrastructure) -- the algebra of a `Limit.coeffPairing` slot.
--
-- `Limit/Forcing/PairingSplit.lean` supplies the four moves `prop:P08-decomp` makes across the
-- pairing, each at the cheapest licence it admits: a real multiplier changes slots FOR FREE (the
-- two integrands are pointwise equal), a scalar leaves the first slot CONJUGATED for free
-- (`conj((-i)^n) = i^n`, which is `eq:P08-Sindef`'s own `conj(i^|beta|)`), and a `Finset` sum
-- leaves a slot at two licences per summand (`Limit.PairingSplit`: fibrewise integrability and
-- mode-series summability). That last price is irreducible -- `coeffPairing` is a `tsum` of
-- Bochner integrals and both layers fail independently, so at the junk values the split is FALSE,
-- not vacuous. The landed `coeffPairing_sub_right` pays a strictly stronger `MemLp` price that
-- this chain cannot afford, its summands being shears with no available `L^2` membership.
--
-- The two named items are kept SEPARATE on purpose: `S^in` carries the mismatch symbol in slot one
-- and `S^out` in slot two, the moduli agree, and a wrong slot survives every modulus-level check.
import LandauDamping.Limit.Forcing.PairingSplit

-- P22 MOMENT-CANCELLATION Layer C (blueprint section 5, items C3-C9) -- `prop:P08-decomp` on the
-- coefficient carrier, and `MATH-P22-moment-cancellation` CLOSED by exit (a).
--
-- `Limit/Forcing/QuadDecomp.lean` proves `Limit.re_coeffPairing_regQuadMoment_decomp`:
--   Re <B a_alpha, B (regQuadMoment eps W t a alpha)>
--     = Re <B w_alpha, C_B[w_alpha]>  +  Sum_j Re <B w_alpha, B (momentDropTerm ...)>
--       - Sum_{0!=gamma<=alpha} Re <B (sepsMomentTerm ...), B (Sh'_alpha)>
--       + Sum_{0!=gamma<=alpha} Re <B a_alpha, B (sepsMomentTerm ... (Sh'_{alpha-gamma}))>
-- with `w = sepsMoment eps a`, under the licence bundle `Limit.RegQuadLicence` (GATE P22-D branch
-- (D-i)), which `Limit.regQuadLicence_of_field_eq_zero` inhabits.
--
-- THE REGISTER ENTRY'S FRAMING WAS WRONG ABOUT THE OBSTRUCTION'S REMEDY, and this module is the
-- correction. `MATH-P22-moment-cancellation` said P21's Bbeta5 "does not apply at alpha != 0".
-- Bbeta5 is stated at an ARBITRARY coefficient field and an arbitrary real weight -- there is no
-- multi-index in it -- so it applies at every alpha. What it does not apply to is `g := a alpha`.
-- It applies at `g := sepsMoment eps a alpha`, and the difference between those two instantiations
-- is exactly the source's own three error families. The missing content was never a new
-- cancellation; it is `prop:P08-decomp`, five rewriting steps, all of them algebra on the
-- definitions.
--
-- Two findings a later reader should not have to reconstruct. (i) The sign of the Leibniz step was
-- RECOMPUTED from `Limit.dtMoment_apply`, not transcribed: the repo's `dtMoment` is `L(v^alpha .)`
-- with remainder `+ alpha_j c_(alpha-e_j)`, while `eq:P08-leibniz` is written for `v^gamma (Lh)`
-- with remainder `- gamma_j`, so `eq:P08-decomp`'s `- V_alpha` becomes `+ Sum_j` here. (ii) `0 < eps`
-- is NOT a hypothesis of the identity, though the blueprint prints it -- carrying it would make
-- the statement strictly weaker.
import LandauDamping.Limit.Forcing.QuadDecomp

-- P22 MOMENT-CANCELLATION Layer D, parts 1-2 (blueprint section 6, items D1, D5, D6, D8) --
-- `eq:P08-Csharp`'s constants at the true nonlinearity, `eq:P09-pairings`' forcing, and
-- `eq:P09-E`'s forcing slot DISCHARGED.
--
-- `Limit/Forcing/QuadConst.lean` pins `Limit.CsharpQ` and `Limit.CflatQ` at `eq:P08-Csharp`'s own
-- shape `N_m^2 Gamma_m^2 (M_1 + P Omega_m)` / `N_m^2 Gamma_m^2 M_2`, and `Limit.forcingGQ` at
-- `eq:P09-pairings` read at `eq:reg-profile`'s OWN quadratic term rather than at the commutator
-- spelling. NOTHING LANDED IS WEAKENED: `GlobalData09`'s `Csharp`/`Cflat` are PARAMETERS of that
-- structure, for-all-quantified everywhere downstream, and the only constraint anywhere is a
-- smallness hypothesis that a larger constant makes stricter. `Limit.Csharp'`, `Limit.Cflat'` and
-- `Limit.forcingG` stay exactly as they are and simply stop being the instantiation the endgame
-- uses (`DEC-P22-quadratic-forcing-constants`). All three new constants are FREE OF `eps`.
--
-- `Limit/Forcing/QuadRhs.lean` discharges `Limit.energy_inequality_of_solution`'s `hG` slot at
-- `G := Limit.forcingGQ`. That theorem is NOT edited -- it was landed in the strictly-general
-- `forall G, hG -> (E)(G)` shape precisely so a later packet could supply `hG`, and this is the
-- supply. The item needs no `Limit.RegProfileSolution` (the blueprint prints one): it uses only
-- `S.a` and `S.f0`, so it is stated at an arbitrary pair and is strictly more general.
--
-- GATE P22-C resolved to branch (C-i) in the same commit: `Limit.abs_re_background_pairing_sum_le`
-- is the `hLam`/`hLamSum` block LIFTED OUT of `Limit.forcingPre_of_solution`'s body in
-- `Limit/Forcing/Assembly.lean` and made public. That theorem now calls it with its statement and
-- hypothesis list unchanged, and P22's forcing calls it too -- one proof, two consumers, no
-- duplication debt filed.
import LandauDamping.Limit.Forcing.QuadConst
import LandauDamping.Limit.Forcing.QuadRhs

-- P22 MOMENT-CANCELLATION Layer D, parts 3-5 (blueprint section 6, items D2, D3, D4, D7) --
-- `eq:P08-main` AT THE TRUE NONLINEARITY, and `GlobalData09.forcingPre` at the constants it pins.
--
-- `Limit/Forcing/{QuadError,QuadMismatch,QuadMain}.lean` price the three error families
-- `eq:P08-decomp` leaves beside the exact cancellation, and assemble. Every one of the five shapes
-- in the blueprint's table is the SAME pairing at a bounded outer multiplier, which Layer B priced
-- once, so the work is five substitutions plus the arithmetic: `eq:P08-V`,
-- `eq:P08-Sin`/`eq:P08-Sout` (one lemma, `abs_re_pairing_symbShear_le`, instantiated twice),
-- `eq:P08-step3err`, and finally `thm:P08-main`'s Steps 2-5.
--
-- Three findings a later reader should not have to reconstruct.
-- (i) THE MISMATCH CONSTANT MUST MOVE ACROSS THE PAIRING TOGETHER WITH THE SYMBOL, never extracted
-- first: pulling it out multiplies the pairing by a unimodular complex number, and
-- `|Re(u z)| <= |Re z|` is FALSE at `|u| = 1`, so the estimate would have to leave the `|Re .|`
-- shape `lem:P08-T0` is stated in. `Limit.coeffPairing_gevreyMul_symbMul_symm` does both at once
-- and is the reason C1 and C2 stay separate as STATEMENTS of where each factor lives.
-- (ii) `gamma != 0` IS THE ARCHITECTURE, not a convenience: at `gamma = 0` the transport row's
-- bound is false (the left side grows like `<k,eta>`), and the `gamma = 0` row is exactly the one
-- the exact cancellation eats.
-- (iii) `Limit.sum_comm_pairing_symbolB_le` is quoted AT THE ARBITRARY FAMILY
-- `A := sepsMoment eps a`. P21 stated it at a free moment family, which is why the commutator half
-- of `eq:P08-main` costs nothing here; items A8/A9 then convert its functionals back to the data
-- family's at `N_m^2 Gamma_m^2`, which is where `eq:P08-Csharp`'s own factor comes from.
import LandauDamping.Limit.Forcing.QuadError
import LandauDamping.Limit.Forcing.QuadMismatch
import LandauDamping.Limit.Forcing.QuadMain

-- P22 Layer B items B4-B5 -- `eq:P08-T` at the REGULARIZED density trace, and the density scalar
-- there. `MATH-P08-trace` clause (b), the uniform-in-eps `theta_eps` transfer that P04, P09 and
-- P21 all declined, is DISCHARGED here rather than bypassed.
--
-- `Limit/Forcing/TraceReg.lean` proves `Limit.streamNormA_densityTrace_le_enerFun_uniform`:
-- `||A rho_eps(t)||_{l^2_k} <= CTreg . E(t)` at `FieldTrace.densityTrace eps`, i.e. at the trace
-- of `J_eps f_eps` that the source's `rho_eps` actually is, with `Limit.CTreg` FREE of `eps` and
-- uniform in `t >= 0`, for every `0 < eps <= 1`. The transfer is the landed
-- `LandauDamping.Density.sup_conv_le_of_symbol_le` (`lem:P11-Jsup`) at the bounded symbol
-- `m := Pieps` (`Pieps_le_one` is all the cutoff is used for); the uniformity in `eps` comes from
-- `FieldTrace.integral_thetaepsHeat_mul_gevrey_le` (`lem:P11-heat`), whose `Gamma_*` is eps-free
-- because a Gaussian beats a stretched exponential (`PROM-P20-gaussian-gevrey`). `eps <= 1` is the
-- one new hypothesis and it is free from `GlobalData13.heps_le`, `Density.eps1` being `min 1 (.)`.
--
-- `Limit.traceRreg` is `Limit.traceRof` at the REGULARIZED field `fun tau => Jeps eps (A tau 0)`,
-- so it is an instance of the density-field-generalized chain (GATE P22-B branch (B-i),
-- `DEC-P22-regularized-density`) and NOT a second definition. It RETIRES ALL THREE of
-- `Limit.traceR`'s disclosed departures from `eq:P09-Rfun`: regularized trace (here), Sobolev
-- order `sigma` and punctured lattice (both inherited from `Limit.traceRof`).
import LandauDamping.Limit.Forcing.TraceReg

-- P22 Layer A items A2-A3 -- a GENUINE `Limit.RegProfileSolution` at the unconditionally
-- constructed field. Until this module nothing in the tree constructed one, so every consumer of
-- `eq:reg-profile`'s solution concept (`Limit.volterra_flat_of_solution` and everything downstream
-- of it) was conditional on an object with no exhibited nondegenerate inhabitant.
--
-- `Limit/GlobalData/Solution.lean` matches `Limit.RegProfileSolution`'s seven fields at
-- `a := momentOf (glue c)`: `hvel` is free (`isVelocityMomentFamily_momentOf` is unconditional),
-- `hmeas` needs only fibrewise measurability (`fderiv` is measurable for every function), and
-- `heqn` is the GRADED equation conjunct P22 item A1 added to
-- `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional`, forgotten at
-- `t < 0` and outside `multiIndexLeDeg d (floor P.m)`. `hf0hom` is taken BARE rather than as a
-- `Limit.EquilibriumClass`, which is the one field of that class the construction reads.
--
-- The deliverable `Limit.exists_regProfileSolution_globalData13_unconditional` carries, at that one
-- solution, the datum at every order, the bi-graded a-priori envelope, the smooth fibres, the three
-- `GlobalData13` clauses and the pointwise Gevrey envelope. Nondegeneracy is not a separate
-- conjunct: the datum `f_in` is a binder of the theorem and is taken at `t = 0` at every order.
--
-- CLAUSE 12, added 2026-09-05: CONJUGATE SYMMETRY of the order-`0` field at every real time. This
-- is `Limit.global_bound_of_classes`' `hcconj` licence and `Limit.RegClassResidual.hbconj`, PROVED
-- rather than assumed. `Limit/GlobalData/ConjSym.lean` is the bridge: each member of the horizon
-- family is a Duhamel solution on its own two-sided window from the same datum, and
-- `Limit.conjSymmetric_of_duhamel` propagates conjugate symmetry through it -- the reflected field
-- solves the same problem (`Limit.regProfileRhsZero_conjRefl` is the equivariance) and
-- `Limit.duhamel_unique_long` identifies the two. The horizon family's interval integrability and
-- Duhamel identity were already bound by that proof and used to be discarded, so the clause is
-- free. NOT a discharge of `MATH-P08-conjsym-open`, which is about the EQUIVALENCE "real a.e. iff
-- conjugate-symmetric transform" and its missing Mathlib conjugation law; nothing beneath clause
-- 12 mentions a Fourier conjugation law.
import LandauDamping.Limit.GlobalData.ConjSym
import LandauDamping.Limit.GlobalData.Solution

-- The same construction read ONE VELOCITY MOMENT HIGHER, and with it the qualitative half of
-- obstruction (2) of `MATH-R8-epsilonlimitsetup-uniform-regclass`. The glue theorem's Gevrey
-- conjunct is quantified over an ARBITRARY `Pp : LDParameters d` carrying `GevData d Pp ...`, and
-- the only thing those clauses read off `Pp` is the weight and the moment range. Instantiating it a
-- second time at `Limit.extraMomentParameters P` returns the three `GlobalData13` clauses on
-- `multiIndexLeDeg d (⌊P.m⌋ + 1)` at the SAME weight and the SAME constructed solution -- so
-- `RegClass.hL2Top` and `RegClass.hfinTop` were never short an estimate, only an instantiation.
-- What this does NOT give is the numerical `RegClass.henerTop`; see the register entry.
import LandauDamping.Limit.GlobalData.SolutionTop

-- P22 Layer C items C1-C2 -- `GlobalDataEner.hmod` PROVED at a constructed
-- `Limit.RegProfileSolution`, where `DEC-P19-ener-modulus` recorded only two sufficient conditions
-- and no instance. C1 (`Limit.weightedCoeffSq_ne_top_of_gevBound`) makes the Sobolev-Gevrey
-- coefficient square finite at an ARBITRARY weight radius from a Gevrey envelope at ANY positive
-- radius; the exponent gap `P.s < P.sstar` is what makes every weight radius admissible. That
-- lemma is TRUE and stays, but since `MATH-MAIN-same-exponent` closed it serves only the exempt
-- equilibrium path: on the datum path C1's role is taken by
-- `Limit.weightedCoeffSq_ne_top_of_gevBound_sameExponent`, which buys the same conclusion with a
-- RADIUS gap `mu < lam0` at the single exponent `P.s`.
import LandauDamping.Limit.GlobalData.Modulus

-- P22 Layer C item C2 -- the modulus itself (`Limit.enerModulus_of_solution`), by dominated
-- convergence in `(k, eta)` with the pointwise limit from `RegProfileSolution.heqn`'s
-- `HasDerivAt.continuousAt`. Its Gevrey hypothesis is WINDOW-UNIFORM
-- (`forall T, exists lam' G, forall t in [0,T]`) rather than the blueprint's single uniform `G`,
-- because Layer A's constant is `tau`-GRADED and a uniform one does not exist
-- (`DEC-P22-layerA-gevrey-constant-graded`). Window-uniform is strictly weaker, so C2 is strictly
-- stronger than the printed version.
--
-- It is a SEPARATE module from C1 because it runs on the same-exponent estimate
-- `Limit.exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class`, which sits downstream
-- of `Modulus.lean`; and its fixed dominating weight radius is `lam P 0`, not `P.lam1`, because at
-- one exponent the weight radius must sit strictly below the envelope's and the solution carrier's
-- envelope lives strictly below `P.lam1` (`MATH-MAIN-same-exponent`).
import LandauDamping.Limit.GlobalData.ModulusSolution

-- P22 Layer D infrastructure -- Layer C's Gevrey-envelope workhorse with the SOBOLEV ORDER FREED.
-- Layer C's `Limit.weightedCoeffSq_ne_top_of_gevBound` has an arbitrary weight RADIUS but an order
-- pinned at `P.sigma + 1`; Layer D consumes the orders `sigma + s/2 + 1` (the dissipation slot),
-- `2 sigma + 3` and `sigma + 2` (the commutator pairing, and the `Theta^0` budget on the fibre).
-- The blueprint priced item D1's `hfinD` as "free from C1, because C1's order is a parameter" --
-- it is NOT a parameter -- and this module is the repair, a reduction of C1 to a free order rather
-- than a re-derivation: the order shift `Psi_r = <k,eta>^{r-sigma-1} Psi_{sigma+1}` plus
-- `p := max (r - sigma - 1) 0` absorbs the surplus into a QUARTER of the envelope's radius, so the
-- margin drops from `exp(-(lam'/2) <.>^{sstar})` to `exp(-(lam'/4) <.>^{sstar})` and nothing else
-- changes. No sign hypothesis on the order, hence no case split anywhere in the file.
import LandauDamping.Limit.GlobalData.Envelope

-- R2 Stage B -- the SAME-EXPONENT workhorse. The two lemmas above beat `Psi_{r,mu,s}`, whose Gevrey
-- factor is `exp(+mu <.>^{P.s})`, against an envelope `exp(-lam' <.>^{P.sstar})` at EVERY weight
-- radius `mu`, with no relation between `mu` and `lam'`. The only thing that can pay for an
-- unbounded `mu` against a fixed `lam'` is the exponent gap `P.s < P.sstar`, so at `P.sstar = P.s`
-- those statements are FALSE -- see the register entry `MATH-MAIN-same-exponent`, which carries the
-- counterexample. They are false by design (built to absorb an arbitrary radius against an
-- arbitrary envelope) and no retype repairs them.
--
-- The consumers never needed them. Every object `Limit/GlobalData/Forcing.lean` and
-- `Limit/GlobalData/QuadCancel.lean` feed the workhorse is `S_eps`-regularized
-- (`Limit.sepsMoment`), and such an object carries an envelope at EVERY radius -- the outer
-- Gaussian `exp(-eps^2 <.>^2 / 2)` in every Leibniz summand pays for any `exp(+lam <.>^{P.s})`,
-- because `P.s < 2` (`Limit.gevBound_sepsMoment`, already generic over any `0 < p < 2`). Against
-- that hypothesis (`Limit.GevBoundEveryRadius P.s`) the workhorse is pure bookkeeping: read the
-- envelope at radius `mu + lam' + 1`, spend `mu` on the weight's Gevrey factor, spend `1` on the
-- weight's polynomial factor `<.>^r`, keep `lam'` as the margin. `LDParameters.hs` is used nowhere.
import LandauDamping.Limit.GlobalData.ModulusSameExponent
import LandauDamping.Limit.GlobalData.ModulusSameExponentClass

-- P22 Layer D item D1 -- two of the three clauses `Limit.forcingPre_of_solution` still owes at the
-- constructed solution, which is exactly what `MATH-P21-globaldata09-inhabitation` clause (ii)
-- names. `Limit.hfinD_of_solution` is the dissipation-order finiteness, from the order-free C1
-- above. `Limit.habs_of_solution` is the absolute convergence of the mode series of the commutator
-- pairing, WITHOUT which `Limit.coeffPairing` is Mathlib's junk `0` and every estimate carrying it
-- on the left is false rather than vacuous.
--
-- `habs` costs no region decomposition: it is qualitative, so the crude split
-- `|B(X) - B(Y)| <= B(X) + B(Y)` -- hopeless for `eq:P08-main` itself -- suffices, and the shifted
-- datum is bounded two ways (`||w(Y)|| <= G` and `B(Y)||w(Y)|| <= K0`) leaving a majorant of the
-- OUTER frequency alone. Pairing that against the energy carrier produces the Sobolev orders
-- `2 sigma + 3` at radius `2 lam(t)` and `sigma + 2`, at which the SAME-EXPONENT workhorse
-- (`Limit.exists_sobolevGevreyWeight_everyRadius_exp_le`) returns a stretched-exponential
-- majorant. The lattice side is `Limit.latticeFactorL1_le`. R2 Stage B retyped every hypothesis of
-- this module from a single-radius `P.sstar` envelope to `Limit.GevBoundEveryRadius P.s`.
import LandauDamping.Limit.GlobalData.Forcing

-- P22 Layer D item D1, third clause -- `prop:P07-bg-quantified`'s profile block at the constructed
-- solution's OWN background term `Limit.regBg eps W t (A t 0) (gradVCoeff f0 alpha)`, which is what
-- `Limit.regProfileRhs` contains, not a synthesized object. `Limit.shearDot_of_homogeneous`
-- collapses the lattice convolution because `f0` is spatially homogeneous, and the bilinear
-- Cauchy-Schwarz `Background.norm_sum_mul_le` gives P07's domination at the equilibrium's own
-- velocity-gradient fibre.
--
-- The one transcription seam: `Background.phiOf` puts `i` in front of BOTH Leibniz summands while
-- `Limit.gradVCoeff` puts it in front of the first only, and neither dominates the other in
-- modulus. The repair is a twist of the FAMILY (`Limit.bgProfileFamily`, `-i` at every index but
-- `alpha`), invisible to `Background.thetaZeroSq` because that functional reads only the modulus --
-- which is what keeps the budget `Limit.bgThetaZero` outside the `forall alpha` quantifier.
-- `Limit.EquilibriumClass.hG0bd` is NOT enough for the budget (it constrains `|beta| <= 1` only);
-- what supplies it is `Limit.GevData.hf0gev`, a standing datum hypothesis of Layer A.
import LandauDamping.Limit.GlobalData.Background

-- P22 Layer D item D2 -- `GlobalData09.hI1`/`hI2`, `eq:P09-Ibounds`. THIS is the item GATE P22-A
-- exists for: at P21's `Limit.traceR` (order `sigma + 1`, full lattice, bare trace) the statement
-- is FALSE at every constant, the gap being a frequency power that neither the time weight nor the
-- Gevrey exponential can pay. At `Limit.traceRreg` both sides are measured at the source's own
-- symbol `A` and the estimate is a two-line Hoelder, with `Limit.Cb1Of`/`Limit.Cb2Of` the
-- `L^2(0, infinity)` masses of the time weights. No measurability of `R` in time is assumed and
-- none exists: the non-integrable branch makes the Bochner integral junk `0`, and in the integrable
-- branch the second Hoelder factor inherits measurability from the left-hand integrand.
import LandauDamping.Limit.GlobalData.Trace

-- P22 Layer D item D3 -- `GlobalData09`'s six `IntegrableOn` clauses (`intI1`, `intI2`, `intD`,
-- `intER`, `intQR`, `intG`) at the constructed solution. The blueprint routed all six through
-- Layer E6's joint time continuity; FIVE DO NOT NEED IT AND THE SIXTH IS NOT REACHABLE FROM IT.
-- `intD`/`intER`/`intQR` need `enerFun`, `enerSqFun` and `dissD` continuous in time, and this
-- module proves the underlying weighted coefficient square continuous on `Ici 0` at EVERY real
-- Sobolev order -- which is what `dissD` (order `sigma + s/2 + 1`) needs and what `EnerModulus`,
-- pinned at the energy order, structurally cannot give. `intI1`/`intI2` need `traceRreg`
-- measurable in time, from the SAME modewise hypothesis item D2 already takes. `intG` needs
-- `forcingG` measurable in time, which is unprovable at an arbitrary background family and is
-- therefore an explicit slot (`DEC-P22-forcingG-time-measurability`); its SIZE is not assumed --
-- it comes from `GlobalData09.forcingPre`, majorized by eliminating `R` through `hTr`.
import LandauDamping.Limit.GlobalData.Integrability

-- P22 Layer D item D4, part 1 -- the analytic engine of `eq:P09-E`: differentiation of the
-- Gevrey-weighted coefficient square under `sum'_k int deta` at a MOVING Gevrey radius. The landed
-- `Limit.sq_sobolevNormQ_hasDerivAt` differentiates at a FIXED weight and cannot reach `Q`, whose
-- radius is the shrinking `lambda^dagger(t)`; the radius' own derivative is exactly what produces
-- the dissipation term, at the order `r + P.s/2`, which at `r = sigma + 1` IS `dissD`'s order.
-- Three factors are paid for the majorant: `|lambdadot| <= a.delta` at every real time (no window),
-- the moving radius beaten by a fixed `mu` through `sobolevGevreyWeight_mono_lam`, and -- since
-- `MATH-MAIN-same-exponent` -- the SAME-EXPONENT class-uniform workhorse at a free order, which
-- trades the pinned lemma's `0 <= mu` for the radius gap `mu < lam'`. The vector field's measurability is DERIVED from the
-- pointwise `HasDerivAt` (`Limit.aestronglyMeasurable_of_slope`), not assumed.
-- WARNING: the import order of that file is load-bearing (`HYG-P22-import-order-continuousSMul`).
import LandauDamping.Limit.GlobalData.EnergyDeriv

-- P22 Layer D item D4 -- `(E)`, `eq:P09-E`, i.e. `GlobalData09.energy`, at the constructed
-- solution: the energy identity `d/dt Q = 2 lambdadot D + 2 Re sum_alpha <B v^alpha f, B R_eps>`
-- integrated on `[0,t]` through the landed `EnergyBootstrap.integrated_of_differential`. The
-- forcing slot is at `GlobalData09`'s OWN binder `G`, with the one hypothesis the differential
-- inequality needs. The blueprint's route discharged that slot at `Limit.forcingG` through P21's
-- Bbeta5; BBETA5 DOES NOT APPLY AT `alpha != 0` -- its left slot is the plain shear of one field,
-- while `regQuadMoment` is a Leibniz sum of lower moments -- so the discharge is a named,
-- disclosed gap (`MATH-P22-moment-cancellation`), not an absorbed one.
import LandauDamping.Limit.GlobalData.Energy

-- P22 Layer E items E1-E2 -- `GlobalData13`'s three resolvent fields (`hRmeas`, `hres`, `hid`) at
-- an admissible equilibrium, with `C_R := kappa0 C_W C_f0 lam0` and `gamma := gammaRes C_W C_f0
-- lam0` pinned to `eq:P10a-CRgamma`. E1 is the cast bridge `kernP10 = Density.Kern` (the two
-- kernels differ only in whether `|k|^2` is squared in `R` and coerced, or coerced and squared in
-- `C`); it discharges the second clause of `MATH-P10a-downstream-unconditional`, the one added to
-- that entry on 2026-08-22. The entry's FIRST clause -- every landed P10-P15 theorem still
-- quantifying over an abstract resolvent -- is untouched, so the entry stays open.
import LandauDamping.Limit.GlobalData.Resolvent

-- P22 Layer E item E3 -- the eight analytic licences of `Limit.volterra_hprofile_of_solution`
-- (`hint`, `hi1`, `hi2`, `hFubini`, `hbgxi`, `hnlxi`, `hbgt`, `hnlt`), discharged from the
-- pointwise barrier envelope at `q0 > d`. Two engines (a Gaussian against a bounded fibre; the
-- same majorant on the product with the finite-measure window) applied to two uniform bounds, one
-- per term of `eq:reg-profile`. The threshold `d < q0` is spent in exactly ONE place -- the
-- dominated-convergence proof that the density trace is continuous in time.
-- The item takes joint `(s, eta)` continuity of the solution's fibres as an explicit hypothesis in
-- Layer E6's shape, which the blueprint's dependency list omitted
-- (`DEC-P22-volterra-integrability-needs-E6`).
import LandauDamping.Limit.Profile.VolterraIntegrability

-- P22 moment-cancellation Layer E -- `Limit.RegQuadLicence` and `Limit.QuadEstLicence`
-- DISCHARGED at a constructed `Limit.RegProfileSolution`, closing
-- `MATH-P22-quad-pairing-licences`. Until this layer, `eq:P08-decomp`
-- (`Limit.re_coeffPairing_regQuadMoment_decomp`) and `eq:P08-main` at the true nonlinearity
-- (`Limit.sum_abs_re_pairing_regQuadMoment_le`) were proved under bundles whose ONLY inhabitant
-- was a vanishing field coefficient; they are now statements about a solution.
--
-- Four findings a later reader should not have to reconstruct.
-- (i) EVERY licence in both bundles is one of TWO qualitative statements about a
-- `Limit.coeffPairing` slot -- fibrewise integrability, or absolute mode-summability -- and both
-- follow from ONE pointwise stretched-exponential majorant. `GlobalData/QuadPairing.lean` states
-- that once (`pairingSplit_of_exp_le`, `summable_norm_integral_of_exp_le`) and supplies the
-- majorant from two `Limit.GevBound` envelopes at every Sobolev order. The summability half needs
-- NO measurability at all: `||int f||_e <= int_lower ||f||_e` is unconditional and a
-- non-integrable Bochner integral is `0`.
-- (ii) `Pi_eps`'S FINITE MODE SUPPORT IS WHAT MAKES THE SHEARS TRACTABLE. At
-- `Limit.fieldCoeff eps W c t` both `Limit.shearMulCoeff` and `Limit.commCoeffW` are `Finset`
-- sums over `Limit.regModes`, which gives every `Summable`-in-`l` clause for free, fibrewise
-- measurability of both objects, and their Gevrey envelopes. No lattice decay of the field is
-- used anywhere in the layer.
-- (iii) THE STREAMING SYMBOL COSTS HALF THE GEVREY RADIUS, AND THAT IS FREE.
-- `Nonlinear.dtSymbol` grows like the bracket, so `gevBound_bracket_mul` trades an envelope at
-- radius `2 lam` for one at `lam`. It costs nothing because `Limit.gevBound_sepsMoment` gives
-- `sepsMoment` an envelope at EVERY radius from a POLYNOMIAL order-0 envelope on the data --
-- the retained half-Gaussian of `S_eps` pays for the Gevrey weight.
-- (iv) `eq:P08-symbol-pays` IS UNAVAILABLE FOR THE LICENCE DISCHARGE. It removes the transport
-- rows' growth only for `gamma != 0`, and `Limit.QuadEstLicence` quantifies over all of
-- `Finset.Iic alpha`. The discharge uses the crude bracket bound and pays with radius instead --
-- legitimate here and NOT legitimate in `eq:P08-main`, whose constant must be `eps`-free.
--
-- Only two hypotheses survive, and both are PRE-EXISTING registered licences, not new debt:
-- `ass:P08-R`'s square-summability of the weighted density off the zero mode (a hypothesis of
-- `Limit.forcingPre_of_solution` already) and `MATH-P08-Wreal` / `MATH-P08-conjsym-open`'s
-- conjugate symmetry, discharged from source-level facts by `Limit.fieldCoeff_conj`.
import LandauDamping.Limit.GlobalData.QuadPairing

-- R2 (`MATH-MAIN-same-exponent`), the piece that removes the RAW family's Gevrey hypothesis from
-- the licence discharges rather than merely retyping it.
--
-- `Limit/GlobalData/QuadPairing.lean`'s splits ask for a Gevrey envelope on BOTH paired slots, at
-- the larger exponent `P.sstar`, and reach the pinned `exists_sobolevGevreyWeight_gevBound_exp_le`
-- -- false at equal exponents. But both licence bundles always pair a RAW slot `a alpha` against
-- an `S_eps`-REGULARIZED one, and the two Sobolev-Gevrey weights multiply
-- (`sobolevGevreyWeight_mul_add`): `||gevreyMul r x||*||gevreyMul r' y|| =
-- (Psi_{r+r', 2 lam(t), P.s}*||y||)*||x||`. So the ENTIRE decay is charged to the regularized
-- slot, at the doubled radius and the summed order -- free, by
-- `Limit.exists_sobolevGevreyWeight_everyRadius_exp_le` -- and the raw slot contributes only the
-- sup bound its order-`0` polynomial envelope already supplies. That is why
-- `Limit.regQuadLicence_of_gevBound` now has NO Gevrey hypothesis at all, and why nine of
-- `Limit.QuadEstLicence`'s eleven analytic fields need none either.
import LandauDamping.Limit.GlobalData.QuadPairingSameExponent

import LandauDamping.Limit.GlobalData.QuadEnvelope
import LandauDamping.Limit.GlobalData.QuadCancel
import LandauDamping.Limit.GlobalData.QuadGevrey
import LandauDamping.Limit.GlobalData.QuadForcing
import LandauDamping.Limit.GlobalData.QuadEst
import LandauDamping.Limit.GlobalData.QuadSolution

-- P23 Layer G items G3-G4 -- two residues the `GlobalData` assembly needs and no layer owned.
--
-- `Limit/GlobalData/Density.lean` proves `ass:P08-R` -- the square-summability of the weighted
-- density off the zero mode -- UNCONDITIONALLY at the regularized density. Every declaration of
-- `Limit/Forcing/` and `Limit/GlobalData/` that touches the field carries it as a hypothesis and
-- until now NOTHING in either repository produced one: it was a binder in thirteen places and a
-- conclusion in none. It is free, because after GATE P22-B the consumers state it at
-- `b := Jeps eps a`, and `Jeps` carries the cutoff `Pi_eps` as an OUTER factor, so the summand
-- vanishes off the finite set `Limit.regModes`. No hypothesis on the datum, the potential, the
-- time or `P`. At the BARE density it is not free and is not proved -- the support is infinite
-- there -- which the declaration's own faithfulness note records.
--
-- `Limit/GlobalData/Solution.lean` gains a ninth conclusion, `forall t, IsVelocityMomentFamily
-- (S.a t)`. `Limit.RegProfileSolution.hvel` is the TRUNCATED `On` form; `GlobalData13.hvel` and
-- `Limit.traceRreg_le_enerFun` both want the full one, and it is free from the equation
-- `S.a = momentOf (glue c)` that the proof already binds and used to discard.
import LandauDamping.Limit.GlobalData.Density

-- P23 Layer G items G1, G2 and G2' -- one Gevrey radius and one constant for a whole time window.
--
-- `Limit/GlobalData/GevWindow.lean` turns the two HORIZON-GRADED envelopes the constructed
-- solution carries into WINDOW-UNIFORM ones: `Limit.gevWindow_of_solution` produces
-- `Limit.enerModulus_of_solution`'s `hgev` slot character for character, and
-- `Limit.envWindow_of_solution` produces `Limit.volterra_hprofile_of_solution_of_envBound`'s
-- `hSloc` slot at order `0`. Both are the same observation, and it is NOT a monotonicity argument:
-- the horizon slot is not a real but the covering INDEX `Limit.glueIndex t = ceil |t|`, which on
-- `Set.Icc 0 T` ranges over the finite `Finset.range (ceil T + 1)`, so a `Finset.sup'` dominates
-- every value it takes. **No monotonicity of `Limit.barrierHi` in the horizon is used and none is
-- landed** (only `Limit.barrierHiConst_monotone`, in the ORDER). The one real estimate is in the
-- TIME slot, `Limit.gevFamilyConst_mono_time`: the constant is affine in `|t|` with a nonnegative
-- slope.
--
-- ⚠ THIS REQUIRED FREEING THE RADIUS FIRST, and that is item G1.
-- `Limit.gevUpgradeRadius P tau` MOVES with `tau`, so the landed Gevrey clause is an envelope at a
-- different radius at every time and no single `Limit.GevBound` covers a window -- for radius
-- reasons, not constant reasons. `Limit.gevBound_momentOf_glue_graded_at`
-- (`Limit/Existence/Gevrey/ClosureGlobalHi.lean`) is the landed read-off with the radius freed
-- into a bound variable `0 <= lam' < Pp.lam1`; the chain underneath never mentioned
-- `gevUpgradeRadius`, which entered at exactly three places, so it is a strict generalization with
-- no new proof line, and `Limit.gevBound_momentOf_glue_graded` is now its instance. The
-- radius-free clause is propagated as a further CONCLUSION -- a strengthening, no hypothesis
-- moves -- through `Limit.globalData13_solution_fields_glued_of_family_gev`,
-- `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev`, its `_unconditional`
-- discharge and `Limit.exists_regProfileSolution_globalData13_unconditional`, whose TENTH
-- conclusion it becomes.
--
-- This closes `DEC-P22-layerA-gevrey-constant-graded`, by a different route from the one that
-- entry priced: neither of the two bounds it named (a local upper bound for `gevFamilyConst` by
-- horizon monotonicity, a positive lower bound for `gevUpgradeRadius P tau` on `[0, T]`) was
-- needed, and neither exists. What is NOT claimed is the composition itself: no declaration yet
-- writes `enerModulus_of_solution (gevWindow_of_solution ...)`, which is the `GlobalDataEner`
-- assembly's (`MATH-P21-globaldata09-inhabitation`).
import LandauDamping.Limit.GlobalData.GevWindow

-- `Limit/GlobalData/TimeReg.lean` is P23 Layer H: the TIME regularity of a
-- `Limit.RegProfileSolution`, and the four `GlobalData` obligations that follow from it. Its one
-- idea is that the order-`0` moment field is JOINTLY continuous in `(t, eta)`.
--
-- ⚠ THAT IS NOT A FORMALITY, and the disclosure a later reader must not have to reconstruct is
-- why. Separate continuity in `t` and in `eta` gives NEITHER joint continuity NOR joint
-- measurability -- a separately continuous function is Borel only by a Baire-class argument
-- Mathlib does not have. What makes the joint statement true is a modulus of continuity in `t`
-- that is UNIFORM IN `eta`, and producing it is the whole cost of item H1:
-- `Limit.EnvBound`'s weight is `>= 1` at `q0 >= 0`, so the landed `Limit.norm_regBg_le_envBound`
-- and `Limit.norm_regQuad_le_envBound` bound the equation's right-hand side with a constant free
-- of `(k, eta)`; P23 item G2' (`Limit.envWindow_of_solution`) replaces the horizon-graded budget
-- by one constant on the window; and the mean value theorem on `Set.Icc (-T) T` turns that into a
-- Lipschitz estimate with the SAME constant at every `eta`.
--
-- ⚠ THE SECOND FINDING, and the one that changed a landed signature.
-- `Limit.RegProfileSolution.heqn` records `eq:reg-profile` only for `0 <= t`, and NO other field
-- of that structure constrains the moment family at `t < 0` at all. A bundle that is arbitrary
-- (but bounded, and smooth in `eta`) on the negative half-line satisfies every hypothesis the
-- blueprint lists for item H1 while failing its conclusion, so joint continuity on all of
-- `R x E` -- which `Limit.volterra_integrability_of_solution` takes as its GLOBAL `hcont`,
-- because the landed `hbgxi`/`hnlxi` quantify over every real time -- is NOT derivable from the
-- bundle. `Limit.continuous_solution_in_time` therefore takes the equation at every real `t` as a
-- named hypothesis `heqnR`, and the same commit made that hypothesis a free ELEVENTH conclusion
-- of `Limit.exists_regProfileSolution_globalData13_unconditional`: the glued construction's own
-- equation is already global, and that proof was discarding everything below `t = 0`. Nothing
-- about the construction changed and no hypothesis moved.
-- `DEC-P23-regprofilesolution-heqn-one-sided` records the finding and the two rejected routes.
--
-- What lands with it: `Limit.measurable_densityTrace_of_solution`, which is verbatim FOUR distinct
-- landed binders that no theorem supplied (`Limit.hI_of_traceRreg`'s and
-- `Limit.measurable_traceRreg`'s `hmeas`, `Limit.integrable_of_solution_scalars`'s `hrho`, and
-- `GlobalData13.hrhomeas`); `Limit.continuous_traceRreg_of_densityTrace`, which upgrades
-- measurability of `R` to continuity because at the REGULARIZED density the mode sum is finite;
-- and `Limit.hfinRho_of_solution`, `GlobalData13.hfinRho`, which needs neither joint continuity
-- nor any measurability hypothesis. What is NOT claimed is any composition: no declaration yet
-- feeds `continuous_solution_in_time` to `volterra_integrability_of_solution`, which is P23 item
-- I2, so at THIS point `DEC-P22-volterra-integrability-needs-E6` is restated rather than closed.
-- (It CLOSES further down, at `Limit/GlobalData/Data13.lean`, where item I8 derives `hcont` and
-- `hf0cont` instead of binding them. The two notes below are staged, not contradictory.)
import LandauDamping.Limit.GlobalData.TimeReg

-- `Limit/GlobalData/{VoltFields,VoltSplit,VoltEqn}.lean` are P23 Layer I items I1 and I2: the
-- Volterra equation `eq:P11-D-exact-flat` at the constructed solution, i.e. `GlobalData13.hvolt`
-- at GATE P23-A branch (A-i) (`DEC-P23-source-split`, now CLOSED). Three files, one idea each.
--
-- `VoltFields` is item I1: `Limit.profileHnl` -- the nonlinear source the regularized PROFILE
-- equation produces -- IS `Density.Hnl`, the nonlinear source the P13 DENSITY tree splits into
-- `T_HL + T_nl`. The two were written by different packets against different conventions, and
-- this is the first statement that needs them to be the same object.
-- ⚠ It is a FOUR-FACTOR match and it is done one `have` at a time, for the reason
-- `Limit/Profile/Volterra.lean`'s own docstring gives at the first occurrence of this seam: each
-- reconciliation is individually `rfl`-or-`ring`, so a sign error in one factor would be absorbed
-- by `ring` on the aggregate and produce a true-but-different identity that
-- `Density.Hnl_eq_THL_add_Tnl` would then consume without complaint. `Density.cdot` is not `inner`
-- precisely so that nothing conjugates here. The punctured and the full lattice sums agree
-- UNCONDITIONALLY -- `FieldTrace.fieldCoeff_zero`'s `k_j` prefactor kills the `l = 0` term with no
-- hypothesis -- which is why `Limit.shearDot_reg_eq_finsetSum` is not used: the lattice sum sits
-- inside the velocity-frequency integral on BOTH sides, so the integral never crosses it.
-- ⚠ The blueprint's printed I1 signature is FALSE at `t < 0` (`Limit.profileHnl` integrates over
-- the interval `0..t`, `Density.Hnl` over the set `Set.Ioc 0 t`); the landed statement adds
-- `0 <= t`, which is the source's own domain (`prop:P11-volterra-flat` defines `H^{nl}` for
-- `t` in `[0,T]`), and DROPS the two printed hypotheses nothing uses.
-- `DEC-P23-i1-forward-time` records both.
--
-- `VoltSplit` discharges the five analytic slots of `Density.Hnl_eq_THL_add_Tnl`, which that
-- module's own docstring carries as hypotheses because "nothing in the landed tree currently
-- produces the dominating function". At the REGULARIZED density it is free: `Pi_eps` gives the
-- lattice sum finite support (P23 item G4's mechanism, one layer over), so the `tsum` is a
-- `Finset.sum`; the flat outer regularizer's Gaussian symbol pays for the one power of `xi` the
-- streaming symbol costs, giving the same `Limit.volterraNlBound` for ANY contraction; and the
-- region indicator is the indicator of an OPEN set in `(tau, xi)`, hence measurable. That last
-- point is why P22 item E3's two Gaussian engines now take `Measurable` rather than `Continuous`
-- hypotheses -- a strict generalization, made in place with all six call sites re-pointed rather
-- than duplicated (`DEC-P23-gaussian-engines-measurable`).
--
-- `VoltEqn` is item I2 itself. ⚠ The disclosure worth keeping: the kernel-defect step needs
-- `Density.Kflat(t-tau,k)` times the density trace to be integrable on the window, and the time
-- regularity of `Kflat` is blueprint item I5, which this item does NOT own. It is not needed --
-- that product is exactly `-Density.bgTrace` (`Density.bgTrace_eq_neg_Kflat_mul`, unconditional),
-- whose window integrability is the `hbgt` clause of `Limit.volterra_integrability_of_solution`,
-- already spent by the step above it. The four source pieces are BINDERS carrying their
-- `Gevrey/GlobalClosure/Data.lean` defining equations, so the theorem is the `hvolt` field at any
-- pinning satisfying them -- in particular at (A-i), where `hHsplit` is then `rfl`.
-- `DEC-P22-volterra-integrability-needs-E6` is still open AT THIS MODULE (it closes at
-- `Data13.lean` below): item I2 threads `hcont` and
-- `hf0cont` through in exactly the shapes P23 item H1 and `Limit.MomentData.hf0sm` produce, so
-- the shape can no longer drift, but it threads them as its own BINDERS. They are discharged
-- where the solution is obtained rather than assumed -- item I8 -- because
-- `Limit.continuous_solution_in_time` needs `heqnR`, which only
-- `Limit.exists_regProfileSolution_globalData13_unconditional` supplies.
import LandauDamping.Limit.GlobalData.VoltFields
import LandauDamping.Limit.GlobalData.VoltSplit
import LandauDamping.Limit.GlobalData.VoltEqn

-- `Limit/GlobalData/{SourceHin,SourceReact,SourceDefect,Vsum,Data13}.lean` are P23 Layer I items
-- I3-I8: the rest of `GlobalData13`'s density block, and then the FIFTY-TWO-FIELD TERM itself.
--
-- `SourceHin` (I3) is the only continuity statement of the five: in
-- `H^in(t,k) = int Theta_eps(tk - xi) Pi_eps(k) fhat^in_k(xi) dxi` only the heat kernel's centre
-- moves with `t`, so the majorant is uniform in time and no window and no budget enter. The
-- majorant is the initial class's OWN weighted sup bound: `Limit.InitialClass.hbddin` bounds the
-- fibre against `sobolevGevreyWeight (sigma+b+5) lam1 P.s`, which dominates
-- `<k,xi>^{sigma+b+5}` at `lam1 >= 0`, and `sigma + b + 5 > d`. That envelope is PER MODE, so it
-- is not a `Limit.EnvBound` and the landed `continuous_integral_thetaepsHeat_mul_of_envBound` does
-- not apply; the single-mode static-fibre engine here is that theorem with the field's time
-- dependence removed.
--
-- ⚠ `SourceReact` (I4) is MEASURABILITY, NOT CONTINUITY, and the reason is mathematical rather
-- than economical. `Density.indHL` is the indicator of the OPEN set `Density.HLregion`, so the
-- integrand jumps as `tau` crosses the region boundary; the statement `GlobalData13.hTHLmeas` and
-- `hTnlmeas` ask for is measurability, and that is what is proved. It is the same fact that made
-- P22 item E3's two Gaussian engines take `Measurable` rather than `Continuous`
-- (`DEC-P23-gaussian-engines-measurable`). BOTH `t`-slots move -- the kernel's centre `t.k` and
-- the upper limit of the `tau`-window -- so the argument runs on the product and never fixes one:
-- `Limit.measurable_flatNlSum` for the `Theta`-free part, then
-- `MeasureTheory.StronglyMeasurable.integral_prod_right'` twice, once to integrate out `xi` and
-- once for the moving window folded into an indicator of `{(t,tau) | 0 < tau <= t}`.
--
-- `SourceDefect` (I5, I6). ⚠ `Density.Kflat` is STILL never differentiated, integrated or
-- estimated: the identification `Kflat(t-tau,k) * rhohat(tau,k) = -Density.bgTrace` that made item
-- I2's kernel step free is used again one derivative-order lower, so the defect's measurability in
-- `(t, tau)` comes from `Limit.continuous_regBg_of_envBound` and not from any time regularity of
-- `Kflat`, which nothing in the tree has. ⚠ The second disclosure: `hHint` does NOT come from the
-- four source pieces. `H` is only MEASURABLE in `t` (I4 is measurability for the reason above), so
-- window integrability cannot be read off continuity of the summands -- it is read off the
-- equation instead, `H = rhohat - int Kern . rhohat` a.e. by item I2, where `rhohat` is continuous
-- (item H2) and the Volterra term is bounded by the sup of a continuous function on the compact
-- square `[0,T]^2`.
--
-- ⚠ `Vsum` (I7) is the one place in Layer I where item H1's JOINT statement is spent on something
-- other than feeding a landed engine. `Density.Phisharp` is a supremum over the CONTINUUM `R^d`,
-- and a pointwise supremum over an uncountable index set is not measurable in general --
-- `Measurable.iSup` demands `[Countable iota]` and there is no way around it. Joint continuity of
-- the fibre in `(tau, eta)` is what rescues it: `{eta | f eta <= S}` is closed and
-- `EuclideanSpace R (Fin d)` is separable, so `TopologicalSpace.denseSeq` makes the supremum
-- countable. Separate continuity in `tau` and in `eta` would not support this step.
--
-- `Data13` (I8) is the term. All 52 fields: 12 pinned (so `hHsplit`, `hHinf`, `hTHLf_eq`,
-- `hHdeff_eq` are `rfl` and `hTnlf_eq` is the landed `Density.Tnl_eq_hsplit_rhs`), 12 from
-- `Limit.EquilibriumClass`/`Limit.InitialClass`, 4 from
-- `Limit.resolvent_fields_of_equilibriumClass`, 13 from Layers H and I of this packet, and 11
-- BINDERS this item does not own -- `heps_le` (the `eq:P13-eps0` regime, which travels with the
-- headline's `forall eps`), `hW`/`hW'` (item J1), and the eight solution-side clauses that
-- `Limit.exists_regProfileSolution_globalData13_unconditional` and
-- `Limit.gevWindow_of_solution` supply and that item J3 composes. `hinit` is NOT among them: it is
-- `congrArg mixedCoeffUncurry` of the datum pinning, so blueprint item J1(d) is already
-- discharged. The five pinning equations in the conclusion are load-bearing -- without them the
-- all-zero bundle inhabits the type (`run_acceleration.md` section 7, twice; `scatteringData_zero`
-- is the live precedent).
-- `DEC-P22-volterra-integrability-needs-E6` CLOSES here: item I8 derives `hcont` from
-- `Limit.continuous_solution_in_time` and `hf0cont` from `Limit.EquilibriumClass`, so item I2's
-- two binders are discharged where the solution carries its equation at every real `t`.
import LandauDamping.Limit.GlobalData.SourceHin
import LandauDamping.Limit.GlobalData.SourceReact
import LandauDamping.Limit.GlobalData.SourceDefect
import LandauDamping.Limit.GlobalData.Vsum
import LandauDamping.Limit.GlobalData.Data13

-- `Limit/GlobalData/{Transcribe,GevWindowRhs,ForcingPair,Assembly,Headline}.lean` are P23 Layer J,
-- the packet's deliverable: `LandauDamping.GlobalData` inhabited from the admissible classes
-- alone, and `thm:P14-main` at that bundle.
--   * `Transcribe` is item J1(b)/(c): `GlobalData13.hW'` at `C_W' := C_W`, and
--     `GlobalDataEner.hfin` at the BASE-TIME radius `lam P 0`. The latter does NOT follow from
--     `GlobalData13.hfinA` -- `lam` is antitone, so `hfinA`'s radius carries the SMALLER weight
--     and finiteness does not transfer up a weight (`DEBT-P23-enermodulus-hfin-direction`). Item
--     J1(a) is not here: `Limit.latticeNorm_mul_norm_W_le` has been landed since the existence
--     layer.
--   * `GevWindowRhs` is an ENABLER the blueprint's item list does not name.
--     `Limit.energy_inequality_of_solution` takes its Gevrey slot with the solution AND the
--     vector field `regProfileRhs` under ONE radius and ONE constant on a whole window; item G2
--     supplies only the first conjunct, and nothing in the tree supplied the second. The same
--     finite-glue-index `Finset.sup'` as `Limit.gevWindowConst`, now over the covering indices
--     AND the truncated multi-index range.
--   * `ForcingPair` is item J2(b): `(E)`'s forcing slot at `G := Limit.forcingGQ ...`. The
--     quadratic row's `PairingSplit` is already a field of `Limit.RegQuadLicence` (`hSplitO`)
--     once `Limit.sepsMoment_eq_finsetSum_term` and `Limit.PairingSplit.finsetSum` are applied,
--     so no measurability of `regQuadMoment` is needed.
--   * `Assembly` is item J3, and `Headline` item J4 -- the first statement in this project in
--     which `thm:P14-main`'s conclusion holds with NO `GlobalData` hypothesis.
-- Item J2(a) is an EDIT to `Limit/GlobalData/Integrability.lean`: item D3 generalized over an
-- abstract forcing, with the landed `Limit.forcingG` form re-derived as the instance so that no
-- statement is lost (`DEC-P23-intG-generalization`, GATE P23-C branch (C-i)).
-- ⚠ J4 is unconditional ON THE BUNDLE, not unconditional. THREE analytic licences travel on both
-- J3 and J4 as an explicit hypothesis -- `hf0meas`
-- (`DEC-P23-headline-licences`, GATE P23-B branch (B-i)). The fourth, `hcconj`, was removed
-- 2026-09-05: it is clause 12 of `Limit.exists_regProfileSolution_globalData13_unconditional`,
-- proved by ODE uniqueness rather than assumed, and its earlier attribution to
-- `MATH-P08-conjsym-open` was too pessimistic -- that entry is the EQUIVALENCE "real a.e. iff
-- conjugate-symmetric transform", not bare symmetry of one constructed object, and it stands.
-- Any sentence claiming `thm:P14-main` is now unconditional is still false.
import LandauDamping.Limit.GlobalData.Transcribe
import LandauDamping.Limit.GlobalData.GevWindowRhs
import LandauDamping.Limit.GlobalData.ForcingPair
import LandauDamping.Limit.GlobalData.Assembly
import LandauDamping.Limit.GlobalData.Headline

-- The EPSILON-FREE energy budget, read at a single time -- obstruction (1) of
-- `MATH-R8-epsilonlimitsetup-uniform-regclass`, which said no single `M` comes from the
-- construction's own `Limit.barrierHi` (rate `~ eps^{-1}`, value `~ e^{C/eps}`) and named P14's
-- budget as the eps-free source. Two things had to be arranged and BOTH were named by correction
-- (5'): `C_HL` must be bound BEFORE the bundle, which is what `global_bound_uniform` does and
-- `global_bound_of_classes` does not, so the smallness threshold is one threshold and not a family
-- of them; and `Ener_eps` is a RUNNING SUPREMUM, so `Ener_eps <= B` bounds a single time only
-- through a `BddAbove` witness -- Mathlib's real `sSup` is 0 on an unbounded set, which would make
-- the hypothesis vacuous. `GlobalData.bddAbove_enerFun` is that witness and is a theorem, not an
-- assumption. `exists_globalData_of_classes` grew four exposing conjuncts for this (the solution
-- itself with `G.fcoeff = mixedCoeffUncurry . S.a`, the order-0 reflection symmetry, the Gevrey
-- finiteness at the RUNNING radius `lam P t`, and the two structural clauses
-- `regClass_of_globalData` spends); its proof already bound every one of them.
import LandauDamping.Limit.GlobalData.EnerBudget

-- P15 Layer D (`prop:P15-cauchy`, blueprint `_formalization/p15de_epsilon_limit.blueprint.md`).
-- D-A: the eps-uniform mode sums for the REGULARIZED field, at the same constants as the bare
-- ones. The content is planner finding F1: `lem:P15-field`'s only use of the datum is its Step-2
-- trace bound, so promoting that step to a hypothesis (`bareFieldCoeff_mode_sum_le_of_trace` and
-- the `_of_trace` forms in `Limit/CauchyRepair/FieldXlow.lean`, both EDITS to landed proofs with
-- the landed statements re-derived unchanged) makes the regularized field a corollary rather than
-- a re-derivation -- the heat average and the mode cutoff cost nothing, because `Theta_eps >= 0`
-- has unit mass and `|Pi_eps| <= 1`.
import LandauDamping.Limit.RegFieldModeSum

-- R2 Stage 1 (`_formalization/r2_datum_mollification.blueprint.md`): the datum mollifier
-- `Limit.mollifyDatum = FieldTrace.Seps delta` applied to the initial family, its manufactured
-- `s_star` envelope at the explicit finite constant `Gin * exp(lam1^2/(4 delta^2))`, and the
-- contraction `weightedCoeffSq_Seps_le` -- mollifying never increases a weighted norm, at EVERY
-- weight, with constant 1. The module docstring records what Stage 1 measured about Stage 2: the
-- headline's quantitative datum input is `SmallData`, whose norm `gevreyNormSharp` sits at the
-- exponent `s_star`, not at the source's `s`, and `datumGevreyS_le_gevreyNormSharp` is the
-- comparison between the two -- in the direction that does NOT let the public datum bound it.
import LandauDamping.Limit.DatumMollifier

-- R11 Part A, items A1-A2 and A6-A9/A15: the datum class is a THEOREM, not a hypothesis.
-- `Limit.InitialClassAt P lam' f_in` (P13 H27-H31 at a parameter radius) is constructed from the
-- `MomentData`/`GevData` the public headline already carries, at any `lam' < lam1`; at
-- `lam' = lam1` the fields are P13's verbatim and the class is NOT derivable, because the
-- polynomial weight `<k,xi>^{sigma+b+5}` has no radius surplus to be paid for with. This is what
-- discharges the `InitialClass` licence of `DEC-R10-fielddamping-sibling-not-headline`.
import LandauDamping.Limit.DatumRadius

-- R6/R7 Stage A (`_formalization/r6r7_bmm_ptwise.blueprint.md`): BMM's `lem:Ptwise` -- the
-- POINTWISE-IN-TIME, summed-over-all-modes density bound `‖Aρ̂(t)‖² <= K4·⟨t⟩·ε²`, which replaces
-- `Limit.damping_modewise` as R6's and R7's shared input and costs only a linear-in-`t`
-- polynomial loss instead of that route's cube root (and its `lam1 > (3/2)lam2` constraint on the
-- public theorem). The quantity is `Rho_eps`'s own integrand at a fixed time
-- (`Limit.rhoPtSq_eq_rhoIntegrand`), and the decomposition is this project's own: `hvolt`'s
-- `H^in + T_HL + T_nl + H^def` plus the resolvent term. Items 2 and 3 -- the initial-data term
-- (sup-embedding) and the linear/background term (`lem:P10-kernel-major` plus Cauchy-Schwarz
-- against `ctrl:Mid`) -- are PROVED here; the reaction, transport/remainder and defect terms are
-- explicit hypotheses of `Limit.ptwise_density_bound`, because BMM's reaction step needs a
-- POINTWISE-IN-TIME column mass `sup_{tau,l} sum_k Kbar(t,tau,k,l)` and this repository's landed
-- `Echo.res_col_bound`/`echo_col_bound` bound the `t`-INTEGRATED one
-- (`_formalization/deferrals.yaml#MATH-R6R7-ptwise-column`). `Limit.damping_modewise` is
-- untouched.
-- Stage A is split across three layer modules plus the assembly shell: `PtwiseSplit` is the
-- quantity `Limit.rhoPtSq` and the five-term Cauchy-Schwarz split (item 1); `PtwiseInitial` is
-- the constants `CinPtAt`/`CinPt` and the initial-data term (item 2); `PtwiseBackground` is the
-- generic causal-convolution Cauchy-Schwarz, the constant `KbgPt` and the linear/background term
-- (item 3); `PtwiseDensity` keeps `K4Pt` and `ptwise_density_bound` and re-exports the three.
import LandauDamping.Limit.GlobalData.PtwiseSplit
import LandauDamping.Limit.GlobalData.PtwiseInitial
import LandauDamping.Limit.GlobalData.PtwiseBackground
import LandauDamping.Limit.GlobalData.PtwiseDensity
-- `Limit/GlobalData/PtwiseReaction` closes the reaction half of that entry: `thm:P12-main` at a
-- FIXED time (`rhoPtSq_THL_le`), proved by replacing `thm:P12-main`'s Step 3 with the fixed-time
-- Schur test, whose new input is the pointwise column mass of `Echo/ColumnPointwise` and
-- `Reaction/Remainder/ColPtwise`. `hreac_of_bounds` puts its conclusion in `ptwise_density_bound`'s
-- own `hreac` shape.
import LandauDamping.Limit.GlobalData.PtwiseReaction
-- `Limit/GlobalData/PtwiseDefect` closes the defect half: `thm:P11-defect-repaired` at a FIXED
-- time. No `<t>` at all there -- the defect kernel is a genuine causal convolution, so the
-- fixed-time estimate is a plain Cauchy-Schwarz in `tau`; the one new quantity is the kernel's
-- `L^2` mass, got from its landed `L^1` mass by `m^2 <= (sup m) m`.
import LandauDamping.Limit.GlobalData.PtwiseDefect
-- `Limit/GlobalData/PtwiseTransport` closes the transport/remainder half: `thm:P11-easy` at a
-- FIXED time. Also no `<t>`: that theorem's two Schur factors are `k`-DIAGONAL scalar time
-- kernels, whose pointwise-in-time column mass collapses to the kernel value itself, and both are
-- bounded by a constant. Only the reaction kernel, which is not diagonal and carries a `t - tau`
-- factor, pays BMM's `<t>`.
import LandauDamping.Limit.GlobalData.PtwiseTransport
-- `Limit/GlobalData/PtwiseField` is R6/R7 Stage B's field half: `cleanLD`'s characteristic-line
-- endpoint, summed off the pointwise density bound against `|W-hat(k)| <= C_W |k|^{-2}`. It is
-- where the retired route's `lam1 > (3/2) lam2` constraint DISAPPEARS: `rhoPtSq` carries the
-- undegraded radius `lam(t)`, so the comparison needed is only `lam2 < lam_inf`, already in
-- `LDParameters`. `lem:Ptwise`'s single `<t>` is paid out of the weight's own `<t>^{2b}`.
import LandauDamping.Limit.GlobalData.PtwiseField
-- `Limit/GlobalData/PtwiseInstance` is the WIRING that makes the two above non-vacuous:
-- `ptwise_density_bound` instantiated at `LandauDamping.GlobalData` -- the same bundle
-- `global_bound` (`thm:P14-main`) consumes and `exists_globalData_of_classes` constructs -- with
-- `hreac`, `htr` and `hdef` all supplied from the landed fixed-time estimates rather than
-- assumed. `nb_source_le_of_globalData` is the one piece `assembly_flat` never exported: the
-- Volterra SOURCE's mass `N_b[H] <= B_H eps0`, which is what the resolvent term consumes.
-- The instantiated conclusion is `forall^ae t`, not `forall t`, and that is not slack in the
-- estimate: `GlobalData13.hvolt` states the Duhamel identity only a.e., so `volterra_solve`
-- returns `rho-hat = H + R*H` only a.e., and no stronger form exists in this tree.
import LandauDamping.Limit.GlobalData.PtwiseInstance
-- `Limit/GlobalData/PtwiseUniform` is R10 carrier (b)'s Checkpoint 1: the SAME two bounds with
-- `C_HL`, `K` and `K_F` all chosen BEFORE the regularization scale -- `exists C_HL K K_F, forall
-- eps in (0,1] below eq:P13-eps0, exists A rho, ...`. Three moving parts: `global_bound_uniform`
-- in place of `global_bound` (the swap `Limit/RegLicence/Numerical` made on the density side),
-- the bundle quantified inside the pointwise constants (the scale survived only in
-- `Cdefflat * eps * Brho` and `eps^2 * KdefPt * Brho^2`, both spent against `eps <= 1`), and the
-- Gevrey budget pinned by the new `G.data13.G0 = EC.G0` conjunct of
-- `exists_globalData_of_classes`. It does NOT by itself close
-- `MATH-R10-comparator-carrier-gap`: see the module docstring for the family-identification step
-- that still stands between this and the `eps -> 0` limit.
import LandauDamping.Limit.GlobalData.PtwiseUniform
-- `Limit/GlobalData/PtwiseHeadline` composes that with item J3 (`exists_globalData_of_classes`),
-- exactly as `Limit/GlobalData/Headline` composes `thm:P14-main` with it and at the same bundle:
-- BMM's `lem:Ptwise` and `cleanLD`'s field clause at a CONSTRUCTED, pinned solution, with no
-- `GlobalData` hypothesis. Unconditional ON THE BUNDLE only -- `global_bound_of_classes`'s four
-- analytic licences and every regularized-construction departure travel here unchanged.
import LandauDamping.Limit.GlobalData.PtwiseHeadline

-- R8 Stage 1b -- the GENUINE pointwise Gevrey decay of the landed `alpha = 0` epsilon-limit
-- representative, closing `_formalization/deferrals.yaml#MATH-R8-limitCoeffRep-pointwise-decay`.
-- `PointwiseGevrey/Fibre` reads the fibres of `weightedCoeffSq` at an ARBITRARY mixed weight, in
-- the direction `FieldModeSum` does not: a finite TOTAL mass forces EVERY fibre into `L2` (not
-- merely almost every), because the lattice slot of `coeffMeasure` carries counting measure. That
-- is what turns `RegClass.hfin`'s Gevrey conjunct into the `hL2` slot of the sup embedding.
-- `PointwiseGevrey/Regularized` runs `fiber_sup_le_moment_sum_on` at `(mu, p, r) = (lam(t), P.s,
-- sigma - d)` on the regularized profiles, uniformly in the scale. The Sobolev order drops by a
-- full `d + 1` below the energy's own `sigma + 1`: the `S3` bundle also wants each weighted moment
-- fibre in `L1`, and that order is what a Cauchy-Schwarz against `<k,eta>^{-(d+1)}` costs.
-- `PointwiseGevrey` passes the bound to the limit -- NO a.e.-bridge is used or needed, since
-- `limitCoeffRep` is a POINTWISE limit of the regularized moments -- and proves the limiting fibre
-- continuous in `eta`, by reading the landed uniform-Cauchy estimate in the `eta` slot rather than
-- the `t` slot (`uniformCauchySeqOn_regZeroMoment_index`, the generalization of P15 Layer E's
-- item 3 that also reproves it).
import LandauDamping.Limit.EpsilonLimit.PointwiseGevrey.Fibre
import LandauDamping.Limit.EpsilonLimit.PointwiseGevrey.Regularized
import LandauDamping.Limit.EpsilonLimit.PointwiseGevrey

-- R8 Stage 1 -- the classical physical-space reconstruction `F` from the landed `alpha = 0`
-- coefficient result (`_formalization/r8_classical_reconstruction.blueprint.md`, items 1-3 only).
-- `ClassicalReconstruction/Decay.lean` answers the blueprint's "check, don't assume" item 1:
-- `mixedBracket k eta = sqrt(1 + |k|^2 + ||eta||^2)` is JOINT, so one exponential hypothesis feeds
-- both the velocity-side integrability and the lattice-side summability, and the `x`-direction
-- needs no estimate of its own. Two elementary facts are new there and are in neither Mathlib nor
-- this repo (whose landed lattice sums are Gaussian in `|k|`, the wrong comparison direction):
-- `summable_exp_neg_mul_latticeNorm` and `integrable_pow_norm_mul_exp_neg_mul_jbr`.
-- `ClassicalReconstruction/Synthesis.lean` is the velocity inversion in THIS repo's `2pi`-free
-- convention (`e^{i<eta,v>}`, matching `Nonlinear.dtSymbol` and `PeriodicSynthesis.fourierMode`),
-- with a single bridge `velocitySynthesis_eq_fourier` to Mathlib's `2pi`-carrying `F`.
-- `ClassicalReconstruction.lean` builds `F` and proves it `C^infinity` in `v` and continuous in
-- `x` SEPARATELY. Joint `C^1_{t,x,v}` is Stage 2 and is deliberately absent. The decay hypothesis
-- IS discharged at the landed `limitCoeffRep`, by
-- `EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep` out of Stage 1b, so the two
-- `EpsilonLimitSetup.*` checkpoints take no decay hypothesis at all.
-- `ClassicalReconstruction/GevreyTails.lean` discharges the `s < 1` remark that `Decay.lean`'s
-- scope note left open: the `0 < s` analogues of that module's two ANALYTIC-endpoint tail facts.
-- Needed because `LDParameters` forces `P.s < P.sstar <= 1` strictly, so `s = 1` is unavailable
-- from the project's own Gevrey weight `exp(lam * <k,eta>^{P.s})`. The scalar layer is NOT proved
-- there: it is the landed `Analysis.rpow_mul_exp_neg_rpow_le` (AnalysisBase, promoted at
-- `PROM-P20-gaussian-gevrey`), spent twice against the `p`-series of
-- `Limit/Existence/Barrier/L2Class.lean` at the concrete order `q0 = d + 1`. The lattice statement
-- is at `latticeBracket` (`<k> >= 1`), not `latticeNorm`, deliberately.
import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction.GevreyTails
import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction

-- R8 Stage 2 -- JOINT regularity of the reconstruction, the packet's genuinely new content.
-- `JointRegularity/Uniform.lean` removes the one obstruction Stage 1 left in the time direction:
-- Stage 1's decay instance produces the pair `(gevreySupConst d P t M, lam P t)`, which MOVES with
-- `t`, so no majorant survives a `t`-quantifier. `lam` is antitone (a tail integral of a positive
-- integrand) and `Csup` is monotone in the rate (the landed P11 `Csup_mono_mu`), so
-- `(gevreySupConst d P 0 M, lam P T)` serves the whole horizon. No new estimate.
-- `JointRegularity/Continuity.lean` transports the landed coefficient-level time continuity
-- through the double inversion -- uniform convergence of the `k`-series in `(t,z)` jointly, then
-- dominated convergence in the `eta`-integral -- giving JOINT `C^0_{t,x,v}`, which closes
-- `MATH-R8-reconstruction-time-continuity`.
-- `JointRegularity/ProfileDeriv.lean` is the two frequency multipliers: `i k` on the position slot
-- (the `k`-series differentiated termwise by `hasFDerivAt_tsum`, at the majorant with one extra
-- `|k|`) and `i eta` on the velocity slot. The multipliers carry NO `2pi`, matching this repo's
-- characters and `Nonlinear.dtSymbol`.
-- `JointRegularity/SpaceDeriv.lean` differentiates under the `eta`-integral and gets the genuine
-- JOINT Frechet derivative in `(x,v)`, plus `ContDiff R 1` at each frozen time and joint
-- continuity of that derivative in `(t,x,v)`.
-- `JointRegularity.lean` instantiates all of it at the landed `epsilon`-limit, unconditionally.
-- The `d_t` slot of blueprint Checkpoint 2 is not in THAT file; it is supplied by the five
-- modules below (`MATH-R8-time-derivative-decay`, closed).
import LandauDamping.Limit.EpsilonLimit.JointRegularity.Uniform
import LandauDamping.Limit.EpsilonLimit.JointRegularity.Continuity
import LandauDamping.Limit.EpsilonLimit.JointRegularity.ProfileDeriv
import LandauDamping.Limit.EpsilonLimit.JointRegularity.SpaceDeriv
import LandauDamping.Limit.EpsilonLimit.JointRegularity

-- R8 Stage 2e-2i -- the `d_t` direction, i.e. the ONE estimate the register entry
-- `MATH-R8-time-derivative-decay` records as missing, and what it unlocks.
-- `JointRegularity/RhsDecay.lean` is that estimate: a POINTWISE Gevrey bound on `eq:unreg-profile`
-- at `alpha = 0`. Its whole content is one algebraic fact spent twice -- subadditivity of the
-- joint weight along the shear split `(k,eta) = (l, t l) + (k-l, eta - t l)`
-- (`mixedBracket_rpow_add_le`, valid exactly because `s <= 1`) -- plus polynomial absorption
-- against a quarter of the exponent (`gevreyTailConst`). Half the exponent becomes the answer's
-- decay and half pays for the internal-mode sum, which is `ProfileDeriv.lean`'s `|l|`-weighted
-- lattice series reused unchanged. The BACKGROUND term needs no `tsum` at all: the equilibrium is
-- homogeneous, so the split at `l = k` puts its second leg on the zero mode and the equilibrium's
-- OWN analytic localization `ass:P10a-analytic` supplies the whole `eta`-decay.
-- `JointRegularity/RhsClass.lean` adds the two terms and supplies the fibre continuity, giving
-- `HasMixedGevreyDecay (unregProfileRhs ...) C' lam' s`: `d_t a0` is a member of exactly the class
-- Stage 1 runs on, so every consequence already proved for a coefficient field applies to it.
-- `JointRegularity/RhsLimit.lean` discharges every hypothesis at the landed `epsilon`-limit --
-- kernel decay from `RegClass`, the coefficient bound from the horizon-uniform `Uniform.lean`
-- pair, the equilibrium from the `EquilibriumClass` the headline already quantifies over -- so the
-- bound carries NO hypothesis beyond the setup.
-- `JointRegularity/TimeDeriv.lean` spends it: `hasFDerivAt_tsum_of_isPreconnected` on the open
-- preconnected `(0,T) x T^d` for the `k`-series and
-- `hasFDerivAt_integral_of_dominated_of_fderiv_le` for the `eta`-integral, both in the SINGLE
-- variable `(t,x,v)` -- separate differentiability in `t` and in `(x,v)` would not give joint
-- `C^1`. `HasMixedGevreyDecay.mono` first puts `a0` and `d_t a0` at one common Gevrey pair.
-- `JointRegularity/TimeContinuity.lean` closes the entry's SECOND shortfall, which has the same
-- root: the new bound makes `t |-> a0(t,k,eta)` Lipschitz with an `eta`-FREE constant (mean value
-- inequality on `(0,T)`), and Lipschitz-in-`t` uniformly in `eta` plus continuity in `eta` is the
-- joint continuity of `(t,eta) |-> a0` that `PointwiseEquation.lean` recorded as unavailable.
-- That gives continuity in `t` of the right-hand side at its two MOVING evaluation points, hence
-- continuity of the joint derivative, hence `ContDiffAt R 1` -- blueprint Checkpoint 2 in full.
import LandauDamping.Limit.EpsilonLimit.JointRegularity.RhsDecay
import LandauDamping.Limit.EpsilonLimit.JointRegularity.RhsClass
import LandauDamping.Limit.EpsilonLimit.JointRegularity.RhsLimit
import LandauDamping.Limit.EpsilonLimit.JointRegularity.TimeDeriv
import LandauDamping.Limit.EpsilonLimit.JointRegularity.TimeContinuity

-- R8 Stages 3-4 -- the physical-space density, field and equation. `PhysicalPDE/Modulation.lean`
-- names the UNNORMALIZED lattice character `e^{ik.z}` (`fourierMode` carries `(2pi)^{-d/2}` and is
-- therefore not multiplicative) and proves the modulation law: the shear translation
-- `(k,eta) |-> (k-l, eta - t.l)` of a coefficient field multiplies its double inversion by the
-- pullback character `e^{il.(z+tv)}`. Unconditional -- a `tsum` reindexing and the translation
-- invariance of Lebesgue measure.
-- `PhysicalPDE/ShearInversion.lean` is the packet's analysis: `Limit.shearDot`, the sheared
-- convolution carrying the whole nonlinearity of `eq:unreg-profile`, inverts to an honest POINTWISE
-- PRODUCT. Two interchanges, `Summable.tsum_comm'` after the lattice shear `(l,k) |-> (l,k-l)` and
-- `integral_tsum_of_summable_integral_norm` against a translation-invariant majorant.
-- `PhysicalPDE/Directional.lean` reads each directional derivative of the landed
-- `reconstructionProdFDeriv` off as the inversion of a SYMBOL-MULTIPLIED field, and identifies the
-- two symbols the equation needs: `(0, -t.e_j, e_j)` gives `Nonlinear.dtSymbol`, i.e. `dtMul`, and
-- `(0, 0, e_j)` gives `gradVCoeff` at `alpha = 0`.
-- `PhysicalPDE/Multipliers.lean` puts those two multiplicands into `HasMixedGevreyDecay` (one
-- bracket power, absorbed by halving the rate), which `RhsDecay.lean` never needed and so never did.
-- `PhysicalPDE/Density.lean` names the unnormalized physical density and field and pins the two
-- conventions as THEOREMS: `physicalField = (2pi)^{d/2} bareField`, and `bareFieldCoeff` is
-- cleanLD's `grad W * (rho - n0)` at the kernel `-W`.
-- `PhysicalPDE/Equation.lean` is the capstone: the everywhere Vlasov equation
-- `d_t F + v.grad_x F + E.grad_v F = 0` at every point of `(0,T) x T^d x R^d`, with no hypothesis
-- beyond `EpsilonLimitEquationSetup`.
-- `PhysicalPDE/Inversion.lean` closes `MATH-R8-inversion-order-bridge` (the two orders of the
-- double inversion agree) and states Fourier inversion IN THIS REPO'S velocity convention, whose
-- dilation Jacobian `(2pi)^d` cancels the synthesis normalization exactly -- the consistency check
-- of the `2pi`-free convention against its own `(2pi)^{-d}`. Stage 3's item 5,
-- `int F dv = rho`, then follows, but only under an explicit velocity-integrability hypothesis:
-- see `MATH-R8-velocity-integrability`.
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Modulation
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Inversion
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.ShearInversion
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Directional
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Multipliers
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Density
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Equation

-- R9 Stage 3 -- the a.e.-to-everywhere upgrade and the transfer of coefficient-level uniqueness to
-- the physical solution. `CauchyRepair/UniquenessPointwise.lean` retires the reason
-- `Limit.unreg_uniqueness` gave for stopping at a.e. equality ("no continuity witness for a
-- coefficient family"): R8's `EpsilonLimitSetup.continuous_limitCoeffRep_freq` IS one, so
-- `Limit.unreg_uniqueness_pointwise` states `thm:P15a-uniqueness` with the source's own pointwise
-- conclusion under fibrewise continuity. `EpsilonLimit/UniquenessTransfer.lean` composes that with
-- the fact that `classicalReconstruction` and `classicalSolution` are EXHIBITED functions of the
-- single field `limitCoeffRep t`, giving "a.e.-equal coefficients => the same classical solution
-- at every (x,v)".
-- ⚠ R9's OTHER half did NOT land and is not worked around here. The blueprint's order-0-only
-- Gronwall is refuted, not merely unfinished: at `alpha = 0` the difference field's mode sums are
-- bounded only by `xlowNorm` of the WHOLE retained difference family (`bareField_modeSums` ->
-- `bareFieldCoeff_l1_le_xlowNorm` -> `bracket_rpow_mul_norm_bareTrace_le` ->
-- `fiber_sup_le_moment_sum`, which spends `IsVelocityMomentFamily`), so the `alpha = 0`
-- differential inequality is not closed in `‖h_0‖`. See `MATH-R9-order-zero-gronwall`, and
-- `MATH-R9-reconstruction-injectivity` for the converse "same F => same coefficients".
import LandauDamping.Limit.CauchyRepair.UniquenessPointwise
import LandauDamping.Limit.EpsilonLimit.UniquenessTransfer

-- R9 follow-up -- the DIRECT route to the difference right-hand side, bypassing the moment
-- hierarchy entirely. `EpsilonLimit/UniquenessDirect.lean` bounds `Limit.unregDiffRhs` at
-- `alpha = 0` by a constant times the Gevrey sup size `N` of the difference ALONE -- LINEAR in
-- `N`, and with no `IsVelocityMomentFamily`, no `xlowNorm`, no `fiber_sup_le_moment_sum` and no
-- conjugate symmetry anywhere in its proof. The mechanism is the one the blueprint identified:
-- `Limit.bareTrace` is a POINTWISE EVALUATION at the characteristic point `(l, t*l)`, so the
-- field of the difference is controlled by the difference's own pointwise Gevrey bound, which
-- `EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon` supplies unconditionally.
-- ⚠ This still does NOT close R9's Gronwall, and the reason is now sharp rather than "the tools
-- do not apply". The output rate `rhsGevreyRate lam lam0` is STRICTLY BELOW the input rate `lam`,
-- forced by the third term `F[b'_0]*D_t(b_0-b'_0)`, where the streaming symbol -- one velocity
-- derivative -- falls on the DIFFERENCE. Absorbing one power of the bracket against `e^{-d x^s}`
-- costs `d^{-1/s}`, so an `n`-step Gronwall carries `M*(2n/lam)^{n/s}*(Ct)^n/n!` which diverges
-- for every `t > 0` once `s < 1` and converges exactly at `s = 1`. `LDParameters` forces
-- `P.s < 1`, so this is a Cauchy-Kovalevskaya threshold failure, not a missing lemma. See
-- `MATH-R9-gevrey-transport-loss`.
import LandauDamping.Limit.EpsilonLimit.UniquenessDirect

-- R9 Stage 0 -- conjugate symmetry of the epsilon-limit representative.
-- `EpsilonLimit/ConjSym.lean` transfers `a(-k,-eta) = conj (a(k,eta))` from the regularized
-- members to `Limit.EpsilonLimitSetup.limitCoeffRep`, by uniqueness of limits against
-- `regZeroMoment_tendsto_limitCoeffRep` and continuity of conjugation; outside the horizon the
-- representative is totalized by `0`, so the conclusion holds at EVERY real `t`. The hypothesis
-- is not a new licence: it is verbatim the fifth conjunct returned by
-- `Limit.exists_epsilonLimitSetup_of_classes`, itself `Limit.conjSymmetric_of_duhamel` at the
-- constructed family. This removes the blocker `MATH-R8-reconstruction-real-valued` names --
-- "no Hermitian symmetry is landed anywhere for `limitCoeffRep`" -- but does NOT close it: the
-- remaining step is that the double inversion of a Hermitian-symmetric field is real-valued.
-- ⚠ R9's Stage 1 (the Eulerian fixed-order `H^{q0}` energy) is REFUTED, and the refutation is
-- one line. Groups (i)/(ii) of `Limit.unregDiffRhs_eq_four` carry the field of the DIFFERENCE,
-- `bareFieldCoeff W ((b-b') 0) t`, which reads the difference at the single point `eta = t*k`;
-- `Limit.sobolevNormQ` is `weightedCoeffSq` at a polynomial WEIGHT over
-- `coeffMeasure = counting(k) (x) LEBESGUE(eta)`, hence an a.e.-class functional
-- (`weightedCoeffSq_congr_ae`). So no bound `||bareFieldCoeff W (h 0) t|| <= C * sobolevNormQ q0 h`
-- can hold -- a continuous bump of height 1 and width `delta` at `eta = t*l` has trace `1` and
-- Sobolev norm `O(delta^{d/2})`. A polynomial weight is eta-DECAY; the trace needs
-- eta-REGULARITY, which is `fiber_sup_le_moment_sum_on` under `d < 2q` (Sobolev embedding) and
-- spends `IsVelocityMomentFamily`. The moment hierarchy is therefore not an artefact of lemma
-- choice at this step -- it is exactly what a trace estimate out of `L^2` requires. Group (iii)
-- does behave as the blueprint predicted (`commCoeff_sobolevNormQ_le` needs no moment family and
-- outputs `<= C(t) * sobolevNormQ q0 h`) and group (iv) does vanish at `alpha = 0`, so the
-- obstruction is isolated in the two field terms. See `MATH-R9-sobolev-trace-obstruction`.
import LandauDamping.Limit.EpsilonLimit.ConjSym

-- R8 follow-up -- the inhabitation of `Limit.EpsilonLimitSetup`
-- (`MATH-R8-epsilonlimitsetup-inhabitation`). `EpsilonLimit/Instance.lean` builds the bundle from
-- the admissible classes at the CONSTRUCTED scale family, discharging six of its ten fields --
-- `hdata` among them, which at a family with a common datum is not an estimate but the identically
-- zero net -- and leaving the two analytic slots as explicitly named, pinned-solution hypotheses.
-- `EpsilonLimit/Nonvacuous.lean` settles the strict half: the bundle is inhabited, by the
-- vanishing profile at the vanishing potential, so no theorem quantified over it is vacuous. That
-- witness is degenerate by design (`Limit.scatteringData_zero`'s role, `run_acceleration.md` §7)
-- and is NOT evidence that the epsilon-limit results are unconditional.
import LandauDamping.Limit.EpsilonLimit.Instance
import LandauDamping.Limit.EpsilonLimit.Nonvacuous

-- The two SURVIVING items of `MATH-R8-epsilonlimitsetup-uniform-regclass`, paid, and they turn out
-- to be one payment. `RegClass.henerTop` sums over `multiIndexLeDeg d (⌊m⌋+1)` while P14's budget
-- sums over `⌊m⌋`; running the budget at `Limit.extraMomentParameters P` -- which moves `m` and
-- NOTHING else, so `gevreyNormB` is definitionally the same functional -- makes the two ranges
-- coincide, and a solution at the shifted parameters IS a solution at `P`
-- (`RegProfileSolution.ofExtraMoment`: the structure reads `P` only through the truncation of
-- `hvel` and `heqn`). One run therefore supplies `henerTop`, `hener` (a sub-sum) and both
-- `X`-norm bounds (weight domination at `q0+1 <= sigma+1` and `p_mid <= sigma+1`, i.e.
-- `pmidAdmissible`), at `2 K_E eps0` -- in whose arguments EPS DOES NOT OCCUR. Raising that to
-- `Limit.regUniformConst`, the max with the equilibrium's own two `X`-norms, makes `hf0bound` and
-- `hf0boundOne` free as well, so ALL SIX `M`-carrying fields of `RegClassResidual` hold at one
-- scale-free constant and `M` stops being a hypothesis. `InstanceUniform` spends that at the class
-- level: `hres` becomes `Limit.RegClassQual`, QUALITATIVE fields none of which mentions `M`
-- (three as R8 landed it; two after the deletion recorded below).
-- ⚠ THREE things still stand, and the third is newly measured: `RegClassQual` and
-- `RegEnergyInput` are hypotheses (asked at the RETURNED family, not at an arbitrary pinned
-- solution, and needing NO uniqueness theorem -- corrections (8'')/(8''') of
-- `MATH-R8-epsilonlimitsetup-uniform-regclass`, which withdrew the earlier reading recorded here);
-- the three licences of `DEC-P23-headline-licences` are unchanged; and P14's closure holds only
-- BELOW its two thresholds, so the eps-uniform class lives on a window `(0, eps_max]` whereas
-- `EpsilonLimitSetup.C` asks for it at EVERY positive scale. No `EpsilonLimitSetup` is built here
-- for that reason: padding the family above the threshold would make a bundle's datum pinning
-- false there, which is exactly `run_acceleration.md` §7's vacuity.
-- `RegLicence/QualFibre.lean` (2026-09-05, against `MATH-P15D-regclass-globaldata`) then pays
-- THREE of `RegClassQual`'s four moment-dependent fields at the constructed witness, from the
-- construction's own top-range Gevrey finiteness and NOTHING else: `hL2` and `hL2Top` because the
-- Gevrey weight dominates the bare Sobolev weight at `p_mid` fibrewise, and `hl1L2` by the same
-- domination followed by the discrete Cauchy-Schwarz of
-- `l1L2Norm_ne_top_of_weightedCoeffSq_ne_top`. THE FOURTH, `hint`, IS NOW DELETED RATHER THAN
-- PROVED (2026-09-05, same register entry): it was never an unproved estimate but a wrong BINDER,
-- quantified over all `alpha` where the construction asserts nothing, and a census found every
-- consumer in the tree spending it at `alpha = 0` -- eight sites in
-- `RegCauchy/{Lin,Rem,RemAssembly}.lean` -- where `RegClass.hint_zero_at` already derives it from
-- `hfinTop` and `hmeasfib`. So the field left `RegClass`, `RegClassResidual` and `RegClassQual`
-- together, `hint_zero_at` moved upstream to `RegLicence/Class.lean` (both of its inputs were
-- already in scope there), and the eight call sites read `C.hint_zero_at C.heps t ht`.
-- `RegClassQual` is down to `hf0` and `hf0meas`, both statements about the DATUM `S.f0 = f0`,
-- with no moment index and no time binder left.
import LandauDamping.Limit.RegLicence.Numerical
import LandauDamping.Limit.RegLicence.QualFibre
import LandauDamping.Limit.EpsilonLimit.InstanceUniform

-- R10 -- CARRIER (b) OF `MATH-R10-comparator-carrier-gap`, CLOSED. `thm:MV`'s field-damping
-- display used to hold only at the eps-REGULARIZED solution at a fixed eps, because its constants
-- were produced after eps was fixed; the register's own diagnosis was "quantifier order rather
-- than a missing convergence". These four modules supply the other order.
-- `EpsilonLimit/FieldDamping` is the passage itself: a tsum over the nonzero modes is lower
-- semicontinuous (`ENNReal.tsum_eq_iSup_sum` plus a finite-sum limit), so a bound that holds at
-- every small eps WITH ONE AND THE SAME CONSTANT holds in the limit. It is stated along an
-- arbitrary approach `eps : iota -> R` to `0` from the right, because the regularized bound is
-- only a.e. in `t` and the null set moves with the scale -- only a countable family of them
-- unions to a null set.
import LandauDamping.Limit.EpsilonLimit.FieldDamping
-- `UniformField/Family` removes the structural half of the gap: `exists_regProfileFamily_of_classes`
-- (which the epsilon-limit layer consumes) and `exists_globalData_of_classes` (which P14's
-- estimates consume) are both built from
-- `exists_regProfileSolution_globalData13_unconditional` and the first DISCARDS the seven clauses
-- the second needs, so the two objects were formally unrelated. One family now carries both, with
-- the bundle PINNED to it (`G.data13.A = (S eps).a`).
import LandauDamping.Limit.EpsilonLimit.UniformField.Family
-- `UniformField/Bound` reads the eps-free field constant of `GlobalData/PtwiseUniform` at that
-- family, in `FieldTrace.fieldCoeff` form: the specialization is the single inequality
-- `|k_j| <= |k|` (`abs_intCast_le_latticeNorm`).
import LandauDamping.Limit.EpsilonLimit.UniformField.Bound
-- `UniformField/Display` composes the two: the SAME family becomes the scale family of an
-- `EpsilonLimitEquationSetup`, and the display lands at
-- `bareFieldCoeff W (D.limitCoeffRep t)` -- the Fourier side of the very field the everywhere
-- Vlasov equation is written with. Carries a `0 < Density.eps1` non-vacuity hypothesis, which is
-- what makes the window `(0, eps1]` nonempty.
import LandauDamping.Limit.EpsilonLimit.UniformField.Display

-- R1 -- the public-to-internal parameter compiler (`DEC-MAIN-public-parameter-compiler`).
-- `Parameters/PublicBridge.lean` chooses all six implementation-only `LDParameters` quantities
-- (`s_*`, `b`, `sigma`, `lam_inf`, `a`, `delta`) plus the equilibrium bridge's two non-field
-- witnesses (`lam_eq`, `q`) as explicit functions of `cleanLD.tex` `thm:MV`'s own seven binders,
-- so `Limit.publicLDParameters` has none of them in its type. It also discharges, constructively,
-- the four standing parameter-side hypotheses of the landed public-facing consumers (`hq`, `has`,
-- `hathr`, `hbudget`) and applies the equilibrium bridge at its own witnesses. The exponent range
-- is the OPEN `s in (1/3,1)`: `s = 1` is unreachable for every `LDParameters`, not merely
-- unformalized (`MATH-R1-endpoint-s-one`). `Parameters.lean` is untouched.
import LandauDamping.Parameters.PublicBridge

-- R9 (fifth attempt) -- the velocity-moment naming identity AT THE EPSILON LIMIT, and the
-- explicit `H^k_m` uniqueness class of the main-theorem handoff's locked decision 12.
-- `HkmClass/Shift.lean` observes that the `beta`-shifted family `gamma |-> a (beta + gamma)` of a
-- velocity-moment family is again one, so `FieldTrace.fiber_sup_le_moment_sum_on` -- always read
-- at `alpha = 0` before -- applies at EVERY retained `beta` with `|beta| + q <= floor m`,
-- `d < 2q`. `HkmClass/MomentTrace.lean` turns that into the Sobolev sup trace at a retained
-- moment, its `S3` bundle built (not assumed) from `RegClass.hL2` by the one Cauchy-Schwarz order
-- `p_mid - q0 = d + 1` of `RegLicence/S3Fibre.lean`. `HkmClass/MomentRep.lean` then chooses a
-- pointwise limit `EpsilonLimitSetup.limitMomentRep beta` at every retained `beta`, with
-- convergence uniform in the velocity frequency on ALL of `R^d` (the majorant of
-- `reg_cauchy_uniform` depends on the two scales alone). `HkmClass/Fold.lean` supplies the
-- Clairaut-free replacement for `iteratedCoordDerivX_add_single`: the `iteratedCoordDerivX` fold
-- is EXECUTED from the one-step equations, so no `ContDiff R infinity` is needed -- essential,
-- since the limiting fibre is differentiable only as far as the moment budget reaches.
-- `HkmClass/Naming.lean` passes the Frechet derivative through the uniform limit and lands
-- `EpsilonLimitSetup.isVelocityMomentFamilyOn_limitMomentRep`: the identity
-- `d_eta^alpha a_0 = i^{|alpha|} a_alpha` for the EPSILON-LIMIT family, at every order `m` with
-- `m + 1 + q <= floor P.m`. That is verbatim what `MATH-R9-sobolev-trace-obstruction`'s trigger
-- asks for and the first of the four facts `MATH-R9-order-zero-gronwall` records as missing at the
-- limit. `HkmClass/Uniqueness.lean` names the class (`Limit.HkmSolution` = solution + `UnregClass`,
-- i.e. `m = floor P.m` named velocity moments and `k = p_mid = q0 + d + 1` Sobolev derivatives) and
-- states uniqueness inside it, with the two fibrewise-continuity hypotheses of
-- `unreg_uniqueness_pointwise` now DISCHARGED from the class by `contDiff_moment_fibre`.
-- ⚠ R9 does not close: the constructed epsilon-limit solution is not yet known to inhabit
-- `HkmSolution` -- the per-moment equation and the `p_mid` size data at the limit are still open
-- (`MATH-R9-limit-class-membership`).
import LandauDamping.Limit.EpsilonLimit.HkmClass.Uniqueness

-- R9 follow-up -- the two class-membership items the register prices as reachable: the
-- Gevrey-weighted moment bound at the epsilon limit, and the `L^2`/finiteness/size data that
-- follow from it. `HkmClass/MomentGevrey.lean` runs the Gevrey sup embedding of
-- `EpsilonLimit/PointwiseGevrey.lean` on the SHIFTED family of `HkmClass/Shift.lean`, so the
-- joint decay `|a_beta(t,k,eta)| <= C e^{-lam(t)<k,eta>^s}` holds at EVERY retained moment, first
-- uniformly in the scale and then -- the right-hand side not mentioning `eps` -- at the limit;
-- every retained limiting moment is thereby a member of `HasMixedGevreyDecay`.
-- `HkmClass/MomentL2.lean` spends that once and generically: from a joint Gevrey bound alone, at
-- EVERY Sobolev order `rho >= 0` simultaneously, it derives the three shapes `UnregClass.hL2`,
-- `hfin` and `hbound` ask for. That is the half of the `H^k_m` blueprint's "free corollary"
-- prediction that is CORRECT -- size data really do follow from decay by domination, one
-- Gevrey-tail constant paying for the whole polynomial weight.
-- `HkmClass/S3Limit.lean` and `HkmClass/LimitData.lean` then say precisely how far that gets:
-- the `S3` bundles follow too, but only GIVEN `ContDiff R infinity` of the limiting zeroth fibre,
-- which is regularity rather than size and which the epsilon limit does not supply, and only at
-- the BUDGETED moment order (the sup trace costs `q > d/2` moments, so the limit is controlled on
-- a shorter range than `UnregClass` pins). `LimitData.lean`'s single statement carries items
-- (i)-(iv) together with both disclosures visible in its signature.
-- ⚠ R9 still does not close, and `MATH-R9-limit-class-membership` is restated rather than closed:
-- what remains is `hareg` at the limit, the moment-range mismatch, and item (v), the per-moment
-- equation at `alpha != 0`.
import LandauDamping.Limit.EpsilonLimit.HkmClass.LimitData

-- R9 item (c) -- `eq:unreg-profile` at the epsilon limit at every TRUNCATED retained moment, the
-- register's own "still the hardest" of the three remaining obstacles. With the naming identity in
-- hand the per-moment equations are not independent data: they are the `alpha = 0` equation
-- differentiated in `eta`. `HkmClass/RhsLineDeriv.lean` does the right-hand-side half, and it
-- DISCHARGES `MATH-P10-shear-momentderiv`'s interchange license in this setting rather than
-- assuming it -- the derivative series of the shear `tsum` has the summable majorant
-- `(sum_j |E(l)_j|) * B`, because the streaming symbol the `l`-th summand carries is
-- `l`-INDEPENDENT (`dtSymbol_shift`), so the field's `l^1` mass and one sup bound on the retained
-- moments dominate everything. `HkmClass/RhsLineBound.lean` adds the crude sup bound on the
-- right-hand side that the commutation step needs (crude, not Gevrey: the Taylor step needs
-- finiteness, not decay). `HkmClass/EquationDeriv.lean` then commutes `d_t` with `d_eta` WITHOUT
-- Clairaut, without Duhamel and without any continuity-in-time input, by running
-- `hasDerivAt_of_tendstoUniformlyOn` a second time with the approximating family indexed by the
-- `eta`-difference-quotient step; the uniformity in time comes from a second-order Taylor estimate,
-- and that is the whole reason the packet costs two extra moment orders and nothing else.
-- `HkmClass/LimitEquation.lean` supplies the four `epsilon`-limit inputs and
-- `HkmClass/MomentEquation.lean` is the instantiation and the `heqn` shape check.
-- ⚠ Two restrictions travel with the result, both already recorded: the OPEN horizon interval
-- (`MATH-P15E-pointwise-equation-endpoints`) and the TRUNCATED moment range (item (b) of
-- `MATH-R9-limit-class-membership`). One thing is new and is a hypothesis, not a theorem: the
-- equilibrium's HIGHER velocity moments (`hf0bd`, `hf0line`), which `EquilibriumClass` does not
-- supply -- see `MATH-R9-equilibrium-higher-moments`.
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentEquation

-- R9 item (b), the class-order half. `HkmClass/ClassOrder.lean` MEASURES the register's own
-- instruction "re-parametrize `UnregClass`/`HkmSolution` by their own moment order instead of
-- `floor P.m`" and finds it already satisfiable without any re-parametrization: `LDParameters.m`
-- IS that order, its only side condition is `hm : d/2 < m`, and `P.s`, `P.sigma`, `lam` and
-- `q0Admissible` -- everything else the uniqueness machine reads off `P` -- do not see it. So
-- `Limit.momentOrderParameters` lowers the retained range and nothing else, and
-- `EpsilonLimitSetup.unregClass_solution_data` states `UnregClass`'s seven SOLUTION-side fields at
-- the reduced bundle, in the class's own vocabulary, from the epsilon limit, unconditionally.
-- `Limit.limitClassOrder` is the sharp order `floor P.m - floor(d/2) - 4`, read off the BINDING
-- constraint (the `S3` bundle's `n + 3 + q <= floor P.m`, not the naming identity's `n + 1 + q`),
-- and `lt_two_mul_limitClassOrder` is the parameter requirement `floor P.m >= 2*floor(d/2) + 5`
-- (`m > d + 4`) with its converse.
-- ⚠ This does NOT construct an `UnregClass`; the two obstructions it named -- the class's own
-- `hareg` and the untruncated `UnregProfileSolution` -- are items (b1) and (b2) below.
import LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOrder

-- R9 items (b1) and (b2). (b1): `Limit.UnregClass.hareg` was a SEPARATE `ContDiff R infinity`
-- field of the class, not routed through `FieldTrace.S3RegX` and so untouched by item (a)'s
-- finitization; it now reads `ContDiff R (floor P.m + 2)`, matching `S3RegX (floor P.m)`'s own
-- regularity clause exactly. The sweep is small and every step is a strict generalization: the
-- naming identity of a DIFFERENCE is now `Limit.diff_isVelocityMomentFamilyOn` on the retained
-- range (renamed from `diff_isVelocityMomentFamily`), and the four estimates that consumed it --
-- `bracket_rpow_mul_norm_bareTrace_le`, `bareFieldCoeff_l1_le_xlowNorm`,
-- `bareFieldCoeff_l2_weighted_le_xlowNorm`, `bareField_modeSums`, `sum_shear_pairing_le` -- now
-- take `IsVelocityMomentFamilyOn (multiIndexLeDeg d (floor P.m))`, which is all their trace step
-- (`FieldTrace.fiber_sup_le_moment_sum_on`) ever read.
-- (b2): `Limit/Profile/UnregOn.lean`'s `Limit.UnregProfileSolutionOn` is the horizon-indexed
-- sibling, on the model of `Limit.RegProfileSolutionOn` (`GATE P20-A` branch (A-i)) -- `hvel` and
-- `hmeas` on `Set.Icc 0 T`, `heqn` on the OPEN `Set.Ioo 0 T`, all three at `|alpha| <= floor P.m`.
-- No landed statement is edited; two restriction maps and two inhabitation results relate it to
-- the global concepts, and `unreg_diff_hasDerivAt` is refactored through
-- `unreg_diff_hasDerivAt_of_heqn` so the difference equation is not reproved.
-- `HkmClass/SolutionOnLimit.lean` then cashes both: `hareg` at the limit is finite-order and
-- unconditional (`contDiff_limitCoeffRep`), the retained moments are product-measurable, and
-- `EpsilonLimitEquationSetup.unregProfileSolutionOn_limit` INHABITS the horizon-indexed concept at
-- the epsilon limit, at the reduced bundle, with only item (b4)'s two equilibrium hypotheses.
-- ⚠ Still no `UnregClass` at the limit, and the residual is now exact: the parameter fields, the
-- equilibrium-side fields, and the fact that `UnregClass` itself asserts `hbconj`/`hareg`/`hS3`/
-- `hS3mid`/`hL2`/`hfin` at EVERY real `t` while the limit has them on `[0,T]` -- a pure re-index
-- onto an `UnregClassOn`, deliberately not done because item (b3) blocks its consumer anyway.
import LandauDamping.Limit.Profile.UnregOn
import LandauDamping.Limit.EpsilonLimit.HkmClass.SolutionOnLimit

-- R9 follow-up (b4): THE TWO EQUILIBRIUM HYPOTHESES, WIRED FROM R3's SCHWARTZ BRIDGE (blueprint
-- `_formalization/r9_equilibrium_moments_wire.blueprint.md`; register entry
-- `MATH-R9-equilibrium-higher-moments`). `hf0bd` (a sup bound on the equilibrium's velocity
-- moments up to the retained order) and `hf0line` (the one-step naming identity in line form) are
-- NOT supplied by `Limit.EquilibriumClass`, which controls `f^0hat` and its first derivative only.
-- They ARE supplied by locked semantic decision 10, which commits `f^0` to being Schwartz-class
-- precisely because the equilibrium is assumed regular at every moment order.
-- `EquilibriumBridge/SchwartzHigherMoments.lean` proves both at
-- `Limit.analyticMomentFamilyOfSchwartz`: `hf0line` is the chain rule through the re-norming plus
-- `FieldTrace.iteratedCoordDerivX_add_single` and holds at ANY smooth profile; `hf0bd` is free
-- because `Limit.iteratedCoordDerivE_fourier` exhibits EVERY velocity moment of a Schwartz
-- equilibrium as (a unit constant times) the value of a Schwartz function, so
-- `SchwartzMap.norm_le_seminorm` bounds it and the finite retained range is summed.
-- `HkmClass/MomentEquationSchwartz.lean` then restates item (c)'s equation and (b1)/(b2)'s
-- `UnregProfileSolutionOn` inhabitation with the two hypotheses replaced by the single equality
-- `D.f0 = analyticMomentFamilyOfSchwartz f^0` -- which `Limit.exists_publicVlasovSolution`
-- (`Book/PublicAssembly/Existence.lean`) already proves internally at the setup it builds.
-- ⚠ The general statements in `HkmClass/MomentEquation.lean` still carry `hf0bd`/`hf0line`: an
-- ARBITRARY `EquilibriumClass` equilibrium still does not control its higher moments. What is
-- closed is that the equilibrium the public assembly produces does.
import LandauDamping.Limit.EquilibriumBridge.SchwartzHigherMoments
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentEquationSchwartz

-- R9 build-pause implementation: direct envelopes avoid the second membership trace;
-- retained-moment continuity includes both endpoints, and the scalar energy engine needs
-- derivatives only in the open horizon. Lean validation is pending; R9 is not closed.
import LandauDamping.Limit.EpsilonLimit.HkmClass.DirectEnvelope
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentTimeContinuity
import LandauDamping.Limit.CauchyRepair.EnergyHorizon
import LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOn
import LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOnData
import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonRhs
import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonLicense
import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonEnergy
import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonFlat
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentCompletion
import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonPairing
import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonPairingTransfer
import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonContinuity
import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonUniqueness
import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonAssembly
import LandauDamping.Limit.EpsilonLimit.HkmClass.LimitMembership

-- Phase 4 Stage 8 -- the public surface. `Book/MainResults` is an alias layer over the 25
-- audited headline results, each carrying its conditionality in its own docstring, and it
-- declares no new mathematics. It is imported here (unlike `Meta/AxiomsAudit`, which is a
-- standalone target because `#print axioms` would put an info message in every build) so
-- that renaming any headline breaks the aggregate build rather than only the audit.
import LandauDamping.Book.MainResults

-- R10 -- the public assembly of `cleanLD.tex`'s `thm:MV`, and the independent Mathlib-only
-- comparator. `Book/PublicAssembly` conjoins the three clauses that hold at ONE solution
-- (existence, the initial trace, uniqueness-as-an-implication); `Book/PublicAssembly/Clauses`
-- carries the field and scattering displays at their own carriers, deliberately not conjoined --
-- read that module's clause table before quoting either. `Book/Independent/*` restates `thm:MV`
-- from `Mathlib` alone (no `LandauDamping.*` import may be added to those two files), and
-- `Book/IndependentComparator` is the only module importing both vocabularies: it proves the
-- Fourier-convention audit, including the `2π` between Mathlib's own transform frequency and this
-- project's velocity frequency.
import LandauDamping.Book.PublicAssembly
-- `Book/PublicAssembly/FieldDamping` is R10 Stage 1c: existence, the initial trace and the
-- Landau-damping display of ONE `F`, at `thm:MV`'s own binders. It is the public reading of the
-- carrier-(b) closure above, and it is deliberately a sibling of `thm_MV_public` rather than a
-- replacement: it carries four further licences (`InitialClass`, the all-order equilibrium fibre
-- measurability, the two scale-dependent licences of `DEC-P23-headline-licences`, and the
-- `eq:P13-eps0` non-vacuity), and `thm:MV`'s scattering clause is still carrier (c).
import LandauDamping.Book.PublicAssembly.FieldDamping
import LandauDamping.Book.IndependentComparator

-- R10 follow-up -- THE SCATTERING CARRIER, HALF-CLOSED (blueprint
-- `_formalization/r10_scattering_carrier.blueprint.md`; register entries
-- `MATH-R6-scatteringdata-unconstructed`, `MATH-R10-comparator-carrier-gap`). Two things landed
-- and one did not, and the third is the point of the entry below.
-- (1) `Limit.ScatteringData.hvelAll` is TRUNCATED: it used to demand the velocity-moment naming
-- identity at EVERY pair `alpha, beta`, and a whole-tree census found exactly two consumers, both
-- inside `|alpha| + |beta| <= floor P.m` (`Limit.trace_shift_le` at `alpha = e_j` under its own
-- `hqm`, and the `alpha = 0` re-export). Nothing in `Limit/WeightedScattering/` reads the field at
-- all. A strict generalization of a landed structure: every consumer is unaffected and
-- `scatteringData_zero` still inhabits it. The old form was UNSATISFIABLE at the `epsilon` limit
-- at any budget -- the limiting fibre's `eta`-derivatives ARE the limiting moments and the
-- retained range is finite by design -- so it was a false blocker on the bundle's inhabitation.
-- (2) `HkmClass/NamingShift.lean` supplies the truncated two-index identity AT the limit, which is
-- verbatim what `MATH-R6-scatteringdata-unconstructed`'s "what would close this" asks for. It is
-- `Naming.lean`'s zeroth-index identity re-derived at a shifted base index through
-- `Limit.iteratedCoordDerivX_of_step` applied to `gamma |-> a_(alpha+gamma)`; it canNOT go through
-- `isVelocityMomentFamilyOn_shift`, whose `hareg` is `ContDiff R infinity`.
-- (3) ⚠ A `Limit.ScatteringData` is STILL not constructible at the limit, and `hvelAll` was one of
-- seven independent blockers rather than the blocker. The remaining six are itemized in
-- `MATH-R6-scatteringdata-unconstructed`; the decisive ones are `duhamelIncrement` (flag F5, which
-- the SOURCE states it does not prove), `hcurrent` (`MATH-P10-shear-momentderiv`), `hdtTrace` (no
-- `HasDerivAt` of the density trace in time exists anywhere in this tree), and the fact that the
-- bundle's `f` is a family on all of `[0, infinity)` while the `epsilon` limit is horizon-by-
-- horizon with no cross-horizon pointwise representative
-- (`MATH-P15E-global-pointwise-representative`). Carrier (c) of
-- `MATH-R10-comparator-carrier-gap` therefore does NOT close here.
import LandauDamping.Limit.EpsilonLimit.HkmClass.NamingShift

-- R9 item (b3): `_formalization/r9_pairlevel_licenses.blueprint.md`. Stage 0's two verification
-- checks, then the `ShearSummable` half of `MATH-P15a-uniqueness-assembly`'s residual (a).
-- (0) `HkmClass/GevreyDomination.lean` answers both Stage-0 checks CONSTRUCTIVELY.
-- Check 1: the `epsilon`-limit Gevrey pair is uniform on the horizon at EVERY retained moment --
-- `gevreyMomentSupConst_le_zero` (amplitude read at `t = 0`, by `Csup_mono_mu` and the antitonicity
-- of `lam`) and `hasMixedGevreyDecay_limitMomentRep_horizon` (rate read at `t = T`). Nothing grows
-- with `t`. Check 2: residual (b)'s `q0 > d` threshold is an ARTEFACT OF THE POLYNOMIAL MAJORANT
-- and disappears under a Gevrey weight -- `integrable_gevreyMajorant_coeffMeasure` integrates
-- `<k,eta>^rho e^{-lam <k,eta>^s}` against `count (x) volume` at EVERY `rho >= 0` with no relation
-- between `rho` and `d`, where `integrable_mixedBracket_rpow_neg_coeffMeasure` is false at
-- `q0 <= d`. Both checks PASS.
-- (1) `HkmClass/MomentSupFinite.lean` is the keystone and it is a pure budget calculation.
-- `MomentTrace.lean`'s sup trace at a shifted base index asks for `ContDiff R infinity`, which NO
-- member of `Limit.UnregClass` satisfies (`hareg` is `ContDiff R (floor P.m + 2)` since
-- `MATH-R9-limit-class-membership` item (b1)). The finite-order twins
-- `coordDerivX_moment_of_le` / `iteratedCoordDerivX_moment_of_le` /
-- `isVelocityMomentFamilyOn_shift_of_le` / `s3RegX_moment_of_le` /
-- `sobolevWeight_mul_norm_moment_le_xlowNorm_of_le` cost `|beta| + q + 2 <= N`, which at
-- `N = Q + 2` is exactly the trace budget `|beta| + q <= Q` already carried. So the finitization
-- is free: `S3RegX`'s own Clairaut `+2` is the same `+2` the shift chain needs.
-- (2) `CauchyRepair/ShearLicense.lean` supplies the first NON-DEGENERATE producers of
-- `Limit.ShearSummable` in the tree (the two landed ones are the zero field and the finite-mode-
-- support regularized field, `MATH-P18-shearsummable-reg`). `shearSummable_of_shift_bound` is the
-- criterion; the streaming symbol is `l`-independent after the shift
-- (`Nonlinear.dtSymbol_shift`), so a uniform sup bound on the moments plus the field's `l^1`
-- lattice mass is all it takes. `shearSummable_gradVCoeff_of_zeroMode` needs even less -- the
-- equilibrium is homogeneous, so that lattice sum has ONE term.
-- (3) `HkmClass/PairLicense.lean` cashes it. `UnregClass.norm_moment_le` /
-- `UnregClass.envBound_moment` are the `(k, eta)`-UNIFORM POINTWISE envelope of every retained
-- moment, from class data alone -- which `MATH-P15a-uniqueness-assembly` residual (b)'s narrowing
-- says an `X_low` class cannot give. It can, because the class carries the naming equations and
-- the `S3` bundle alongside the integrated control, and because P19 already paid the "one extra
-- order" that residual (a)'s note (ii) prescribes (`p_mid = q0 + d + 1`, i.e. `d + 1` orders above
-- `q0`, and `d + 1` is exactly the Cauchy-Schwarz order the embedding spends).
-- `unregDiffLicense_of_class` then DERIVES all ten `ShearSummable` fields of
-- `Limit.UnregDiffLicense` from the two class memberships, with `Limit.CancelLicense` as the only
-- remaining hypothesis. Two of `CancelLicense`'s nine slots are derived too
-- (`cancelLicense_h1_of_class`, `cancelLicense_h2_of_class`).
-- ⚠ TWO disclosed costs. (i) The trace costs `q > d/2` velocity moments, so the envelope exists
-- only on `|alpha| + q <= floor P.m` and the licences are produced at the REDUCED bundle
-- `Limit.momentOrderParameters P n hn` (`UnregProfileSolution.reindex`; `P` is a phantom parameter
-- of that structure). `hkm_profileReconstruction_eq` reads the conclusion at `alpha = 0`, so this
-- costs nothing physically. (ii) Residual (b) does NOT follow: the energy majorant needs
-- `2q0 + d` orders of two-sided pointwise decay and this envelope supplies `2q0`. R9 does not
-- close here; see `MATH-P15a-uniqueness-assembly`.
import LandauDamping.Limit.EpsilonLimit.HkmClass.GevreyDomination
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentSupFinite
import LandauDamping.Limit.CauchyRepair.ShearLicense
import LandauDamping.Limit.EpsilonLimit.HkmClass.PairLicense

-- R9, the SYMMETRIC correction: `_formalization/r9_unregclass_symmetric_s3.blueprint.md`. The
-- prior attempt closed the `ShearSummable` half of `MATH-P15a-uniqueness-assembly` residual (a) and
-- then tried to reach the rest through the `epsilon` limit's Gevrey data, which cannot work: in
-- `hkm_uniqueness_pointwise` only ONE of the two compared solutions is the limit. Everything below
-- is therefore stated about ANY member of `Limit.UnregClass`, symmetrically, at finite order, with
-- no Gevrey and no regularization anywhere in the derivation.
-- (1) `HkmClass/ClassSymmetricS3.lean` removes the class's own asymmetry. `hL2`/`hfin` are stated
-- at EVERY retained moment but `hS3`/`hS3mid` only at the zeroth, and the smoothness half is
-- DERIVABLE: `UnregClass.s3RegX_moment` gives the `S3` bundle at every retained moment from
-- `hareg` + `hvel` + `hL2` alone, and `UnregClass.hS3_derived` shows the class's own `hS3` field is
-- redundant. `hS3mid` is NOT (it would need the `L^2` datum at `pmidOf (pmidOf q0 d) d`), and that
-- is recorded rather than hidden.
-- (2) `Limit/BareCancel/` derives ALL NINE slots of `Limit.CancelLicense` at the UNREGULARIZED
-- field, which `Limit.cancelLicense_reg` could only do at `eps > 0` using `Pi_eps`'s finite mode
-- support and the Gaussian gain. `Majorant.lean` shows both integrands of `eq:P15a-exact-cancel`
-- obey the SAME pointwise majorant `Lambda(l) * C(t,S) * <k,eta>^{-2 rho}` given a decaying
-- envelope `<k,eta>^{2q + 1 + 2 rho} ||g|| <= S`; `Dominated.lean` integrates and sums it (Mathlib
-- has no `integrable_tsum` here, so the `tsum`'s measurability is built from partial sums);
-- `Measurability.lean` does `hmeas`/`hcommmeas`; `License.lean` is
-- `Limit.cancelLicense_of_envBound`.
-- (3) `HkmClass/PairCancel.lean` cashes it at the pair and MEASURES the price.
-- `Limit.UnregClassAtOrder` is the class's three order-dependent fields (`hL2`, `hfin`, `hbound`)
-- read at an arbitrary order `sigma`; `UnregClass.atOrder_q0` is what the class supplies and
-- `UnregClassAtOrder.envBound_moment` converts it into the pointwise envelope at that same order.
-- `unregDiffLicense_of_class_atOrder` then constructs `Limit.UnregDiffLicense` with NO remaining
-- hypothesis.
-- ⚠ The disclosed price, computed rather than guessed: the licence needs the envelope at
-- `sigma = 2q0 + 1 + 2 rho` with `rho > d`, hence the class's `hL2` at `pmidOf sigma d`, i.e. at
-- `2q0 + 3d + 4` in place of `p_mid = q0 + d + 1`. That is a class-parameter enlargement with no
-- new estimate; it is carried as the explicit `UnregClassAtOrder` hypothesis rather than performed
-- as an edit to the landed structure. It is satisfiable at the `epsilon` limit at EVERY order for
-- free (`HkmClass/MomentL2.lean`); at the stationary zero-mode witness the three fields are
-- HYPOTHESES on an arbitrary datum (`unregClass_of_zeroMode` takes `hbL2`/`hbfin`/`hbbound` as
-- inputs), so raising `sigma` changes only what that datum must satisfy.
-- ⚠ R9 still does NOT close: residual (b) (the `henergy` majorant) and residual (c) (the
-- stationarity of the non-vacuity witness) are untouched. See `MATH-P15a-uniqueness-assembly`.
import LandauDamping.Limit.EpsilonLimit.HkmClass.ClassSymmetricS3
import LandauDamping.Limit.BareCancel.Majorant
import LandauDamping.Limit.BareCancel.Dominated
import LandauDamping.Limit.BareCancel.Measurability
import LandauDamping.Limit.BareCancel.License
import LandauDamping.Limit.EpsilonLimit.HkmClass.PairCancel

-- R10 `hdtTrace`/`hcurrent`: `_formalization/r10_dttrace_hcurrent.blueprint.md`. The continuity
-- equation for the density trace, DERIVED rather than carried.
-- (1) `HkmClass/ContinuityEquation.lean` proves `unregProfileRhs_zero_onLine`: the `alpha = 0`
-- right-hand side of `eq:unreg-profile` vanishes IDENTICALLY on the trace line `eta = t*k`, for
-- every kernel, time and coefficient family, assuming only that the equilibrium is spatially
-- homogeneous. Both summands carry the streaming symbol `i(eta - t*k)_j` at the OUTER frequency
-- (`shearDot_gradVCoeff_of_homogeneous` for the background one after the homogeneous collapse,
-- `Nonlinear.dtSymbol_shift` for the quadratic one), and that symbol is `0` on the line. This is
-- the coefficient form of `int grad_v . (E f) dv = 0` -- the same mechanism `MeanZero.lean` runs
-- at the single total-mass mode `(0,0)`, here at EVERY mode on its own trace line.
-- (2) The chain rule then gives `d/ds [a_0(s,k,s*k)]` with NO joint-regularity theorem: the
-- trace-line bound `norm(R_0(r,k,eta)) <= C norm(eta - r*k)` (`norm_unregProfileRhs_le_of_sup` at
-- `beta = 0`) makes the mean-value gap `O(|s-t|^2)`, hence invisible to the derivative, and the
-- remaining term is the naming identity `coordDerivX_limitMomentRep`.
-- (3) ⚠ CORRECTION to the `HkmClass/NamingShift.lean` block above, which says "`hdtTrace` (no
-- `HasDerivAt` of the density trace in time exists anywhere in this tree)" and attributes
-- `hcurrent` to `MATH-P10-shear-momentderiv`. Both are now false:
-- `EpsilonLimitEquationSetup.hasDerivAt_bareTrace_limitMomentRep` is that `HasDerivAt`, and no
-- term-by-term differentiation licence and no velocity integral is used anywhere.
-- (4) ⚠ The DERIVED sign is `+i sum_j k_j a_{e_j}`, i.e. the NEGATION of
-- `ScatteringData.hcurrent`'s `-i`. This is a convention clash internal to the repository, not an
-- analytic gap: the naming convention is `d_eta^beta a_alpha = i^{|beta|} a_{alpha+beta}` while
-- `bareTrace`'s line `eta = +t*k` and `shearDot`'s shift `eta - t*l` force `e^{-i<eta,v>}`, under
-- which `a_alpha` is `(-1)^{|alpha|}` times the coefficient of `v^alpha f`. A family satisfying
-- both `hvelAll` and `hcurrent` AND the profile equation must have a time-constant density trace
-- (witness at `W = 0`). So `ScatteringData` is NOT instantiable at any equation-solving family as
-- spelled, and that -- not a missing estimate -- is what blocks
-- `MATH-R6-scatteringdata-unconstructed`. Nothing was edited; see
-- `MATH-R10-continuity-sign-convention`.
import LandauDamping.Limit.EpsilonLimit.HkmClass.ContinuityEquation

-- R10 follow-up -- THE DUHAMEL INCREMENT, RE-CONTRACTED (blueprint
-- `_formalization/r10_duhamel_increment_recontract.blueprint.md`; register entry
-- `MATH-P15-duhamel-F5`, trigger (b)). Flag F5 does NOT close, but its statement and its residual
-- both change.
-- (1) `Limit.ScatteringData.duhamelIncrement` is RE-CONTRACTED: its right-hand side used to be
-- `int norm(F[f](tau))_{W^{1,inf}}`, a physical-space SUP norm paired against the coefficient-space
-- `ell^2_k L^2_eta` norm on the left, which is a Plancherel statement on this carrier and not the
-- elementary Hoelder bound the source writes. It is now `int Theta_g(tau)`, at the mode-sum
-- envelope `Limit.streamFieldEnvelope` -- exactly the right-hand side the two landed pointwise
-- field bounds already produce (`field_le_streamNorm` at `g = 0`,
-- `field_le_streamNorm_decay` at `0 <= g <= lamInf`), so the new form is pointwise DOMINATED by
-- the old one. Both consumers keep their conclusions verbatim, at the same constant:
-- `Limit.scatIncrement_le` and `Limit.scatIncrement_le_decay`, each through the new
-- `Limit.envelope_L1_tail_le`. The blueprint's census said there was ONE consumer; there are two,
-- and the second is why the field carries the decay rate `g` -- without it the whole R6
-- stretched-exponential chain (`MATH-R6-unweighted-decay`) would have been weakened.
-- (2) `Limit/IncrementFTC.lean` supplies the calculus half: fibrewise FTC plus Minkowski's
-- integral inequality over the time parameter, on `X_scat`. ⚠ CORRECTION to the R10 re-pricing,
-- which recorded that Minkowski (its item R4) is "absent in both repositories" and belongs in
-- `AnalysisBase`: it is already landed there for arbitrary sigma-finite/s-finite measures,
-- `FunctionSpaces.eLpNorm_integral_le_lintegral_eLpNorm_general`, and is already used in this
-- repository by `Limit/RegularizerError/HeatDiff.lean`.
-- (3) ⚠ The field is STILL a hypothesis. `xscatNorm_sub_le_envelope_of_hasDerivAt` reduces it to
-- four inputs, of which three are unlanded: fibrewise interval integrability of
-- `unregProfileRhs` in time (ZERO hits in the tree at `eps = 0`), joint measurability of the
-- derivative on `CoeffIndex d d x R` (the Tonelli input), and a fibre-`L^2` bound of the
-- right-hand side by the envelope (`norm_unregProfileRhs_le_of_sup` has the right constant but is
-- pointwise and grows in `norm(eta - tau k)`; `norm_unregProfileRhs_limit_le` is `L^2`-summable
-- but at a tau-UNIFORM constant, which cannot produce a decaying integrand). The fourth, the
-- pointwise `HasDerivAt`, IS landed but only on the open `Ioo 0 T` of one horizon and under the
-- budget `N_scat + 1 + q <= floor m` with `d < 2q`, which is strictly more than
-- `ScatteringData.hNscat` gives. None of the three is a Plancherel bridge, a Hoelder inequality at
-- the cylinder, or a Gevrey membership at `alpha != 0`: those were residuals of the SUP-NORM
-- statement and the re-contraction removed them.
import LandauDamping.Limit.IncrementFTC
-- R10 signed-current conversion and common-family overlap seam.
import LandauDamping.Limit.ScatteringCurrent
import LandauDamping.Limit.EpsilonLimit.GlobalMoments
import LandauDamping.Limit.DensityThreshold
-- R10 global/public assembly (blueprint `r10_global_public_remaining.blueprint.md`, items 1-11
-- and 15). `ZeroPad`/`LocalScaleSetup`/`LocalScaleInstance` correct the compactness interface so
-- the analytic licences are demanded only on the punctured scale window `(0, epsMax]` the
-- construction actually produces them on, padding the unused slots with the vanishing profile.
-- `GlobalAssembly`/`GlobalInstance` build ONE coefficient carrier out of integer horizons sharing
-- a single regularized scale family, which makes cross-horizon agreement of the limiting
-- representatives a theorem rather than the assumption `GlobalEpsilonLimitSetup.compatible`.
-- `GlobalSolution`/`GlobalMomentData`/`GlobalContinuity` carry the fixed-horizon reconstruction,
-- retained moment identities and continuity equation to that carrier, and
-- `Book/PublicAssembly/Global.lean` is the public existence/trace/PDE theorem at one solution on
-- `[0, infinity)`.
import LandauDamping.Limit.EpsilonLimit.ZeroPad
import LandauDamping.Limit.EpsilonLimit.LocalScaleSetup
import LandauDamping.Limit.EpsilonLimit.LocalScaleInstance
import LandauDamping.Limit.EpsilonLimit.GlobalAssembly
import LandauDamping.Limit.EpsilonLimit.GlobalInstance
import LandauDamping.Limit.EpsilonLimit.GlobalSolution
import LandauDamping.Limit.EpsilonLimit.GlobalMomentData
import LandauDamping.Limit.EpsilonLimit.GlobalContinuity

-- R11 Part B, items B1-B5. `ScatteringData.hstream` and `hstreamMeas` at the global coefficient
-- carrier -- the single binding obstruction `MATH-R10-global-scatteringdata` names. The route is
-- NOT a pointwise Gevrey bound at the limit (at radius exactly `lam(t)` the weight cancels the
-- decay and leaves a non-summable polynomial) but `FieldTrace.tsum_fiber_sup_le`, which bounds
-- the weighted fibre SUPREMUM in `l^2_k` from the velocity-moment `L^2` energy at the same
-- weight order. The energy is `RegClass.hener`, already `eps`-uniform inside
-- `EpsilonLimitSetup`; the two qualitative inputs come from the window Gevrey envelope at a
-- radius strictly above `lam(0)`, through R11 Part A's abstraction.
import LandauDamping.Limit.EpsilonLimit.GlobalStream

-- R11 Part B. The `L^2` half of the same bundle. Its whole content is one bridge: the POINTWISE
-- limit `limitMomentRep` and the carrier point `limitMomentReal` are two selections from the
-- same `L^2` class, and `limitMomentRep_ae_eq_limitMoment` identifies them almost everywhere on
-- the retained range -- which is what lets the pointwise family (the one every trace statement
-- is about) inherit every already-landed `L^2` bound.
import LandauDamping.Limit.EpsilonLimit.GlobalEnergyLimit
import LandauDamping.Book.PublicAssembly.Global
-- R10 repair: the retained-increment subtree, which supplies `ScatteringData.duhamelIncrement`'s
-- shape at the epsilon limit. It was written under an explicit prior deferral of build-checking
-- and had drifted out of sync with renamed API (a missing `Existence.Duhamel` import, two missing
-- `open scoped` lines, a file-level layering inversion, and a dozen stale lemma names); none of
-- the repairs changed a statement's mathematical content. See
-- `HYG-R10-retainedincrement-does-not-build`.
import LandauDamping.Limit.RetainedIncrement.FieldLimit
-- R10 item 12: the retained Duhamel increment transported to the global coefficient carrier.
import LandauDamping.Limit.EpsilonLimit.GlobalIncrement

-- R11 Part B, the density half of `eq:P15-limit-bounds` at the global carrier. `RegTraceLimit`
-- removes the mismatch that blocked it: every `eps`-uniform density bound this repository proves
-- is about the REGULARIZED trace `rho_eps = J_eps a_eps`, while the landed Fatou passage
-- `EpsilonLimitSetup.limit_Rho_eps_le` consumes the BARE one. The two sequences have the same
-- limit, because `latticeBracket_rpow_mul_norm_Jeps_sub_self_le` bounds the regularizer-minus-
-- identity error mode-wise by two fibre sums that `RegClass.hbound`/`hboundMid` cap by the class
-- constant at EVERY scale -- so the estimate `Jeps_fixedProfile_tendsto` already reads at a fixed
-- profile survives the diagonal. `GlobalDensityTail` is then `rhoTail` and `rhoBound`: monotone
-- convergence over the exhausting horizons, plus the observation that `streamDensityNorm` sums
-- over the FULL lattice, so the total-mass mode has to vanish -- which is `thm:MV`'s own
-- mean-zero hypothesis (`MATH-MAIN-mean-zero`) and is carried as an explicit hypothesis.
import LandauDamping.Limit.EpsilonLimit.RegTraceLimit
import LandauDamping.Limit.EpsilonLimit.GlobalDensityTail

-- R11 Part C. `GlobalFieldDamping` lifts `thm:MV`'s field display from one horizon to the whole
-- of `(0, infinity)`: a countable union of null sets is null, and the carrier restricts to each
-- horizon. `Book/PublicAssembly/GlobalUniqueness` does the same for the uniqueness clause, where
-- the transport is one rewrite (`globalMomentRep_eq_horizon`). Both take the scale family as an
-- argument rather than choosing it, which is what puts all four clauses on ONE solution
-- (`MATH-R10-comparator-carrier-gap`).
import LandauDamping.Limit.EpsilonLimit.GlobalFieldDamping
import LandauDamping.Book.PublicAssembly.GlobalUniqueness

-- R11 Part B, items B10-B14: `Limit.ScatteringData` at the global coefficient carrier, which is
-- what `MATH-R6-scatteringdata-unconstructed` and `MATH-R10-global-scatteringdata` ask for. The
-- carrier is `GlobalEquationFamily.scatCoeff`, a HYBRID: the eps limit offers two selections from
-- one `L^2` class and neither alone inhabits the bundle. The POINTWISE limit is what every
-- pointwise field (`hstream`, `hdtTrace`, `hvelAll`, `hreg`, `hpolysumm`) is about -- an a.e.
-- statement about a trace at one point of the kinetic line is worthless -- but it is only known
-- to be a limit on `|alpha| + q <= floor m`, the Sobolev sup-trace budget. The `L^2`-selected
-- moment is controlled at EVERY retained index, which is the range `enerFun` sums over and which
-- no structure parameter can truncate. `scatCoeff` is the pointwise one where it exists and the
-- `L^2` one above, and the two agree a.e. on the overlap.
import LandauDamping.Limit.EpsilonLimit.GlobalScatCoeff
import LandauDamping.Limit.EpsilonLimit.GlobalScatEnergy
import LandauDamping.Limit.EpsilonLimit.GlobalScatReg
import LandauDamping.Limit.EpsilonLimit.GlobalScatData
import LandauDamping.Limit.EpsilonLimit.GlobalScatBundle

-- R11 Part C, the deliverable: ONE theorem, at `exists_publicGlobalVlasovSolution`'s binder list
-- unchanged and under its ONE antecedent, conjoining all four clauses of `thm:MV` about one and
-- the same coefficient carrier. What made it one theorem is structural, not analytic: every
-- constructor now has a family-taking core, so the four clauses are supplied with the SAME scale
-- family -- `MATH-R10-comparator-carrier-gap`. The antecedent list did not grow but SHRANK: the
-- energy input and the interval-integrability licence turned out to be theorems of the returned
-- family's own Gevrey window, which is now exported.
import LandauDamping.Book.PublicAssembly.GlobalFourClause

-- R10 item 20, the coefficient-side half of physical uniqueness.
-- `HkmClass/ClassOnEnvelope.lean` reads the three landed pointwise-envelope facts of
-- `Limit.UnregClass` at the horizon-indexed `Limit.UnregClassOn` instead; nothing is re-proved,
-- every hypothesis slot of the Sobolev sup trace is a horizon field read at `t ∈ Icc 0 T`.
-- `Book/PublicAssembly/UniquenessOn.lean` is the same-data uniqueness bridge against a
-- horizon-indexed competitor. It is THREE statements, not one, and the reason is a budget that
-- is provably false at the reduced bundle: the two pointwise envelopes each cost `n + q ≤ ⌊P.m⌋`
-- velocity moments, and `⌊(momentOrderParameters P n hn).m⌋ = n`, so at the reduced bundle that
-- budget reads `q ≤ 0` against `d < 2q`. The core therefore takes both envelopes as hypotheses,
-- and the two wrappers are the two ways a caller meets them -- from a class at the full bundle
-- `P`, or at an intermediate bundle `momentOrderParameters P Q hQ` with `n + q ≤ Q`, which is the
-- only shape a PHYSICAL competitor can produce (its retained moment range is a function of `d`
-- alone, while `⌊P.m⌋` is a free parameter of the public theorem).
import LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOnEnvelope
import LandauDamping.Book.PublicAssembly.UniquenessOn

-- R10 item 19, the physical side: the class `cleanLD.tex`'s uniqueness clause is posed in, the
-- analysis map back from a function to its mixed coefficient field, and the two inversions.
-- `Physical/MomentSobolev.lean` is the class `H^k_ell(T^d x R^d)` itself (GATE U3-a/U4-a);
-- `Physical/EquilibriumClass.lean` closes it under sums and shows a Schwartz velocity profile
-- lies in every `H^K_L`, which is what lets the public hypothesis be written on `f(t)` -- the
-- source's spelling -- rather than on the perturbation `f(t) - f^0`.
-- `Physical/TorusDescent.lean` supplies the missing topology: `boxToTorus` is an open quotient
-- map, so a `2pi`-periodic function on the cover descends to a CONTINUOUS function on
-- `UnitAddTorus` and Mathlib's pointwise Fourier series applies to it.
-- `Physical/VelocityInversion.lean` adds the second order of the velocity inversion
-- (`S(A g) = g`), which the landed `PhysicalPDE/Inversion.lean` did not have.
-- `Physical/Analysis.lean` fixes `Limit.boxCoeff` and `Limit.physCoeff`. Its normalization is
-- DERIVED, not chosen: `hasSum_boxCoeff_fourierMode` closes with nothing left over exactly
-- because `boxCoeff` carries `(2pi)^{d/2}·(2pi)^{-d}`, and `boxCoeff_eq_mFourierCoeff` is
-- GATE U5-a's compatibility statement, which narrows `DEC-2`.
-- `Physical/Inversion.lean` is the pair `S(A u) = u` and `A(S b) = b`, which CLOSES
-- `MATH-R9-reconstruction-injectivity`.
-- `Physical/MomentIntegrability.lean`, `Physical/VelocityIntegral.lean`,
-- `Physical/Multiplier.lean`, `Physical/CoeffMultiplier.lean` and `Physical/Field.lean` are the
-- estimate layer: the single Cauchy-Schwarz every later item spends, the characteristic-line
-- identity, the two Fourier-multiplier identities, and GATE U2-a's physical torus convolution.
import LandauDamping.Physical.MomentSobolev
import LandauDamping.Physical.EquilibriumClass
import LandauDamping.Physical.TorusDescent
import LandauDamping.Physical.VelocityInversion
import LandauDamping.Physical.Analysis
import LandauDamping.Physical.Inversion
import LandauDamping.Physical.MomentIntegrability
import LandauDamping.Physical.VelocityIntegral
import LandauDamping.Physical.Multiplier
import LandauDamping.Physical.CoeffMultiplier
import LandauDamping.Physical.Field
-- `Physical/Shear.lean` is the free-transport shear's action on the class, and
-- `Physical/Competitor.lean`
-- is `cleanLD.tex:85-103`'s classical solution plus `thm:MV`'s uniqueness class, as ONE hypothesis
-- bundle and the only place the public clause's binders are named. Its fields carry zero
-- coefficient-space vocabulary: `W` and `gradW` appear only as indices of the structure.
import LandauDamping.Physical.Shear
import LandauDamping.Physical.CoeffRegularity
import LandauDamping.Physical.Competitor
-- `Physical/Profile.lean` is Layer D's opening move: the profile change of variables kills
-- `∂_t + v·∇_x` exactly, so a competitor's Vlasov equation becomes a pure time-ODE for
-- `g'(t,z,v) = F(t, z + t·v, v) − f⁰(v)` whose right-hand side is the field times `∂_v F`.
import LandauDamping.Physical.Profile
-- `Physical/Envelope.lean` is Layer C's engine: the weighted pointwise bound
-- `<k,eta>^{2N}·|physCoeff u k eta| <= C·(L^1 norms of pure one-directional derivatives
-- of order 2N)`.
-- Only one-directional derivatives appear, which is what makes it affordable: the `L^2`/Plancherel
-- route would need a mixed Plancherel bridge this repository does not have AND a strictly worse
-- order floor. Every size field of `Limit.UnregClassOn` is a Cauchy-Schwarz consequence of it.
import LandauDamping.Physical.Envelope
-- `Physical/EquilibriumDilation.lean` is the velocity-convention bridge at the equilibrium:
-- `Limit.velocityDilate` is the Schwartz dilation `(2pi)^d f(2pi .)` whose MATHLIB transform is
-- this repository's own `Limit.velocityAnalysis`, so `velocitySynthesis (Fourier (velocityDilate
-- f0)) = f0` on the nose and the equilibrium reconstruction is the LITERAL `f0`, not the dilated
-- proxy `(2pi)^{-d} f0(./(2pi))`. `Book/PublicAssembly/GlobalEquilibrium.lean` reads the landed
-- public global theorem at that dilate, so its initial-trace clause carries the source's own
-- `f^0(v)`. Both are purely additive: no landed declaration changes.
import LandauDamping.Physical.EquilibriumDilation
import LandauDamping.Book.PublicAssembly.GlobalEquilibrium

-- R10, the competitor side of the same dilation. `Physical/CompetitorEquilibrium.lean` carries the
-- decision `MATH-R10-competitor-coefficient-convention` was filed to protect, executed:
-- `Limit.physCompetitorFamily` is the competitor's velocity-moment family with BOTH convention
-- scalars absorbed competitor-side (the sign `(-1)^|alpha|` of factor (1), and the mode
-- normalization `fourierModeNormalization d`), leaving `Limit.physMomentCoeff` and the landed
-- `Limit.profileReconstruction_physCoeff` untouched. `Limit.physCompetitorFamily_schwartz` then
-- says the competitor's family of the LITERAL `f^0` -- the function `Limit.physProfile` subtracts,
-- spelled the source's way -- IS `Limit.analyticMomentFamilyOfSchwartz (velocityDilate f0)`, on
-- the nose, which is factor (2) closed rather than disclosed.
import LandauDamping.Physical.CompetitorEquilibrium

-- R10 Layer D, the mode bookkeeping. `Physical/CoeffShear.lean` is the analysis-direction twin of
-- the landed `Limit.profileReconstruction_shearDot`, which cannot be run backwards for a
-- finite-Sobolev competitor (it hypothesises mixed Gevrey decay). The content is the character
-- factorization `latticeChar l (z + t.v) = latticeChar l z * e^{i t<l,v>}`, which shifts the
-- position mode by `l` and the velocity frequency by `t.l` -- exactly `Limit.shearDot`'s shift --
-- and `Limit.physCoeff_physicalField_shearDot` is the resulting identity at the competitor's own
-- electric field.
import LandauDamping.Physical.CoeffShear
-- `Physical/MomentDeriv.lean` is Layer D's integration by parts: the velocity multiplier at a
-- velocity moment, which is `Limit.dtMoment`'s pair of summands on the analysis side. It carries
-- the derivative of `CylinderFourier.velMonomial` (absent from both repositories) and the
-- a.e.-in-position form of the landed multiplier, which is what a competitor supplies.
import LandauDamping.Physical.MomentDeriv
-- `Physical/PositionSup.lean` supplies blueprint item 19.12's `x`-uniform half, which amendment A5
-- recorded as unavailable: a periodic function is bounded pointwise by the `L¹` norms of its pure
-- position derivatives. It is `Physical/Envelope.lean`'s argument in the position variable alone,
-- where `Limit.boxCoeff_coordDerivX` needs no dominating function.
import LandauDamping.Physical.PositionSup
-- `Physical/PureDeriv.lean` is the bridge between the class's `iteratedFDeriv` and the pure
-- one-directional derivatives every multiplier identity is stated at. The landed
-- `CoordSobolev.norm_iteratedCoordDerivX_le_norm_iteratedFDeriv` hypothesises `ContDiff R infinity`,
-- which a `C^K` competitor does not have; at a PURE index the finite-order route is shorter.
-- `Limit.iteratedPositionDeriv_eq_dirDerivIter` additionally identifies the fibrewise iterate with
-- a joint object, which is what makes it jointly continuous, hence measurable on the product.
import LandauDamping.Physical.PureDeriv
-- `Physical/ClassPositionDeriv.lean` transfers the class's `L^2` control of derivatives OF MOMENTS
-- to pure POSITION derivatives, where the velocity weight commutes through with no Leibniz
-- remainder (`Limit.iteratedPositionDeriv_const_mul`).
import LandauDamping.Physical.ClassPositionDeriv
-- `Physical/LatticeEnvelope.lean` is the decay of `Limit.physCoeff` in the lattice mode, UNIFORMLY
-- in the velocity frequency, at the cost of position derivatives only. That is all the competitor's
-- electric field needs, its coefficients being read on the characteristic line.
import LandauDamping.Physical.LatticeEnvelope
-- `Physical/CompetitorField.lean` identifies the competitor's OWN electric field -- the one
-- `Limit.PhysicalCompetitor.hpde` is stated with -- with the coefficient machinery's
-- `Limit.physicalField` at the competitor's own family. Off the zero mode, which is all the field
-- symbol's factor `k_j` ever reads.
import LandauDamping.Physical.CompetitorField
-- `Physical/CompetitorFieldSummable.lean` is the `l^1` bound on those coefficients, the polynomial
-- replacement for the landed Gevrey one: kernel decay times the lattice envelope, which is uniform
-- in the velocity frequency and so survives being read on the moving line `eta = t.l`.
import LandauDamping.Physical.CompetitorFieldSummable
-- `Physical/ClassVelocityStep.lean` is the `m = 1` velocity-moment commutator, the one analytic
-- side condition of Layer D's integration by parts that the class does not supply directly: the
-- velocity weight does not commute with a velocity derivative, but at ONE derivative the Leibniz
-- inversion is the two-term product rule and the remainder is a moment one order lower. The
-- general-`m` version is `MATH-R10-velocity-moment-commutator` and is not needed by the equation.
import LandauDamping.Physical.ClassVelocityStep
-- `Physical/MomentShear.lean` is shear covariance AT A VELOCITY MOMENT, which is what replaces the
-- position integration by parts: the bracket `D_t = d_v - t d_z` is `d_v` read through the profile
-- change of variables, so transporting to the unsheared variables first leaves only the velocity
-- multiplier, whose hypotheses are fibrewise in position.
import LandauDamping.Physical.MomentShear
-- `Physical/CoeffPositionMultiplier.lean` is the POSITION multiplier with hypotheses a competitor
-- meets. The landed one goes through `Limit.physCoeff_coordDerivX`, whose domination is uniform in
-- position; this one applies the multiplier fibrewise in the VELOCITY, after the Fubini swap
-- `Limit.physCoeff_eq_velocityAnalysis_boxCoeff`, where no dominating function is needed at all.
import LandauDamping.Physical.CoeffPositionMultiplier
-- `Physical/CompetitorBracket.lean` names the bracket `D_t = d_v - t d_z` the profile equation
-- carries, and proves the integrability its two multipliers need: the moment of one velocity
-- derivative, which the Leibniz rule writes as the derivative of the moment minus a lower moment.
import LandauDamping.Physical.CompetitorBracket
-- `Physical/CompetitorQuadratic.lean` realizes `Limit.unregQuad` at a competitor: the field along
-- the free-transport characteristic against the bracket, whose coefficient IS `Limit.dtMoment`.
-- The shear `(k - l, eta - t*l)` comes from the pullback, not from any hypothesis.
import LandauDamping.Physical.CompetitorQuadratic
-- `Physical/CompetitorBackground.lean` is the other field term: the equilibrium's velocity
-- gradient. The equilibrium is a class member (`Limit.memPhysHkEll_of_schwartz`), so it needs no
-- Schwartz-specific integrability -- only the landed relabelling of the equilibrium binder.
import LandauDamping.Physical.CompetitorBackground
-- `Physical/ProfileBracket.lean` is the chain rule that connects `Limit.dtBracket` to
-- `Limit.physProfile`: the velocity gradient of `F` along the characteristic splits as the
-- bracket of the profile plus the equilibrium's own gradient (blueprint item 19.24's bracket half).
import LandauDamping.Physical.ProfileBracket
-- `Physical/CompetitorProfileClass.lean` discharges, at the competitor's own profile, the three
-- hypotheses every Layer D statement carries at an abstract class member: class membership,
-- periodicity, and the `l^1` field bound (`hE`).
import LandauDamping.Physical.CompetitorProfileClass
-- `Physical/ProfileDeriv.lean` names the profile's time derivative and proves its competitor
-- family IS `eq:unreg-profile`'s right-hand side -- the algebraic half of blueprint items
-- 19.24/19.30.
import LandauDamping.Physical.ProfileDeriv
-- `Physical/FTCFubini.lean` is the domination-free differentiation of a parametrized integral:
-- FTC on each fibre, then Fubini. Generic measure theory; promotion candidate
-- (`PROM-R10-ftc-fubini`).
import LandauDamping.Physical.FTCFubini
-- `Physical/ClassL1Core.lean` and `Physical/ClassL1Bounds.lean` bound the `L^1` norm of the
-- derivatives of a moment by the class norm, with the constant bound BEFORE the function -- which
-- is what makes the bound uniform over the horizon.
import LandauDamping.Physical.ClassL1Core
import LandauDamping.Physical.ClassL1Bounds
-- `Physical/ClassNormHorizon.lean` spends the competitor's `hcont` on the compact horizon: one
-- constant dominating the class norm of the profile at every time.
import LandauDamping.Physical.ClassNormHorizon
-- `Physical/FieldUniform.lean` upgrades the competitor's `l^1` field bound from one constant per
-- time to ONE constant for the whole horizon -- the form the time integral needs.
import LandauDamping.Physical.FieldUniform
-- `Physical/ProfileL1.lean` and `Physical/ProfileDerivBound.lean` assemble the uniform `L^1`
-- bound on the profile's time derivative, which is the single estimate the FTC-Fubini route
-- spends and the one the dead domination route could not have supplied.
import LandauDamping.Physical.ProfileL1
import LandauDamping.Physical.ProfileDerivBound
-- `Physical/ProfileMeasurable.lean` supplies Fubini's other hypothesis -- joint measurability of
-- the derivative -- from nothing but the competitor's `C^1` regularity.
import LandauDamping.Physical.ProfileMeasurable
-- `Physical/ProfileIntegral.lean` is the route's conclusion: the coefficient increment IS the
-- interval integral of the coefficient of the profile's time derivative, and hence Lipschitz.
import LandauDamping.Physical.ProfileTimeContinuity
import LandauDamping.Physical.ProfileIntegral
-- `Physical/CoeffJointContinuity.lean` turns the Lipschitz bound into JOINT continuity of
-- `(t, eta) |-> a(t, k, eta)` -- the obstruction `MATH-R8-time-derivative-decay` names on the
-- constructed side, resolved here the same way, through the landed two-term estimate.
import LandauDamping.Physical.CoeffJointContinuity
-- `Physical/PsiContinuity.lean` is the equation's right-hand side, continuous in time: the
-- homogeneous collapse for the background term, and a TIME-FREE majorant for the lattice series.
import LandauDamping.Physical.PsiContinuity
-- `Physical/CompetitorEquation.lean` closes Layer D -- `eq:unreg-profile` at a physical
-- competitor, which is `Limit.UnregProfileSolutionOn.heqn`'s shape (blueprint item 19.30).
import LandauDamping.Physical.CompetitorEquation
-- `Physical/CompetitorConj.lean` is the `hbconj` field (blueprint item 19.18): the zeroth
-- coefficient is Hermitian, which is the Fourier-side form of "the distribution function is
-- real" and the one place the competitor's `hreal` is spent.
import LandauDamping.Physical.CompetitorConj
-- `Physical/CoeffFreqDeriv.lean` differentiates the analysis map in the VELOCITY FREQUENCY -- the
-- opposite direction from `Physical/MomentDeriv.lean`. The `-i` is derived by differentiating
-- under the integral, so no `2*pi` convention is transcribed.
import LandauDamping.Physical.CoeffFreqDeriv
-- `Physical/CompetitorVelocityFamily.lean` is the `hvel` field (blueprint item 19.29): the
-- competitor's family names its own velocity moments. The transform's `-i` meets the family's
-- `(-1)^|alpha|` and what is left is the `+i^|alpha|` the naming identity asks for.
import LandauDamping.Physical.CompetitorVelocityFamily
-- `Physical/PlancherelBridge.lean` closes `MATH-R10-mixed-plancherel-bridge`: the physical
-- analysis map `Limit.physCoeff` IS `FieldTrace.coeffFieldOf` of the `L^2` element the function
-- represents, at the DILATED frequency `2*pi*eta` -- not up to a scalar. With it the mixed
-- Plancherel identity is available for `physCoeff`, with constant `(2*pi)^d` coming entirely
-- from this repository's unnormalized velocity convention.
import LandauDamping.Physical.PlancherelBridge
-- `Physical/VelocityCommutator.lean` closes `MATH-R10-velocity-moment-commutator`: the class
-- controls derivatives OF MOMENTS, every `L^1` passage needs MOMENTS OF DERIVATIVES, and the gap
-- is `[v_i, d_v]`. The `m = 1` case was `Physical/ClassVelocityStep.lean`; this is every `m`,
-- proved without a Leibniz identity (which Mathlib does not have for `iteratedFDeriv`).
import LandauDamping.Physical.VelocityCommutator
-- `Physical/ClassVelocityBounds.lean` turns that into the `L^1` bound on EVERY derivative of a
-- moment at every order -- stated at `iteratedFDeriv`, hence dominating every composition of `m`
-- directional derivatives, which is what the iterated Fourier multipliers ask for.
import LandauDamping.Physical.ClassVelocityBounds
-- `Physical/CoeffPositionExact.lean` removes one order of slack from the landed iterated
-- position multiplier: it holds from `C^m`, not `C^{m+1}`, and that order is not affordable at
-- `m = physClassFloorK d`.
import LandauDamping.Physical.CoeffPositionExact
-- `Physical/CoeffVelocityMultiplier.lean` is the velocity twin, with hypotheses a physical
-- competitor meets: `physCoeff` is a box INTEGRAL in position, so the fibrewise conditions are
-- needed only ALMOST EVERYWHERE in `x`, which is what Fubini reads off the joint integrability.
import LandauDamping.Physical.CoeffVelocityMultiplier
-- `Physical/CoeffWeightedL2.lean` is Layer C's engine: the weighted coefficient square of
-- `physCoeff`, bounded by the `L^2` norms of `u` and its `2d` pure derivatives of order `n`, for
-- every weight order `sigma <= n`. The weight enters SQUARED, which is why the derivative order
-- is `sigma` and not `2 sigma` -- and why the mixed Plancherel bridge was worth building.
import LandauDamping.Physical.CoeffWeightedL2
-- `Physical/ClassCoeffSize.lean` instantiates that engine at a member of the physical class and
-- reads off the three `UnregClassOn` size shapes. Finiteness is proved BEFORE and separately from
-- the size bound (`MATH-P15a-uniqueness-assembly` Blocker 1).
import LandauDamping.Physical.ClassCoeffSize
-- `Physical/ClassFieldSize.lean` transports them across the `nu_d (-1)^|alpha|` the class family
-- carries -- where the `nu_d` cancels the velocity convention's `(2 pi)^d` exactly -- and builds
-- the `S3RegX` bundle (item 19.20) out of the landed fibre producer, at no new analytic cost.
import LandauDamping.Physical.ClassFieldSize
-- `Physical/CompetitorTimeField.lean` is the `htime` field: the competitor coefficient is
-- Lipschitz, hence continuous, on every CLOSED horizon [0, T'] with T' < T -- including the LEFT
-- endpoint, which the left-endpoint generalization of the FTC-Fubini identity now reaches.
import LandauDamping.Physical.CompetitorTimeField
-- `Physical/CompetitorClassOn.lean` is item 19's HEADLINE (blueprint item 19.32): an arbitrary
-- physical competitor IS a horizon class member. Every field is a landed Layer C/D item; the
-- horizon is `T' < T`, which is exactly the half-open interval cleanLD states the
-- classical-solution property on.
import LandauDamping.Physical.CompetitorClassOn
-- `Physical/CompetitorFibre.lean` discharges four of item 19.9's six hypotheses from the physical
-- class, all at EVERY position: the position-Sobolev embedding supplies one integrable velocity
-- profile dominating every fibre, and only PURE POSITION derivatives enter it.
import LandauDamping.Physical.CompetitorFibre
-- `Physical/CompetitorInversion.lean` lands item 19.9 at the physical class: the synthesis
-- recovers a class member from its mixed coefficients, at almost every position and every
-- velocity. The fifth hypothesis needs velocity decay AT a fixed position and that is the one
-- quantifier this packet gives up -- see `MATH-R10-inversion-everywhere-z`, and note the physical
-- uniqueness clause recovers the null set by continuity of both sides.
import LandauDamping.Physical.CompetitorInversion
-- `Physical/PeriodicDetermination.lean` is the a.e.-to-everywhere upgrade in the position: the
-- box tiles, so a continuous `2 pi`-periodic function is determined by its values almost
-- everywhere on it.  General-purpose -- see `MATH-R10-periodic-determination-placement`.
import LandauDamping.Physical.PeriodicDetermination
-- `Physical/CompetitorInitialData.lean` is blueprint item 20.3: the source's "with this initial
-- datum" hypothesis, stated physically, becomes the assembly's coefficient one.  Item 19.10's
-- `hsyn` is paid for BY the competitor here, so `MATH-R8-velocity-integrability` is not invoked.
import LandauDamping.Physical.CompetitorInitialData
-- `Book/PublicAssembly/PhysicalUniquenessOn.lean` is blueprint item 20.4: any classical solution
-- in the physical class agreeing with the constructed one at time zero agrees with it everywhere
-- on `[0,T]`, for every `T` below the competitor's own horizon.  Internal: it names the setup.
import LandauDamping.Book.PublicAssembly.PhysicalUniquenessOn
-- `Book/PublicAssembly/PhysicalUniqueness.lean` is blueprint items 20.5 and 20.6 -- THE PACKET'S
-- HEADLINE.  Textbook uniqueness, publicly stated: one constructed `F`, unique among ARBITRARY
-- classical solutions in `H^K_L` at every regularity level and every horizon beyond `T`, with the
-- uniqueness conjunct carrying NO coefficient-space vocabulary (audited against the printer).
import LandauDamping.Book.PublicAssembly.PhysicalUniqueness
-- `Limit/DatumBridge/SupEmbedding.lean` is the datum bridge's engine: `lem:P11-sup` composed with
-- `s3RegX_weightMul_of_fibre_bounds`, so ONE weighted `L2` hypothesis on a velocity-moment family
-- yields BOTH the Gevrey envelope `GevData` asks for and the polynomial envelope `MomentData`
-- asks for.  No radius is spent; the `L1` clause costs `d+1` Sobolev orders.
import LandauDamping.Limit.DatumBridge.SupEmbedding
-- `Limit/DatumBridge/PhysicalClass.lean` reads `thm:MV`'s "every smooth h_in" at every velocity
-- moment order, and proves the shift identity that makes the `beta`-th moment of the datum's
-- family the ZEROTH moment of the family of `v^beta h_in`.
import LandauDamping.Limit.DatumBridge.PhysicalClass
-- `Limit/DatumBridge/Datum.lean` is `thm:MV`'s displayed datum functional on the coefficient
-- carrier, and the two envelopes it produces at every multi-index.
import LandauDamping.Limit.DatumBridge.Datum
-- `Limit/DatumBridge/Classes.lean` CLOSES `MATH-R10-datum-physical-bridge`: `MomentData`,
-- `GevData` and `InitialClassAt` built from a literal physical `h_in`, not carried as binders.
import LandauDamping.Limit.DatumBridge.Classes
-- `Book/PublicAssembly/PhysicalDatum.lean` is `thm_MV_public_global` with its datum block replaced
-- by a literal physical perturbation; the conclusion is copied character for character.
import LandauDamping.Book.PublicAssembly.PhysicalDatum
-- `Limit/DatumBridge/InitialTrace.lean`: the datum summand of the public initial-trace clause IS
-- the literal `h_in`, at EVERY position -- the a.e. inversion upgraded by continuity and
-- periodicity, the continuity coming from the datum's own joint Gevrey envelope.
import LandauDamping.Limit.DatumBridge.InitialTrace
-- `Book/PublicAssembly/PhysicalTrace.lean`: `thm:MV`'s initial-datum display VERBATIM --
-- `F(0,x,v) = f0(v) + h_in(x,v)` with BOTH summands the source's own physical functions.
import LandauDamping.Book.PublicAssembly.PhysicalTrace
-- `Limit/DatumBridge/SchwartzVelocity.lean`: a velocity-only Schwartz profile lies in
-- `MemPhysHkEll K L` at EVERY pair of orders -- the first genuine member of `MemPhysSchwartz`.
import LandauDamping.Limit.DatumBridge.SchwartzVelocity
-- `Limit/DatumBridge/GaussianDatum.lean` CLOSES `MATH-R10-datum-physical-nondegenerate`: a
-- NONZERO physical perturbation meeting every field of `PhysicalInitialDatum`, at every
-- admissible weight order, radius and exponent.
import LandauDamping.Limit.DatumBridge.GaussianDatum
import LandauDamping.Book.PublicAssembly.CompletionParameters
import LandauDamping.Limit.EpsilonLimit.GlobalTraceContinuity
import LandauDamping.Limit.EpsilonLimit.GlobalTraceEndpoint
import LandauDamping.Limit.EpsilonLimit.GlobalFieldEverywhere
import LandauDamping.Limit.EpsilonLimit.GlobalScatDamping
import LandauDamping.Limit.DatumRadiusCore
import LandauDamping.Limit.PolyGevAbsorb
import LandauDamping.Gevrey.SharpRadius
import LandauDamping.Gevrey.SmallDataAt
import LandauDamping.Gevrey.SourceSmallData
import LandauDamping.Gevrey.InitialBoundsAt
-- R12 C+D: the finite-source datum, its Gaussian approximation, the varying-datum compactness
-- interface, and the public source construction.
import LandauDamping.Book.Independent.SourceDatum
import LandauDamping.Book.Independent.SourceNormAgreement
import LandauDamping.Book.Independent.SourceInverseSlice
import LandauDamping.Book.Independent.SourceFibreSummability
import LandauDamping.Book.Independent.SourceLp
import LandauDamping.Book.Independent.FiniteSynthesisLp
import LandauDamping.Book.Independent.SourceRegularity
import LandauDamping.Book.Independent.SourceDerivativeBounds
import LandauDamping.Book.Independent.SourceReconstruction
import LandauDamping.Book.Independent.SourceZero
import LandauDamping.Book.Independent.ScatteringProfile
import LandauDamping.Book.Independent.PhysicalClass
import LandauDamping.Book.Independent.PhysicalCompetitor
import LandauDamping.Book.Independent.PhysicalClassBridge
import LandauDamping.Physical.ReconstructionInjective
import LandauDamping.Physical.ReconstructionMoments
import LandauDamping.Limit.SourceApproximation.SynthesisConvergence
import LandauDamping.Book.Independent.MassCorrection
import LandauDamping.Physical.SourceGaussianCutoff
import LandauDamping.Physical.SourceGaussianL1
import LandauDamping.Physical.SourceGaussianSynthesis
import LandauDamping.Physical.SourceGaussianClass
import LandauDamping.Physical.SourceGaussianCoefficients
import LandauDamping.Physical.SourceMassMode
import LandauDamping.Limit.EquilibriumBridge.ThresholdMonotonicity
import LandauDamping.Limit.EquilibriumBridge.ConstructionConstant
import LandauDamping.Limit.EpsilonLimit.UniformField.BoundedBackground
import LandauDamping.Limit.SourceApproximation.VaryingBoundedClassFamily
import LandauDamping.Limit.SourceApproximation.HeatStrongConvergence
import LandauDamping.Limit.SourceApproximation.FourierCutoff
import LandauDamping.Limit.SourceApproximation.HeatPointwise
import LandauDamping.Limit.SourceApproximation.CutoffConvergence
import LandauDamping.Limit.SourceApproximation.CutoffWeightedConvergence
import LandauDamping.Limit.SourceApproximation.CutoffBound
import LandauDamping.Limit.SourceApproximation.CoherentHeat
import LandauDamping.Limit.SourceApproximation.CoherentConvergence
import LandauDamping.Limit.SourceApproximation.CoherentNormConvergence
import LandauDamping.Limit.SourceApproximation.CombinedConvergence
import LandauDamping.Limit.SourceApproximation.WeightedConvergence
import LandauDamping.Limit.SourceApproximation.PhysicalEnvelopes
import LandauDamping.Limit.SourceApproximation.ApproximationBudget
import LandauDamping.Limit.SourceApproximation.ApproximationCarrier
import LandauDamping.Limit.SourceApproximation.ApproximationClasses
import LandauDamping.Limit.SourceApproximation.RetainedIdentification
import LandauDamping.Limit.SourceApproximation.SourceBounds
import LandauDamping.Limit.SourceApproximation.SourceEstimates
import LandauDamping.Limit.EpsilonLimit.VaryingDatum
import LandauDamping.Limit.EpsilonLimit.GlobalVaryingDatum
import LandauDamping.Limit.SourceApproximation.VaryingWindow
import LandauDamping.Limit.SourceApproximation.VaryingClassFamily
import LandauDamping.Limit.SourceApproximation.GlobalFromWindow
import LandauDamping.Limit.SourceApproximation.InitialIdentification
import LandauDamping.Book.PublicAssembly.SourceConstruction
import LandauDamping.Book.PublicAssembly.SourceInitialTrace
import LandauDamping.Book.PublicAssembly.SourceConstructionTrace
import LandauDamping.Book.PublicAssembly.SourcePublic
import LandauDamping.Book.PublicAssembly.SourceBudgets
import LandauDamping.Book.PublicAssembly.SourceScattering
import LandauDamping.Book.PublicAssembly.SourceDecay
import LandauDamping.Limit.SourceApproximation.PhysicalMoments
import LandauDamping.Limit.SourceApproximation.GevreySynthesisConvergence
import LandauDamping.Book.Independent.FiniteSynthesisDerivatives
import LandauDamping.Book.Independent.FiniteSynthesisSobolev
import LandauDamping.Book.Independent.ScatteringMoments
import LandauDamping.Book.Independent.PhysicalCompetitorBridge
import LandauDamping.Book.Independent.Core
import LandauDamping.Physical.SourceScatteringMoments
import LandauDamping.Physical.SourceScatteringConclusion
import LandauDamping.Physical.SourceClassicalRegularity
import LandauDamping.Book.PublicAssembly.LiteralEquilibrium
import LandauDamping.Book.PublicAssembly.IndependentConstruction
import LandauDamping.Book.Independent.SourcePhysicalClassAllTime
import LandauDamping.Physical.SourcePhysicalCompetitorAssembly
import LandauDamping.Book.PublicAssembly.UniquenessSubhorizon
import LandauDamping.Book.PublicAssembly.PhysicalUniquenessSchwartz
import LandauDamping.Book.PublicAssembly.SourcePhysicalUniqueness
import LandauDamping.Physical.StationaryCompetitor
import LandauDamping.Book.PublicAssembly.SourceZeroConclusion
import LandauDamping.Physical.SourceFieldConclusion
import LandauDamping.Physical.SourceScatteringPhysical
import LandauDamping.Physical.SourceTransportScattering
import LandauDamping.Book.PublicAssembly.SourcePositiveConclusion
import LandauDamping.Book.PublicAssembly.IndependentTheorem
import LandauDamping.Book.Independent.SourceDatumScale
import LandauDamping.Book.PublicAssembly.IndependentNonvacuity

/-!
# LandauDamping.All

Aggregator for the Landau-damping development. Re-exports the `AnalysisBase`
foundation plus the paper layer (bucket C -- echo/Volterra/Gevrey-profile machinery
and the regularized-VP program) as it is migrated phase by phase.
Add one import line per module as it lands; see
`_formalization/phase4_bucket_c_staging_plan.md`.
-/
