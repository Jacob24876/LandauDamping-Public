import LandauDamping.RegularizedVP.Carrier.Weight
import LandauDamping.RegularizedVP.Carrier.Graph
import LandauDamping.RegularizedVP.CarrierBridge
import LandauDamping.RegularizedVP.Field
import LandauDamping.RegularizedVP.LocalLipschitz
import LandauDamping.RegularizedVP.LocalExistence
import LandauDamping.RegularizedVP.SkewCancellation
import LandauDamping.RegularizedVP.EnergyEstimates
import LandauDamping.RegularizedVP.GlobalExistence
import LandauDamping.RegularizedVP.ProfileGWP.Surfaces
import LandauDamping.RegularizedVP.ProfileGWP.Headline
import LandauDamping.RegularizedVP.Concrete.Carrier
import LandauDamping.RegularizedVP.Concrete.Recovery
import LandauDamping.RegularizedVP.Concrete.FieldSpace
import LandauDamping.RegularizedVP.Concrete.Section
import LandauDamping.RegularizedVP.Concrete.Product
import LandauDamping.RegularizedVP.Concrete.Field
import LandauDamping.RegularizedVP.Concrete.Continuity
import LandauDamping.RegularizedVP.Concrete.Ceiling
import LandauDamping.RegularizedVP.Concrete.Assemble
import LandauDamping.RegularizedVP.Concrete.SingleMode
import LandauDamping.RegularizedVP.Concrete.Nondegeneracy
import LandauDamping.RegularizedVP.Concrete.Smoothing
import LandauDamping.RegularizedVP.Concrete.IBP
import LandauDamping.RegularizedVP.Concrete.ContinuityQuadratic
import LandauDamping.RegularizedVP.Concrete.Quadratic
import LandauDamping.RegularizedVP.Concrete.QuadraticNondegeneracy
import LandauDamping.RegularizedVP.Concrete.SkewBridge

/-!
# The regularized-VP continuation layer -- aggregator

A thin re-export shell over the modules of the regularized Vlasov–Poisson
continuation layer (packets P00B and P00), so a consumer importing this one module resolves
every name of the chain unchanged. It declares nothing itself, and has no module page.

Chain, in dependency order:

* `Carrier/Weight` -> `Carrier/Graph` -- the `X_*` carrier: the polynomial velocity weight
  `P_M`, the weighted measure `μ_M`, and `Xast d M = L²(μ_M)` with its Hilbert-space
  instances and graph operators `A_α`;
* `CarrierBridge` -- the physical space `H_phys` and two-sided base-norm domination;
* `Field` -> `LocalLipschitz` -- the vector field `NL_ε`, the imported-estimate bundle, and
  the local Lipschitz / growth / joint-continuity bounds;
* `LocalExistence` -- the Picard–Lindelöf layer and the `(∗)` uniform-local-existence
  predicate;
* `SkewCancellation` -> `EnergyEstimates` -- the exact skew cancellation, the `L²` Grönwall
  bound and the `X_*` differential inequality;
* `GlobalExistence` -- the continuation criterion and global existence;
* `ProfileGWP/Surfaces` -> `ProfileGWP/Headline` -- the packet-facing MR1-MR4 / AUX1-AUX3
  surfaces and the GWP headline `regularizedVP_gwp_headline`;
* `Concrete/*` (P16a) -- the concrete instantiation layer: `Concrete/Carrier` (the
  carrier/coefficient bridge, hypothesis-free), `Concrete/Recovery` (the physical recovery, the plain
  inclusion `A₀ : L²(P_M·μ) ↪ L²(μ)` -- gate `G3` branch (P-A), **not** the source's `m(D)⁻¹`;
  see `DEC-7`), `Concrete/FieldSpace` (`W^{N,∞}_{z,v}` as a normed space),
  `Concrete/Section` (the measurable section of the `2π`-cover), `Concrete/Product` (**A4**,
  the tame product), `Concrete/Field` (the field functional with **A1**/**A2**),
  `Concrete/Continuity` (**B3′**, joint continuity of `NL_ε` in the integral `X_*` norm),
  `Concrete/Ceiling` (the `L²` ceiling when the transport term vanishes) and
  `Concrete/Assemble` (the bundle term and the headline), and -- closing
  `MATH-P16-nondegeneracy` -- `Concrete/SingleMode` (the single-mode carrier witness, whose
  concrete field vanishes nowhere) with `Concrete/Nondegeneracy` (that witness read at the
  bundle: the field and the vector field are both nonzero, so the headline is not vacuous),
  and -- P16b -- `Concrete/Smoothing` (**A3**, `lem:P00-Smap`, the smoothing operator and its
  shifted gradient at budget `M = 0`), `Concrete/IBP` (`ShiftedDivIBP` as a **theorem**),
  `Concrete/ContinuityQuadratic` (B3′ with both product slots moving), `Concrete/Quadratic`
  (`quadraticBundle` and the headline for the full equation),
  `Concrete/QuadraticNondegeneracy` (`Feps ≠ 0` for that bundle -- the closed half of
  `MATH-P16-quadratic-nondegeneracy`) and `Concrete/SkewBridge` (the skew-bridge datum from the
  analytic inputs that stay open).

Two of these are not on a single linear chain: `LocalExistence` and `EnergyEstimates` are
siblings over `LocalLipschitz`, and `GlobalExistence` is the first module needing both.
`ProfileGWP/Headline` is no longer the sink -- `Concrete/Assemble` is.

**Everything from `Field` up to `ProfileGWP/Headline` is stated over an arbitrary
imported-estimate bundle, and `Concrete/Assemble` supplies one.** P16a constructs
`linearizedBundle`, a term of `ass:P00B-imported-estimates` at `Seps := 0`, so
`regularizedVP_linearized_gwp` is the P00 headline with **no bundle hypothesis and no `hL2ceil`
hypothesis** -- for the *linearized* equation, i.e. the first term of `eq:reg-profile` only.
Three things that packet found and repaired rather than routed around, each a bundle field the
real objects could not satisfy: `DEC-P16-dt-bounded` (`∇_v`, `∇_z` are unbounded, only
`𝒟ₜ ∘ S_ε` is), `DEC-P16-vector-index` (the erased `Fin d` dot product), and
`MATH-P16-feps-continuity` (`t`-continuity of `𝓕_ε` in a **sup** norm is false; the source states
it for `NL_ε` in `X_*`, where it is true).

**P16b supplies a second bundle, with the transport term real.** `Concrete/Smoothing` builds
`S_ε` and proves **A3** (`lem:P00-Smap`) -- the packet's one genuinely open estimate -- at budget
`M = 0`; `Concrete/IBP` turns the `ShiftedDivIBP` **gate** into a theorem and shows `VDecayFlux`
is not a necessary input for it; `Concrete/ContinuityQuadratic` is B3′ with both slots of the tame
product moving; and `Concrete/Quadratic` assembles them into `quadraticBundle`, whose `S_ε` is
injective, so `NL_ε` is the **full** `eq:reg-profile` right-hand side.
`regularizedVP_quadratic_gwp` is the headline for it, conditional on one datum -- the skew bridge
(`MATH-P16-seps-smooth-lift`) -- because `Concrete/Ceiling` now derives the `L²` ceiling from that
bridge rather than assuming it (`DEC-8`, closed, over `AnalysisBase`'s new
`AbstractODE.normSq_hasDerivWithinAt`). `Concrete/SkewBridge` then reduces that datum to the
analytic inputs it genuinely rests on -- six of its twelve fields are derived, including the two
that were **unsatisfiable** while `physRep` was a Fourier multiplier -- and
`regularizedVP_quadratic_gwp_of_lift` is the headline over those inputs.

Both bundles are narrower than the source in ways their pages state: `linearizedBundle` drops the
quadratic term; `quadraticBundle` keeps it but sits at `M = 0` (`MATH-P16-smoothing-xast`) with an
inclusion `physRep` in place of the Gevrey recovery (`DEC-7`, reopened -- see
`Concrete/Quadratic`'s docstring). What is *not* established for the quadratic bundle is an
unconditional witness that the **vector field** is somewhere nonzero:
`MATH-P16-nondegeneracy` closed that for the linearized bundle, and
`Concrete/QuadraticNondegeneracy` closes the `Feps ≠ 0` half for the quadratic one, but
`NL_ε = L₁ + L₂ ≠ 0` needs an `L²`-independence argument this repository has no machinery for
(`MATH-P16-quadratic-nondegeneracy`). The carrier modules (`Carrier/*`, `CarrierBridge`) assume nothing, and neither does
any `Concrete/*` module.
-/
