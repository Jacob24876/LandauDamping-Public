---
module_path: LandauDamping/Limit/EquilibriumBridge.lean
import_path: LandauDamping.Limit.EquilibriumBridge
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: equilibriumClass_of_analyticMomentDatum
    status: partial
    divergence: "Constructs `thm:MV`'s equilibrium side -- all fifteen fields of
      `Limit.EquilibriumClass`, with actual witnesses -- from `thm:MV`'s own displayed `f0`
      hypothesis at an explicit positive `delta0`, at the rate `lam0` **undiminished**. It is
      narrower in one respect: `thm:MV` quantifies over a smooth physical `f0` of `v`, while this
      quantifies over a coefficient family satisfying `AnalyticMomentDatum` -- the family is carried
      with its naming equation, on `FieldTrace.IsVelocityMomentFamily`'s landed convention, rather
      than constructed from `f0` by mixed Fourier transform. Consequently the `(2pi)^{|alpha|}`
      normalization implicit in that convention (Mathlib's Fourier transform gives
      `f0 alpha = Fourier((-2pi v)^alpha f0)`) is not reconciled: `physicalMomentSum` exceeds
      cleanLD's displayed sum by at most `(2pi)^{M_0}`, absorbed into `delta0`, whose dependency
      list already contains `M_0`. Nothing else is narrower: the order condition `d < 2q` at
      moments of order `<= q+1` **is** cleanLD's `M_0 > d/2 + 1`; the hypothesis
      `hlam1 : P.lam1 < lam0` **is** cleanLD's own `lam0 > lam1 > lam2 > 0`; `bridgeDelta0`'s
      dependency list is a sub-list of cleanLD's; and `bridge_hstar` needs no sign hypothesis on
      `C_W` where cleanLD assumes `C_w > 0`.
      BOTH RESIDUAL CLAUSES ARE DISCHARGED DOWNSTREAM, 2026-09-04, and this row is kept `partial`
      only because it describes THIS declaration. `Limit.equilibriumClass_of_schwartz`
      (`EquilibriumBridge/SchwartzDatum.lean`) is the same conclusion over a Schwartz-class
      physical `f0`, with the family constructed by Fourier transform and the naming equation
      proved; `Limit.analyticMomentFamilyOfSchwartz_eq_fourier_moment`
      (`EquilibriumBridge/SchwartzMoments.lean`) proves the `(2pi)^{|alpha|}` identity rather than
      asserting it. The one thing that construction costs is a radius margin, recorded on
      `MATH-R3-hreg-radius-margin`."
  - label: thm:MV
    declaration: bridge_hG0bd
    status: proved
    divergence: "The Gevrey/moment budget half (P13 H9, `EquilibriumClass.hG0bd`) of the
      equilibrium side, with `G_0 = bridgeG0` explicit. Generic in the ambient `(P.lam1, P.sstar)`:
      the only parameter facts used are `P.hsstar : sstar <= 1`, `0 <= P.lam1` and
      `P.lam1 < lam0` -- so it survives R2's `sstar -> s` repair unchanged."
tags:
  - equilibrium
  - main-theorem
  - gevrey
  - weak-coupling
  - explicit-constants
---

# R3 — the equilibrium topology and threshold bridge

## Main definitions

- `equilibriumClass_of_analyticMomentDatum` — **THE R3 DELIVERABLE**: `Limit.EquilibriumClass P W C_W f0` constructed from `cleanLD.tex` `thm:MV`'s own displayed equilibrium hypothesis. A `def` and not a `theorem`, because `EquilibriumClass` is a structure in `Type` — which is also what makes it supply the *actual* witness fields (`f0hat := f0 0 0`, `gradf0hat := fderiv f0hat`, `C_f0 := bridgeC_f0`, `G0 := bridgeG0`, `lam0 := lam0`) rather than the `Nonempty (...)` the blueprint explicitly ruled out.

## Main theorems

- `bridge_hG0bd` — **item 4**: `e^{lam1 <zeta>^{sstar}}(||f0hat|| + <zeta> ||grad f0hat||) <= bridgeG0`, uniformly in `zeta`. The chain is `<zeta>^{sstar} <= <zeta>` (from `P.hsstar`), exponent-1 analytic decay at radius `lam0` against the Gevrey factor at radius `lam1`, leaving `e^{-(lam0-lam1)<zeta>}(A + B<zeta>)`, then the linear-times-exponential sup.
- `norm_fderiv_f0_le` — **item 4, the gradient**: `||grad f0hat(zeta)|| <= d * bridgeCgrad * e^{-lam0 <zeta>}`. The factor `d` is what `CoordSobolev.norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le` charges for expanding one argument slot in the basis; the coordinate derivatives it wants *are* `i^{|beta|} f0 beta 0` by the datum's naming equation.
- `norm_fderiv_le_norm_iteratedFDeriv_one` — `||Df(x)|| <= ||D^1 f(x)||`, the one small bridge from `fderiv` to the order-1 iterated derivative.
- `mul_exp_neg_le_inv` — `t e^{-ct} <= 1/c` for `c > 0` and every real `t`, from `x <= e^x`. Where `P.lam1 < lam0` is spent.

## Mathematical role

The headline theorem quantifies over `Limit.EquilibriumClass`, an entirely Fourier-side object;
`cleanLD.tex` `thm:MV` hypothesises the equilibrium through one displayed `L^2` inequality in
physical velocity space. This packet is the bridge, in four files on the item seams —
`EquilibriumBridge/Embedding.lean` (item 1), `EquilibriumBridge/Datum.lean` (item 2),
`EquilibriumBridge/Constants.lean` (items 3 and 5), and this shell (items 4 and 6).

### The blueprint's two anticipated radius losses did not occur

**Note 1 (`hf0dec`'s rate).** The blueprint warned that extracting a pointwise bound from an
order-`M_0` `L^2` bound "will generically only close at a rate `lam0' < lam0`", and asked for the
constructor to be built parametrically in the spent radius. No radius is spent:
`lem:P11-sup` carries its weight on both sides, so dividing by it at the single point returns the
full rate, and `EquilibriumClass.lam0` is instantiated at `lam0` itself. **R1's radius budget has
nothing to reserve on this account.** What the embedding costs is the *order*, and cleanLD already
pays it: `M_0 > d/2 + 1` is `d < 2(M_0 - 1)`, i.e. `d < 2q` at `M_0 = q + 1`.

**Note 2 (`hG0bd`'s radius).** The budget genuinely needs `P.lam1 < lam0`, since exponent-1
analytic decay at radius `lam0` dominates Gevrey-`sstar` decay at radius `lam1` only then. The
blueprint expected that to be an added hypothesis; it is not — `thm:MV` opens with
`lam0 > lam1 > lam2 > 0`. What is left for R1 is narrower: `LDParameters` carries `lam1` but not
`lam0`, the equilibrium's radius being a parameter of the equilibrium rather than of the ambient
hierarchy, so the relation is supplied at the call site rather than read off `P`.

### The one real divergence

`f0` is carried with its naming equation, not constructed from a smooth physical `f0` of `v`. That
is the landed convention (`FieldTrace.IsVelocityMomentFamily`'s docstring gives the reason), but it
means `thm:MV`'s "for every smooth `f0`" is not yet quantified over, and the `(2pi)^{|alpha|}`
normalization the convention hides is not reconciled. See the `thm:MV` divergence row above.

## Downstream users

- `LandauDamping/Limit/EquilibriumBridge/SchwartzDatum.lean` —
  `Limit.equilibriumClass_of_schwartz` retypes this constructor over `thm:MV`'s own quantifier, a
  Schwartz-class physical `f0`, with the coefficient family constructed by Fourier transform and
  the naming equation proved rather than carried. That closes the carried-family half of this
  page's `thm:MV` divergence and register entry `MATH-MAIN-equilibrium-public-bridge`; the
  `(2pi)^{|alpha|}` clause of the same divergence is proved in
  `EquilibriumBridge/SchwartzMoments.lean`. A public assembly should call
  `equilibriumClass_of_schwartz` (or its `_of_bound_at_lam0` variant) rather than this
  constructor, which stays as the family-level layer both go through.

The rest of the public assembly is still R1's job (placing `lam0` in the parameter budget) and
R4's (wiring the constructed class into the headline).

## Compatibility notes

Per the blueprint's non-goals, no attempt is made to resolve how `lam0` feeds R1's overall radius
budget, and R2's `sstar -> s` repair is not performed even though `bridge_hG0bd` touches
`P.sstar` — that proof uses only `P.hsstar : sstar <= 1` and `0 <= P.lam1`, so it is generic in
whatever `sstar` the ambient `LDParameters` carries and survives R2 unchanged.

## Deferred tasks

- `MATH-MAIN-equilibrium-public-bridge` is **narrowed, not closed**: the constructor and the
  explicit positive `delta0` are here; the physical-to-coefficient construction of `f0` from a
  smooth `f0(v)`, with `ass:P07-f0`'s naming equation proved rather than assumed, is not.
- `PROM-R3-equilibrium-bridge-general` — `norm_fderiv_le_norm_iteratedFDeriv_one` and
  `mul_exp_neg_le_inv` here, plus four lemmas in `EquilibriumBridge/Embedding.lean`, are
  general-purpose and staged for promotion.
- **No `#print axioms` probe was added** for this packet's public declarations
  (`equilibriumClass_of_analyticMomentDatum`, `bridge_hG0bd`, `norm_f0_zero_le`, `bridge_hstar`).
  R3's brief deferred `check_axioms.py` to a shared sweep with the packet running in parallel, and
  `Meta/AxiomsAudit/Limit.lean` was already modified in the working tree by that packet — the wrong
  moment to edit it. This is exactly the audit-coverage omission
  `HYG-axioms-audit-hard-cap` names ("did this packet add any public declaration the axiom audit
  never reads"), and it belongs to that entry's existing backlog rather than to a new one.
- **The vacuity risk is closed (2026-09-04).** This bullet previously read "`AnalyticMomentDatum`
  is not inhabited in this repository", so the constructor was conditional on a bundle nothing here
  showed satisfiable. `Limit.analyticMomentDatum_gaussian`
  (`Limit/EquilibriumBridge/PhysicalDatum.lean`) now supplies all four fields at the Gaussian, at
  every order and every radius `0 <= lam0`, with `Limit.gaussianMomentFamily_zero_zero_ne_zero` as
  the nondegeneracy — so the conclusion is reached at a genuine equilibrium and not at the all-zero
  datum `Limit/Admissible.lean`'s own docstring warns about.
- **The conjunction with `hmom`/`hdelta0` is satisfiable too, and not degenerately.** The witness
  alone did not settle that — the all-zero family satisfies cleanLD's smallness trivially, so
  "non-vacuous" could still have meant "only degenerately so".
  `Limit.nonempty_equilibriumClass_nondegenerate`
  (`Limit/EquilibriumBridge/SmallGaussian.lean`) closes it: `physicalMomentSum` is homogeneous of
  degree one, so scaling the Gaussian family by `bridgeDelta0 / (1 + physicalMomentSum ...)` lands
  the sum at the threshold with the zeroth moment still nonzero, and this constructor then produces
  an actual `EquilibriumClass` there. **So nothing about this theorem is vacuous; what is left on
  `MATH-MAIN-equilibrium-public-bridge` is only the source's quantifier**, recorded in the
  `thm:MV` divergence row above.
