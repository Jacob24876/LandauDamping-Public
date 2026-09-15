---
module_path: LandauDamping/RegularizedVP/SkewCancellation.lean
import_path: LandauDamping.RegularizedVP.SkewCancellation
namespace: RegularizedVP
dependency_layer: Kinetic
status: partial
source: p00b-xast-continuation
alignment:
  - label: lem:P00B-skew-cancellation
    declaration: l2_skew_cancellation
    status: partial
    divergence: >
      Four of the paper's proof steps are carried as explicit hypotheses rather than
      derived, and they are the honest seam of the argument. `ShiftedDivIBP` assumes
      the integration-by-parts identity that the paper obtains from periodicity in
      `z` and Gaussian decay in `v`; `VDecayFlux` is the `v`-boundary flux at
      infinity, which the migration source's own analysis marks as a missing
      hypothesis; `ZPeriodicLift` is the `z`-periodicity; and `LiftL2Transport` is
      the identification of the ambient inner product with the lift integral -- the
      seam where the Euclidean lift `X d` meets the ambient measure space,
      deliberately gated so that no box-to-torus identification is fabricated. The
      ambient space is an abstract `H` with `[NormedAddCommGroup H]
      [InnerProductSpace C H]` as of 2026-08-07; at `H = H_phys d` this is L8 exactly
      as ported, and the generalization cost zero proof lines
      (`MATH-P08-drift-imaginary-gate`, restated). Note
      also that `ZPeriodicLift`, `VDecayFlux` and the field smoothness are *formally
      unused*: `ShiftedDivIBP` already assumes their consequence, so the gating is
      coarser than the hypothesis list suggests. The conclusion itself is the paper's
      exactly -- exact vanishing, no constant and no error term. Since 2026-08-08 the
      three period-carrying gates take the period `P` as a parameter instead of fixing
      it at `1`; the paper's `P` is `1` (the unit cell), and as of `P16b` item 34 every
      consumer in this packet carries `P` too rather than fixing it, so this row is
      unchanged in content. The parameter exists because `prop:P08-decomp` works on the
      `2pi` cover (`MATH-P08-drift-period-cover`), and it too cost zero proof lines --
      no proof here inspects the fundamental domain, and `shiftedVelocityDeriv` is
      untouched. As of `P16b` two of the four gates are derivable rather than open:
      `ShiftedDivIBP` is a theorem (`shiftedDivIBP_of_integrable`, `Concrete/IBP.lean`)
      under smoothness, `P`-periodicity of both field and lift, and integrability, and
      `VDecayFlux` is **not needed** for the `v`-half at all -- Mathlib's whole-space
      integration by parts carries no decay hypothesis. This row keeps `status: partial`
      because the gates remain hypotheses *of this general statement*, which is consumed
      at two carriers and two periods and would be narrowed by specializing.
  - label: eq:P00B-skew-cancellation
    declaration: l2_skew_cancellation
    status: partial
    divergence: >
      The displayed identity `re ⟪f, S_ε(𝓕·𝒟ₜ S_ε f)⟫ = 0`, with the same gating as
      the lemma row. One structural difference: the paper's `S_ε f` is spelled here
      as an abstract descent `descendToHphys u` together with the representation
      `descendToHphys u = S_ε f`, because the smooth lift `u` lives on `X d` while
      `f` lives in the ambient Hilbert space -- an arbitrary complex inner-product
      space `H` since 2026-08-07, `H_phys d` at every consumer in this packet.
tags:
  - regularized-vp
  - skew-cancellation
  - integration-by-parts
  - shifted-divergence
  - v-decay
  - gated-hypothesis
  - landau-damping
---

# L8 — exact skew cancellation

`lem:P00B-skew-cancellation`: the quadratic pairing `re ⟪f, S_ε(𝓕·𝒟ₜ S_ε f)⟫` vanishes
**exactly**. First half of Stage 7 slice 5, and what makes the `L²` energy estimate close.

## Main definitions

- `fundamentalDomain` — `[0,P)^d × ℝ^d`, the fundamental domain of the `(z,v)`-lift, at a
  parametric period `P`.
- `normSqC` — `‖u‖²` lifted to `ℂ`.
- `skewIntegrand` — `𝓕 · 𝒟ₜu`, summed per component, with the `−t∇_z` term explicit. **No
  period appears here**: the generalization does not rescale `z`.
- `VDecayFlux` — the `v`-direction boundary-flux-at-infinity **gate**. Carries no period.
- `ZPeriodicLift` — `z`-block `P`-periodicity of the lift.
- `ShiftedDivIBP` — the integration-by-parts **gate**: a genuine equation of real Bochner
  integrals, never `True`.
- `LiftL2Transport` — the lift ↔ `Lp(ZV)` transport **gate**.

## Main theorems

- `fundamentalDomain_one` — at `P = 1` the domain is the unit cell `[0,1)^d × ℝ^d` the layer
  was written against; `(1 : X d)` is `fun _ => (1 : ℝ)`, so this is definitional.
- `re_fderiv_normSq` — **the analytic kernel**: for `g` differentiable at `x`,
  `Re (D(‖g‖²) x h) = 2 Re(conj (g x) · D g x h)`. Content: writing `‖g‖² = conj g · g`,
  the product rule gives `conj g · Dg + g · conj(Dg)`, a complex number plus its own
  conjugate.
- `re_conj_mul_skewIntegrand` — the pointwise real-part identity
  `Re(conj u · (𝓕·𝒟ₜu)) = ½ ∑_j F_j Re (𝒟ₜ‖u‖²)_j`, applying the kernel to both `fderiv`
  slots of `𝒟ₜ = ∇_v − t∇_z`.
- `re_inner_skew_reduction` — self-adjointness of `S_ε` plus the transport gate collapse
  the ambient pairing to `½ ∫ ∑_j F_j Re (𝒟ₜ‖u‖²)_j`.
- `l2_skew_cancellation` — **L8**: the pairing is `0`, exactly.

## Mathematical role

The nonlinear transport term contributes nothing to the growth of the physical `L²`
energy. Consumed by `EnergyEstimates.lean` through `L2SkewBridgeData`, which supplies the
two intertwining equations relating the abstract lift to the bundle's `S_ε` and `physRep`.

## The gates, and which of them are still seams

This was the packet's grade-D step, and the port inherited gates rather than obligations.
`ShiftedDivIBP` and `VDecayFlux` were exactly where the source's own analysis stops:
its `v`-boundary flux is flagged as a missing hypothesis, and the IBP identity over
`[0,P)^d × ℝ^d` is assumed rather than proved. `LiftL2Transport` is a different kind of
gate — it is the *type* seam, since the smooth lift lives on the Euclidean
`X d = Fin d → ℝ` (where `fderiv` in each block makes sense) while the pairing is taken in
an ambient complex inner-product space. Those are not the same space and nothing here
identifies them.

**Two of the four changed status in `P16b` (2026-08-21), and the module docstring now says so.**

- `ShiftedDivIBP` **is a theorem** under the hypotheses of
  `RegularizedVP.shiftedDivIBP_of_integrable` (`Concrete/IBP.lean`, item 33): smoothness of the
  field and the lift, `P`-periodicity of **both**, and integrability per direction, with `0 < d`.
- `VDecayFlux` is **retired as a necessary input** for the `v`-half. Item 31
  (`integral_fderiv_eq_zero_of_integrable`) gets `∫ ∂_j G = 0` over `ℝ^d` from Mathlib's
  `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` at `g ≡ 1`, which carries **no**
  decay-at-infinity hypothesis. So the source's own `MISSING_HYPOTHESIS` was never needed for
  this step — a finding about the source's proof, not about this port.

Both gates nevertheless **stay** in this layer's statements, and that is not inertia:
`l2_skew_cancellation` is consumed at two different carriers (`H_phys d` and `CylinderL2 d d`)
and two different periods, and item 33's theorem carries hypotheses this layer's statement does
not — in particular `P`-periodicity of the *field*, which the concrete `pullbackField` satisfies
only because it is a finite Fourier sum. Specializing the general statement to the derivable case
would narrow it for no gain.

**The ambient space is abstract, since 2026-08-07.** `LiftL2Transport`,
`re_inner_skew_reduction` and `l2_skew_cancellation` range over
`{H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]` in place of `H_phys d`. The
proofs use *nothing* about the carrier beyond its complex inner product — no `Lp`, no
measure, no `MemLp`, no completeness, no `IsScalarTower` (`instIsScalarTowerHphys` of
`CarrierBridge.lean` is used by none of them) — so the proof scripts are **unchanged** and
the generalization cost **zero new proof lines**. Every existing consumer
(`L2SkewBridgeData`, `mr3_l2_skew_cancellation`, `main_l2_skew_cancellation`, the three
`Meta/AxiomsAudit.lean` probes) still typechecks by unification at `H = H_phys d`, with no
call-site edit. What it buys is `prop:P08-decomp` Step 5 at
`H = CylinderFourier.CylinderL2 d d` **without** transporting anything across the
`cylinderMeasure ↔ volume` measure seam; the `subst`-based isometry route was measured and
rejected, so `MATH-torus-instance` is untouched. The binder `descendToHphys` keeps its
historical name so that no call site changes; read it as "the descent map into the ambient
space".

**The period is abstract too, since 2026-08-08, and for the same measured reason.**
`fundamentalDomain`, `ZPeriodicLift`, `ShiftedDivIBP` and `LiftL2Transport` take a period
`P : ℝ`; `fundamentalDomain d P` is `Set.Ico (0 : X d) (fun _ => P) ×ˢ univ`, and
`fundamentalDomain_one` records that `P = 1` is the unit cell definitionally. No proof in this
module inspects the domain, so **the generalization cost zero new proof lines** — the same
measurement as the carrier generalization above. `VDecayFlux` is untouched (it is a `v`-direction
statement), and crucially **`skewIntegrand` and `shiftedVelocityDeriv` are untouched**: this is
not a rescaling of `z`, and no factor of `P` appears anywhere. Every existing consumer
(`L2SkewBridgeData`, `skew_re_zero`, `mr3_l2_skew_cancellation`, `main_l2_skew_cancellation`, the
`Meta/AxiomsAudit.lean` probes) instantiates `P = 1` and is unchanged in content. What it buys is
that `prop:P08-decomp` can state its drift gates at `P = 2π`, the period of
`Internal.TorusBox.boxToTorus` and hence of `dtLift`: at `P = 1` that bundle asked for a lift
periodic in two incommensurable periods, hence — being continuous — constant in `z`, so it was
nonvacuous only on `z`-trivial data. `MATH-P08-drift-period-cover` records the finding and this
repair.

The temptation when porting is to discharge one of these opportunistically. The blueprint's
risk register says not to, and this port does not — the discharge that did land (`P16b` item 33)
is a *separate* theorem in a separate module, leaving this layer's generality intact.

**Three hypotheses are formally unused, which is a fact worth recording rather than
hiding.** `hu_per`, `hF_smooth` and `hdecay` are what would *justify* the IBP identity —
periodicity kills the `z`-boundary flux, decay kills the `v`-boundary flux — but `hIBP`
assumes that identity outright, so the proof never needs them. They are kept because they
are part of L8's stated surface and because they record what a future discharge of `hIBP`
must use; removing them would make the theorem *look* stronger while gating exactly as
much. The module suppresses the unused-variable linter on that one declaration, with the
reason in its docstring. `hu_smooth` **is** used, for the block differentiability the
pointwise identity needs.

**That prediction is now settled, and it was two-thirds right.** `P16b` item 33 discharges
`hIBP` using `hu_per` and `hF_smooth` — plus `P`-periodicity of the *field*, which this layer
does not require — and **not** `hdecay`. So `hdecay` remains in the surface as a record of the
source's own argument, not as an input to any Lean proof here or downstream.

## Downstream users

`LandauDamping/RegularizedVP/EnergyEstimates.lean` (the rest of slice 5), via
`L2SkewBridgeData` and `skew_re_zero`.

`LandauDamping/Gevrey/Nonlinear/Cancellation.lean` (P08 items 50, 56, 57) and
`LandauDamping/Gevrey/Nonlinear/Decomposition.lean` (P08 item 67, `lem:P08-leibniz`) both read
`skewIntegrand` as P08's transport operator `L = F_eps . D_t`, so the two packets share one
definition of `L` and compose without a bridge.

## Compatibility notes

- Imports `LandauDamping.RegularizedVP.CarrierBridge` (for `H_phys`) and
  `LandauDamping.Base.CoordSobolev`. This is the **first** Stage-7 module to touch the
  field-trace layer — the blueprint expected that in slice 3, but slices 3 and 4 keep the
  field space abstract.
- **Operator re-pointing.** The source's `FieldTrace.shiftedVelocityDeriv`,
  `FieldTrace.shiftedVelocityDeriv_def`, `FieldTrace.shiftedDivergence` are this repo's
  `CoordSobolev.*`: Stage 5 moved them out from behind the field-trace name, for the reason
  the `CoordSobolev` page records. The definitions are unchanged, so every statement is
  verbatim modulo the namespace.
- **Geometry namespace.** `X d = Fin d → ℝ` is `AnalysisBase`'s `Geometry.X`, where the
  source wrote `PDEGeometry.X`. Same definition.
- `BoxTorusMixedL2Iso.H_phys d` is `CarrierBridge`'s `H_phys d`. The source's `L8` never
  touches the box carrier or the isometry `J`, so nothing else from that module is needed.
  Since the 2026-08-07 carrier generalization the module needs `H_phys` for nothing at all
  except the historical import; the three generalized declarations mention no carrier.
- **Verbatim port** of `PDE/Kinetic/RegularizedVP/SkewCancellation.lean` at TestProject tag
  `phase4-reference` (`d806e17`), Mathlib `5e932f97dd` (v4.29.1). Statements and proofs
  unchanged apart from the re-pointings above.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **The four gates stay gates *in this layer*, but two of them are no longer open questions.**
  The prediction recorded here until `P16b` — that discharging `ShiftedDivIBP` and `VDecayFlux`
  "would be genuine new analysis (a divergence theorem on `𝕋^d × ℝ^d` with a decay hypothesis on
  the Gaussian-smoothed class)" — was half wrong: the divergence theorem is real work
  (`Concrete/IBP.lean`, item 33) but the **decay hypothesis is not needed at all**, because
  Mathlib's whole-space integration-by-parts asks only for integrability. That is the substantive
  correction this slice makes to this page.
- `LiftL2Transport` is still a gate here. Discharging it needs the box ↔ torus mixed-`L²`
  identification; concretely it is supplied by `Nonlinear.Witness.liftL2Transport_of_isBoxLift`
  (`0 < d`, `P = 2π`), which is what a concrete `L2SkewBridgeData` uses.
- `ZPeriodicLift` is still a gate here, and is derived on the `Gevrey/Nonlinear` side
  (`Nonlinear.Witness.zPeriodicLift_dtLift`).
