---
module_path: LandauDamping/RegularizedVP/EnergyEstimates.lean
import_path: LandauDamping.RegularizedVP.EnergyEstimates
namespace: RegularizedVP
dependency_layer: Kinetic
status: partial
source: p00b-xast-continuation
alignment:
  - label: prop:P00B-L2-bound
    declaration: regularizedVP_L2_gronwall_of_solution
    status: partial
    divergence: >
      Conditional on the assumed bundle `E` and on the skew bridge
      `L2SkewBridgeData`, whose two intertwining equations and four inherited L8
      gates are not discharged. The paper's stepping-stone
      `eq:P00B-L2-differential` is bypassed rather than proved -- see the
      *not-formalized* row for it. The regularity bookkeeping the migration source
      threads as `hGderiv` is **not** assumed here: `physRep_hasDerivAt` proves it
      from linearity and boundedness of the recovery.
  - label: eq:P00B-L2-gronwall
    declaration: regularizedVP_L2_gronwall_of_solution
    status: partial
    divergence: >
      The displayed Grönwall bound `sup_{[0,T']} ‖f‖_{L²} ≤ exp(C·T')‖f(0)‖_{L²}`,
      with the same bundle and skew-bridge gating. The constant is explicit,
      `C = gronwallConst E = C^P C^F ‖∇_v f⁰‖`, where the paper asserts only a finite
      `C_{ε,T,f⁰}`; that is a strengthening. Stated as `∃ C ≥ 0, ∀ t ∈ [0,T'], …`,
      the project's uniform-by-type shape.
  - label: eq:P00B-L2-differential
    status: not-formalized
    divergence: >
      The paper's right-Dini inequality `d/dt ‖f(t)‖_{L²} ≤ C ‖f(t)‖_{L²}` on the
      norm itself is deliberately **not** formalized. Its only role in P00B is to be
      fed to Grönwall, and the paper's own proof has to treat the zeros of
      `t ↦ ‖f(t)‖_{L²}` separately to obtain it. The Lean instead bounds the right
      derivative of the *squared* norm by `2C‖f‖²` and applies the one-sided scalar
      Grönwall there, so the zero-set case distinction never arises and
      `eq:P00B-L2-gronwall` -- the only consumer -- is reached directly. Registered as
      `LBL-l2-differential` (`standing`) so a later label sweep reads this as settled
      rather than missing.
  - label: lem:P00B-Xast-energy-identity
    status: not-formalized
    divergence: >
      **L4**, `½ d/dt ‖f(t)‖²_{X_*} = Re ⟨f(t), ∂ₜf(t)⟩_{X_*}` for a `C¹` curve. Not
      formalized *in this repo*, and not needed: it is supplied verbatim by
      `AnalysisBase`'s `AbstractODE.normSq_hasDerivAt`, which holds on any real or
      complex inner-product space and is the same declaration the migration source
      used (the recon measured the two `AbstractODE` modules byte-identical across
      the repos). Re-pointed rather than re-proved, so no Stage-7 declaration states
      it and there is nothing to cite. Added at the stage close, when a label sweep
      against the packet found L4 the one result of L1--L12 with no row at all. The
      companion display `eq:P00B-Xast-energy-identity` is the same statement and is
      likewise not separately formed.
  - label: prop:P00B-Xast-differential
    declaration: regularizedVP_Xast_diffineq
    status: partial
    divergence: >
      Conditional on the assumed bundle `E`. The right-Dini derivative is expressed
      in Mathlib's precise slope form, `∀ c above the bound, ∃ᶠ z in 𝓝[>] t,
      (z−t)⁻¹(‖f z‖ − ‖f t‖) < c`, rather than as a derivative of `t ↦ ‖f t‖`; that
      is what the scalar Grönwall lemma consumes and it avoids asserting
      differentiability of the norm. No skew cancellation is used or needed here.
  - label: eq:P00B-Xast-differential
    declaration: regularizedVP_Xast_diffineq
    status: partial
    divergence: >
      The bilinear display, same gating and same slope form as the proposition row.
      The constant is explicit, `xastNLConst E = C^P C^F (‖∇_v f⁰‖ + (C^S)²)`.
  - label: eq:P00B-Xast-linear-ode
    declaration: regularizedVP_Xast_diffineq_linear_of_solution
    status: partial
    divergence: >
      Conditional on the assumed bundle `E` and the skew bridge. The `L²` ceiling is
      **not** assumed: the paper introduces this display by "inserting the
      finite-interval `L²` bound `eq:P00B-L2-gronwall`", and that is exactly what
      this declaration does, taking
      `Kceil = exp(gronwallConst E · T')·‖physRep (f 0)‖` from L9 in this same
      module. The gated variant `regularizedVP_Xast_diffineq_linear`, which assumes
      the ceiling, is kept as the transcription of the migration source's statement
      but is *weaker than the paper*; this row is claimed on the discharged version
      because that is the one faithful to the "in particular".
tags:
  - regularized-vp
  - energy-estimate
  - gronwall
  - dini-derivative
  - skew-cancellation
  - hypothesis-discharge
  - landau-damping
---

# L9 / L10 — the `L²` Grönwall bound and the `X_*` differential inequality

`prop:P00B-L2-bound` and `prop:P00B-Xast-differential`. Second half of Stage 7 slice 5,
and the module where **both** hypotheses that sign-off decision `Q1-C` traded for are
discharged.

## Main definitions

- `L2SkewBridgeData` — the carrier-aligned **bridge** from L8 to L9: the smooth
  `z`-periodic lift, the divergence-free real field, the descent map, the four inherited L8
  gates, and the two intertwining equations `hf_rep` and `hL2_eq` that relate the abstract
  lift to the bundle's `S_ε` and `physRep`. **Carries the period `P` as a parameter as of `P16b`
  item 34**; the three period-carrying gates (`hu_per`, `hIBP`, `htransport`) are stated at that
  same `P`. It was hardcoded at `P = 1` — the unit-cell convention this layer was ported at —
  while the underlying `SkewCancellation.lean` has been `P`-parameterized since
  `MATH-P08-drift-period-cover`. That mismatch made the structure **unsatisfiable at any
  `z`-nonconstant lift arising in this development**: decision `D4` pins the character
  normalization, so every lift factoring through `Internal.TorusBox.boxToTorus` is `2π`-periodic
  (`Nonlinear.Witness.zPeriodicLift_dtLift`) and the transport gate the concrete descent supplies
  (`Nonlinear.Witness.liftL2Transport_of_isBoxLift`) lands at `P = 2π`, and a continuous lift
  periodic in both `1` and `2π` is constant in `z`. The parameter is inert in every proof; the
  consuming theorems take it implicitly, inferred from the bridge family.
- `gronwallConst` — `C^P C^F ‖∇_v f⁰‖`, the Cauchy–Schwarz constant for the `L₁` term.
- `xastNLConst` — `C^P C^F (‖∇_v f⁰‖ + (C^S)²)`, the unrestricted `X_*` bound constant.

## Main theorems

- `physRep_hasDerivAt` — **the `hGderiv` discharge.** If `f` solves the ODE at `t` then
  `τ ↦ physRep (f τ)` is differentiable with derivative
  `physRep L₁ + physRep L₂`. Three steps and no analysis:
  `HasFDerivAt.restrictScalars ℝ`, `comp_hasDerivAt`, `map_add`.
- `skew_re_zero` — the physical real part of the transport term vanishes, invoking L8
  through the bridge.
- `gronwallConst_nonneg`, `xastNLConst_nonneg` — nonnegativity of both constants.
- `physRep_L1_norm_le` — `‖physRep L₁‖ ≤ gronwallConst E · ‖physRep g‖`, from base
  domination, A4 and A1.
- `regularizedVP_L2_gronwall` — **L9** as the source states it, with `hGderiv` as a
  hypothesis.
- `regularizedVP_L2_gronwall_of_solution` — **L9 with `hGderiv` discharged.** The version
  later slices should consume.
- `NLeps_Xast_norm_le` — the unrestricted `X_*` bound
  `‖NL_ε(t,g)‖ ≤ xastNLConst E (1+‖g‖_{L²})(1+‖g‖_{X_*})`.
- `regularizedVP_Xast_diffineq` — **L10 bilinear** (`eq:P00B-Xast-differential`).
- `regularizedVP_Xast_diffineq_linear` — **L10 linearized** as the source states it, with
  the `L²` ceiling as a hypothesis.
- `regularizedVP_Xast_diffineq_linear_of_solution` — **L10 linearized with `hL2ceil`
  discharged**, the ceiling taken from L9.
- `L1_arith`, `NL_arith` — `private` plain-real arithmetic backbones. They exist so that the
  chaining and `nlinarith` steps run on bare reals rather than on `Lp`-instance norms of
  `Xast`/`H_phys` elements, which is what keeps the elaboration cost bounded. Carried over
  from the source unchanged; no mathematical content beyond real arithmetic.

## Mathematical role

The a-priori estimates the continuation argument runs on. L9 keeps the physical energy
under control; L10 turns that into a Grönwall-closable inequality for the *carrier* norm,
which slice 6 combines with the continuation criterion to get globality.

## What Q1-C bought, and where it was paid

Sign-off decision `Q1-C` replaced the source's concrete `physicalOf` with a bundled
continuous linear map `physRep`, at the cost of making `lem:P00B-base-domination` `partial`.
Both returns land here.

**`hGderiv`.** The source threads "the physical state is differentiable into `L²` with
derivative the physical image of the two field pieces" as an explicit typed hypothesis, and
its own docstring flags it as a seam it does not derive. It is not analysis at all — it is
the statement that a linear bounded map composed with a differentiable curve is
differentiable. The source cannot *state* that about its `physicalOf`, because an unbundled
function has no linearity to appeal to. With `physRep : Xast d M →L[ℂ] H_phys d` it is
`physRep_hasDerivAt`, three lines.

Getting there needed one thing slice 1 had not provided: reading a `ℂ`-CLM as an
`ℝ`-Fréchet derivative goes through `ContinuousLinearMap.restrictScalars ℝ`, which needs
`LinearMap.CompatibleSMul`, which needs `IsScalarTower ℝ ℂ` on **both** carriers. Mathlib
has that for neither `Lp` nor a general `ℂ`-normed space, so `instIsScalarTowerXast` and
`instIsScalarTowerHphys` were added (proved, not forwarded — the tower law is `rfl` through
`IsScalarTower.of_algebraMap_smul`, since `NormedSpace.complexToReal` defines `r • x` as
`algebraMap ℝ ℂ r • x`). That gap was invisible until this discharge asked for it.

**`hL2ceil`.** Not a bonus but a *faithfulness requirement*. The paper introduces
`eq:P00B-Xast-linear-ode` with the words "inserting the finite-interval `L²` bound
`eq:P00B-L2-gronwall`, there is a finite constant `C_{ε,T,f⁰,f(0)}` with …" — so in the
paper the ceiling is supplied by L9, not assumed. The migration source's Lean assumes it,
which makes that statement *weaker than the paper*.
`regularizedVP_Xast_diffineq_linear_of_solution` restores the paper's reading, with
`Kceil = exp(gronwallConst E · T')·‖physRep (f 0)‖`. Both variants are kept: the gated one
transcribes the source, the discharged one matches the paper, and the `alignment:` row is
claimed on the latter.

So the `Q1-C` trade is fully paid: one label assumed (L1, until Stage 7.5), two seams
removed, one of them a fidelity gap rather than a convenience.

## What remains gated

`L2SkewBridgeData`. Its `hf_rep`/`hL2_eq` intertwining equations relate the abstract lift
to the bundle's operators, and it carries L8's four gates. That is the honest remaining
seam of L9, and it is not touched.

As of `P16b` two of those four gates are no longer *necessarily* gates, and that is recorded
rather than acted on here. `RegularizedVP.shiftedDivIBP_of_integrable`
(`Concrete/IBP.lean`) derives `hIBP` from smoothness, periodicity and two integrability
conditions per direction, and in doing so shows that **the `v`-direction boundary flux needs no
decay hypothesis at all** — Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` at
`g ≡ 1` gives `∫ ∂_j G = 0` from integrability alone. So `hdecay` (`VDecayFlux`) is retired as a
*necessary* input for that half. The structure keeps both fields: they are part of L8's stated
surface, and `l2_skew_cancellation` stays general (see the `SkewCancellation` page).

## Why the squared-norm route

The paper's proof obtains `eq:P00B-L2-differential` for `‖f‖_{L²}` itself and has to
handle the zeros of `t ↦ ‖f(t)‖_{L²}` separately ("at zeros of ... the right Dini
derivative is ≤ C·0 by the same quadratic bound"). The Lean never forms the derivative of
the norm: it bounds the right derivative of `‖·‖²` by `2C‖·‖²`, runs the one-sided scalar
Grönwall there, and takes square roots. The zero-set distinction simply does not arise.
That is why `eq:P00B-L2-differential` is recorded `not-formalized` — it is a stepping stone
the Lean routes around, not a gap in the conclusion. L10 does the analogous thing with
`HasDerivWithinAt.liminf_right_slope_norm_le`, which bounds the Dini *slope* directly and
so needs no energy identity at all.

## Downstream users

`GlobalExistence.lean` and the capstone (slice 6) consume
`regularizedVP_Xast_diffineq_linear_of_solution` and the `L²` bound.

## Compatibility notes

- Imports `AnalysisBase.FunctionalAnalysis.AbstractODE.HilbertEnergyIdentity` (for
  `normSq_hasDerivAt` — byte-identical to the source's own copy),
  `LandauDamping.RegularizedVP.LocalLipschitz` and `.SkewCancellation`. The source's
  explicit `Mathlib.Analysis.ODE.Gronwall` import is redundant here.
- **Verbatim port** of `PDE/Kinetic/RegularizedVP/EnergyEstimates.lean` at TestProject tag
  `phase4-reference` (`d806e17`), Mathlib `5e932f97dd` (v4.29.1), modulo the `physRep`
  substitution. `physicalOf_L1_norm_le` is renamed `physRep_L1_norm_le` to match; the two
  private arithmetic backbones (`L1_arith`, `NL_arith`), which keep the chaining tactics off
  the heavy `Lp` atoms, are unchanged.
- **Three declarations are new**, not in the source: `physRep_hasDerivAt`,
  `regularizedVP_L2_gronwall_of_solution`,
  `regularizedVP_Xast_diffineq_linear_of_solution`.
- **`maxHeartbeats` scoping.** The source raises it to 1200000 for the whole file; this
  repo's linter requires per-declaration scoping, and on measuring, only
  `regularizedVP_L2_gronwall` needs the raise — the default 200000 suffices for every other
  declaration in the module, including the two new discharges.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `eq:P00B-L2-differential` is `not-formalized` by decision, registered as
  `LBL-l2-differential` (`standing`).
- All other rows stay `partial` while the bundle and the skew bridge are assumed.
