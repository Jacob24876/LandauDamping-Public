---
module_path: LandauDamping/Gevrey/BootstrapQuantities.lean
import_path: LandauDamping.Gevrey.BootstrapQuantities
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p01-bootstrap-norms
alignment:
  - label: def:P01-quantities
    declaration: Ener_eps
    status: partial
    divergence: the paper's summand is the L²_{z,v} operator norm
      ‖B(t,∇)(v^α f_ε(t))‖, while the Lean defines it to be the coefficient-side
      weighted-square functional √𝓜(W^B_t, ·) (Option A, c_mix = 1); the two agree
      only via the mixed-Fourier L² isometry, which is not invoked here. The
      coefficient family is also an abstract input rather than built from f_ε.
  - label: def:P01-quantities
    declaration: Rho_eps
    status: partial
    divergence: >-
      the one remaining divergence is that the density coefficients are an abstract
      input `rhohat` rather than a moment of ρ_ε. The ⟨t⟩^{2b} weight, the ℓ²_k sum
      over the punctured lattice, the L²_t structure and the A-symbol factor are
      verbatim; P01 writes this quantity coefficient-side itself, so there is no
      operator norm to reinterpret and no isometry standing between the paper and the
      Lean, and D-5 does not reach this declaration. **This row was rewritten from
      scratch on 2026-08-15 (P14 repair R2), and the text it replaced is not merely
      reworded but withdrawn.** The old text claimed the abstract input was the ONLY
      divergence while the Lean's ℓ²_k sum silently ran over all of ℤ^d, where the
      packet's ℓ²_k is its punctured kstar. That second divergence went unrecorded here
      and was carried instead by four downstream pages. The definition has now been
      re-indexed to `{k : LatticeVec d // k ≠ 0}`, so the claim is true because the Lean
      was corrected toward the source, not because the mismatch stopped mattering.
      Register entry LBL-P07-F4.
  - label: def:P01-quantities
    declaration: Diss_eps
    status: partial
    divergence: same Option-A surrogate reading, with the extra ⟨∇⟩^{s/2} realized
      as the exponent shift σ + s/2 + 1; the paper records this quantity as used by
      no P01 conclusion, and nothing downstream consumes it here either.
  - label: def:P01-quantities
    declaration: dissIntegrand_nonneg
    status: proved
    divergence: the definition's closing sentence, "the integrand of Diss_ε² is
      nonnegative by lem:P01-lambda-monotone", carried as its own declaration.
  - label: def:P01-multipliers
    declaration: streamSymbolA
    status: proved
    divergence: the streaming-evaluated clause of the multiplier definition, in which
      the velocity frequency is specialized to η = kt; the Lean carries only the
      symbol factor A(t,k,kt), with the ρ̂(t,k) factor of the paper's Aρ(t,k) applied
      at the use site inside Rho_eps.
tags:
  - bootstrap-quantities
  - gevrey
  - option-a
  - coefficient-side
  - weighted-coeff-square
  - sobolev-gevrey-weight
  - multi-index
  - landau-damping
---

# Coefficient-side bootstrap quantities (D3, Option A)

The concrete D3 layer of the P01 packet: surrogate operator norms for the Gevrey symbols
`A(t,∇)`, `B(t,∇)`, and the three bootstrap functionals `Ener_ε`, `Rho_ε`, `Diss_ε` built from
them.

## The Option A convention is the module's whole fidelity story

*Two claims in this section were corrected on 2026-08-02, after resolving them against the
source. Both had been repeated verbatim into the Lean docstring and the Debt register.*

`Ener_ε` and `Diss_ε` are, in P01, `L²_{z,v}` norms of `B(t,∇)` applied to velocity moments of
`f_ε`. Option A instead *defines* the squared operator norm to be the coefficient-side
weighted-square functional at `c_mix = 1`:

    ‖B(t,∇) g‖_{L²}² := 𝓜(W^B_t, a)

The `c_mix = 1` is justified by the repository's mixed-Fourier `L²` norm-preservation — an
isometry the Lean here does **not** invoke. So the `Ener_ε` and `Diss_ε` rows are `partial`,
and the module status is `partial`, for that reason.

**Correction 1 — this does *not* reach `Rho_ε`.** P01 defines the density quantity
coefficient-side itself (`‖⟨t⟩^b A ρ_ε‖_{L²_t(0,T; ℓ²_k)}`, written out as an explicit
`∫ Σ_k` in `def:P01-quantities`). There is no operator norm there to reinterpret. That row's
`partial` stands only on the abstract-input divergence, and its `divergence:` has been rewritten
accordingly. The Debt register's D-5, which claimed "every `def:P01-quantities` row rests on this
hook", is narrowed to two of the three.

**Correction 2 — "the packet forbids Option B" is not resolvable.** This page, the Lean
docstring and the staging plan all asserted that building the operator is forbidden by the
packet. Resolving that citation on 2026-08-02: `P01_bootstrap_norms_and_parameters_pedantic.tex`
contains no occurrence of "Option A", "Option B", `c_mix`, "unbounded", "surrogate", or any
prohibition; the only `IntakeTex` file mentioning Option A/B is `P06pre_a`, a different packet
about the Schur test; and the Stage-4 blueprint that would have made the decision does not use
the vocabulary either. It may record a human decision taken outside any tracked artefact — but
as written it was an unsourced citation, and it is the reason the operator route was never
costed. **What P01 does say**, in `ass:P01-small`, is the opposite of a prohibition:

> Here `e^{λ₁⟨∇⟩^{s*}}⟨∇⟩^{σ+b+5}` **is the Fourier multiplier with positive symbol**
> `e^{λ₁⟨k,η⟩^{s*}}⟨k,η⟩^{σ+b+5}`.

So P01 defines `B(t,∇)` *by its symbol*. The coefficient-side functional is therefore much
closer to the paper's own definition than "surrogate" suggests, and closing D-5 needs no
unbounded-operator domain theory — only the multiplier defined as an inverse transform, plus
weighted Plancherel. Both ingredients exist: `FieldTrace.parseval_mixed` (proved here,
unconditional, constant 1) and `AnalysisBase`'s `weightedCoeffSq_eq_eLpNorm_sq`. That is the
same construction as `DEC-7`.

The second, smaller distance is that `fcoeff` and `rhohat` are **abstract inputs**: the `f_ε`
and `ρ_ε` function spaces stay implicit (`Q-HUMAN-1` / `OPQ-M009-3` / `Q-HUMAN-2`), `v^α` is
absorbed into `fcoeff`, and no moment map is invented. That keeps the D3 layer honest about what
it has not built.

## The `ℓ²_k` index set: re-indexed to the punctured lattice, 2026-08-15 (P14 repair R2)

**What `Rho_eps` used to be.** Until 2026-08-15 its `tsum` ranged over all of `LatticeVec d`:

    Real.sqrt (∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (jbr t ^ (2 * P.b))
      * ∑' k : LatticeVec d, ENNReal.ofReal (streamSymbolA P t k ^ 2 * ‖rhohat t k‖ ^ 2)
      ∂volume).toReal

It now sums over `{k : LatticeVec d // k ≠ 0}` and the summand reads `k.1`. This is a
**correction toward the source, not a weakening**: `def:P01-quantities`' `ℓ²_k` is the packet's
own `kstar = ℤ^d \ {0}`, and the all-modes reading was this repository's choice. The evidence is
entirely on the punctured side — P10's `def:P10-Nb` (`Volterra.Resolvent.Nb`) is punctured,
`ass:P10-resolvent` and `ResDecay` are stated only at `k ≠ 0`, `Kern(t,0) = 0`,
`FieldTrace.fieldCoeff` vanishes at the zero mode, and `Volterra/Resolvent/Functional.lean`
already recorded that its all-modes `NbAll` "exists only so that `Nb_eq_Rho_eps` can be stated".

**Why it had to change rather than stay recorded as a divergence.** For P07 and P08 the larger
index set sat on the *right*-hand side of every estimate, so the divergence was a fortiori in the
repository's favour. P10's `cor:P10-reduction` bounds the density functional from *above*, and
P14 needs that bound at `Rho_eps`; `Nb ≤ NbAll` runs the wrong way, so no `partial` row could
repair it. Register entry `_formalization/deferrals.yaml#LBL-P07-F4`, whose own title asked for
exactly this fix.

**Nothing is lost.** The old all-modes quantity is `Volterra.Resolvent.NbAll`, and
`LandauDamping.zeroModeRho`, `Rho_epsAll_le_Rho_eps_add_zeroMode` and `zeroModeRho_le` (in
`Volterra/Resolvent/Reduction.lean`) record exactly what the zero mode contributed. `Rho_eps_zero`
and `Rho_eps_nonneg` were unaffected, as measured: one is about the empty *time* interval, the
other is a `Real.sqrt`.

## Main definitions

- `gevreyNormA` — the `A`-side surrogate `√(𝓜(W^A_t, a))` with
  `W^A_t = sobolevGevreyWeight P.sigma (lam P t) P.s`.
- `gevreyNormB` — the `B`-side surrogate at exponent `P.sigma + 1`. That `+1` is the
  `⟨k,η⟩·⟨k,η⟩^σ` row of the carrier, i.e. exactly what makes the weight match `symbolB`.
- `Ener_eps` — the energy quantity: `sSup` over `t ∈ [0,T]` of the multi-index sum of
  `B`-surrogate norms. The real `sSup` convention gives `0` on an empty image, so `T < 0` needs
  no separate treatment.
- `streamSymbolA` — the **streaming** symbol `A(t; k, k·t)`, the symbol evaluated *on the
  free-transport line*. Genuinely distinct from `gevreyNormA`, which integrates the square over
  all `η`.
- `Rho_eps` — the density quantity: an `ℝ≥0∞` `lintegral` over the **half-open** `Set.Ioc 0 T`
  of `⟨t⟩^{2b}` times the `ℓ²_k` sum of `A(t;k,k·t)²‖ρ̂_ε‖²`, then `toReal` and `√`. The `ℓ²_k`
  sum runs over the **punctured** lattice `{k : LatticeVec d // k ≠ 0}` (see the re-index note
  below); until 2026-08-15 it ran over all of `ℤ^d`.
- `dissIntegrand` — the dissipation integrand `(-λ̇(t))` times the multi-index sum of squared
  `⟨∇⟩^{s/2}B`-surrogate norms, the half-derivative realized as the exponent
  `P.sigma + P.s / 2 + 1`.
- `Diss_eps` — the dissipation quantity, same `ℝ≥0∞`-then-`toReal`-then-`√` convention as
  `Rho_eps`. **Consumed by no P01 conclusion**, in the paper or here.

## Main theorems

- `gevreyNormA_def` — the `rfl` display.
- `gevreyNormB_def` — the `rfl` display.
- `gevreyNormA_nonneg` — unconditional, a `Real.sqrt`.
- `gevreyNormB_nonneg` — unconditional.
- `Ener_eps_nonneg` — every image value is a finite sum of nonnegative surrogate norms, so
  `Real.sSup_nonneg` covers the bounded-above and empty cases together, with no boundedness
  hypothesis.
- `streamSymbolA_pos` — `0 < A(t;k,k·t)`, from `symbolA_pos`, which holds at all real parameters.
- `streamSymbolA_zero` — `A(t;0,0) = e^{λ(t)}`: at the zero mode the on-line bracket is
  `⟨0,0⟩ = 1`, so the polynomial factor `⟨k,kt⟩^σ` is `1` and only the Gevrey exponential
  survives. Unconditional. Added 2026-08-15 for `zeroModeRho_le`, which needs the exact value
  of the discarded mode's symbol.
- `Rho_eps_nonneg` — unconditional.
- `dissIntegrand_nonneg` — for `t ≥ 0`. **`0 ≤ t` is the only hypothesis and it is essential**:
  it is what `deriv_lam_nonpos` needs, the Gevrey radius not being monotone off the forward
  half-line.
- `Diss_eps_nonneg` — unconditional.
- `Diss_eps_zero` — `Diss_ε(0) = 0`, the domain `Set.Ioc 0 0` being empty.

## Mathematical role

This is the layer in which "the solution stays small" becomes a statement about two real
numbers. `Ener_ε` and `Rho_ε` are the pair that `prop:P01-closure-target`'s abstract bootstrap
closure is instantiated at — and that closure is already in `AnalysisBase` as
`Continuation.bootstrap_closure`, so this module supplies the concrete quantities for an argument
that is otherwise complete.

## Downstream users

`Gevrey/InitialBounds.lean`, which bounds both quantities at `t = 0`.

## Compatibility notes

- Imports `LandauDamping.Gevrey.{Radius, Symbols}` (for `lam`, `deriv_lam_nonpos`, `symbolA`),
  `LandauDamping.Base.MultiIndex`, and the base's
  `Cylinder.{Multiplier.Weight, Weighted.CoeffSq}`.
- **`GevreyWeightedCarrier` is not migrated, and its aliases are not reintroduced.** The source
  imported that 503-line, 33-declaration module; its entire used surface here was three one-line
  aliases over `sgWeight` = the base's `sobolevGevreyWeight`
  (`gevreyWeightA = sgWeight σ`, `gevreyWeightB = sgWeight (σ+1)`,
  `gevreyWeightSharp = sgWeight (σ+b+5)`). Rather than re-declare them, every use site spells
  `sobolevGevreyWeight` with its exponent explicit. Three redundant names disappear and — the
  actual reason — **every exponent is now visible at its use site**, which is where the
  `rfl`/`le_of_eq` traps live. The source's own remark that
  `gevreyWeightB (σ + s/2) = sgWeight (σ + s/2 + 1)` is precisely the arithmetic that was hidden
  behind an alias and is now inspectable.
- **`weightedMixedCoeffSquare` → `CylinderFourier.weightedCoeffSq` is a type seam, not a
  rename.** The base keeps weights **curried** (`MixedWeight d n`, so `sobolevGevreyWeight σ lam s`
  *is* a weight with no adapter) but coefficient fields **uncurried**, over
  `CoeffIndex d n = (Fin d → ℤ) × EuclideanSpace ℝ (Fin n)` — that product being the measure
  space its `lintegral`/`Lp` theory runs on. So the coefficient arguments here are
  `CoeffIndex d d → ℂ` where the source had the curried `MixedCoeff d d`. The functional is the
  same `∑ₖ ∫ W(k,η)²|a(k,η)|² dη`; the pair is packed rather than applied in two steps. *The
  Stage-4 blueprint listed `weightedMixedCoeffSquare` as base-covered; that came from grepping
  the string. Corrected in the blueprint.*
- **Velocity-frequency re-typing** as throughout: `X d` is `EuclideanSpace ℝ (Fin d)` and
  `latticeVecToX` is `latticeToEuclidean`, so `streamSymbolA` evaluates at
  `t • latticeToEuclidean k`.
- **`FieldTrace.multiIndexLeDeg` → `MultiIndex.multiIndexLeDeg`**, from
  `LandauDamping/Base/MultiIndex.lean`. Faithfulness of the `⌊·⌋₊` is the source's own argument:
  `P.m > d/2 ≥ 0`, so `∑αᵢ ≤ P.m ↔ ∑αᵢ ≤ ⌊P.m⌋₊` for a natural `∑αᵢ`.
- **No rows for `gevreyNormA`/`gevreyNormB`.** The surrogate norms are the Option-A machinery
  through which `def:P01-quantities` is read, not separately displayed objects in it; recording
  them again would repeat the same divergence twice more without adding fidelity information.
- **`streamSymbolA` does have a label, contrary to this page's first draft.** It is the
  **streaming-evaluated** clause of `def:P01-multipliers` — "define the streaming-evaluated
  multipliers, in which the velocity frequency is specialized to `η = kt`". The first version of
  this page asserted the paper writes `Aρ(t,k)` only inline and claimed no label existed; that was
  wrong, and was caught while cleaning up the Stage-2 pages' `label:` fields. The row is now
  recorded, with the caveat that the Lean's `streamSymbolA` is the symbol factor alone — the
  paper's `Aρ(t,k)` also carries `ρ̂(t,k)`, which `Rho_eps` applies at the use site.
- **Two P01 labels that belong to Stage 2's pages, now claimed there.**
  `lem:P01-lambda-monotone` is `Gevrey/Radius.lean`'s Gevrey-radius monotonicity block (all nine
  declarations, it being a genuinely multi-clause lemma), consumed here by `dissIntegrand_nonneg`;
  `lem:P01-symbol-domination` is `Gevrey/Symbols.lean`'s `symbolB_zero_le`, consumed by
  `InitialBounds`. Both were unclaimed while those pages carried work-order tags (`D1`, `MR2`,
  `M006(i)`, `M007 eq:A-prodA`) in their `label:` fields, which the Stage-3 blueprint's own rule
  forbids. **Fixed as part of this stage** — see the Stage-4 blueprint's cleanup note.
- **Verbatim port** of `PDE/Asymptotics/LandauDamping/BootstrapQuantities.lean` at TestProject
  tag `phase4-reference`. All 17 declarations carried over under their own names, in source
  order; statements verbatim modulo the re-typings above.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **The `c_mix = 1` identification is unproved**, and it is what every `partial` row on this page
  turns on. Closing it means invoking the mixed-Fourier `L²` isometry to show the coefficient-side
  functional really is the operator norm the paper writes. Until then the D3 quantities are
  surrogates by definition rather than by theorem.
- **`fcoeff`/`rhohat` remain abstract** — no moment map, and no `f_ε` function space. That is the
  deliberate `Q-HUMAN-1` firewall, not an oversight, but it does mean nothing here is connected to
  a solution yet.
- `Diss_ε` is consumed by nothing, in the paper or here.
