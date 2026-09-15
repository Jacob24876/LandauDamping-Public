---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/DensityTraceBound.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.DensityTraceBound
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
alignment:
  - label: eq:P00A-fiber-Wq2
    status: not-formalized
    divergence: SUPERSEDED, not merely absent - the schema has no "superseded" status, and
      the distinction that matters is that this row once had a Lean declaration,
      regularized_fiber_Wq2_bound, and lost it on purpose in the P11 slice-3 repair. There is
      no route to a bound on the fibre's eta-Sobolev norm that does not first identify the
      derivatives of the fibre, which after the repair means differentiating under the
      integral against an L2 datum - the Gaussian-domination convolution calculus that the
      slice-3 gate priced at 400 to 600 lines and declined. Its only consumer was
      densityTrace_bound, which no longer needs it. This row is the single fidelity anchor for
      the whole retired sub-chain, seven declarations across four modules, so the dispositions
      are recorded here. TWO of them were outright FALSE for the repaired Jeps, by
      counterexample rather than proof gap - FiberBounds.integrable_iteratedCoordDerivX_JepsX
      and FiberBounds.regularized_fiber_S3RegX drew their L1 conclusion from L1 * L1 to L1 with
      integrable_SepsX as the second factor, and for d at least 1 with a k nonnegative in L2 but
      not in L1, Tonelli gives the convolution's integral as the product of the two integrals,
      hence infinite, already at multi-index zero. The other five are not false, only
      unreachable and consumerless: ConvSmoothness.Jeps_comp_xToEuclidean_eq_convKernel,
      ConvSmoothness.contDiff_Jeps, ConvSmoothness.iteratedCoordDerivX_Jeps,
      FiberBounds.iteratedCoordDerivX_JepsX_eq_youngConv,
      FiberBounds.memLp_iteratedCoordDerivX_JepsX,
      FiberBounds.eLpNorm_iteratedCoordDerivX_JepsX_le,
      Wq2Aggregate.eLpNorm_iteratedCoordDerivX_JepsX_toReal_le and
      Wq2Aggregate.etaSobolevNorm_Jeps_le all ran through contDiff_convKernel, whose hypothesis
      is Integrable S. Retained for the record: the retired
      statement's polynomial factor was (1 + latticeNorm k), the square root of the packet's
      display disappearing because latticeNorm is already a norm, and its Gaussian rate was
      the explicit c = 1/2, that halving being exactly the price of the polynomial factor.
  - label: cor:P00A-density-trace-bound
    declaration: densityTrace_bound
    status: proved
    divergence: same two points as the fiber bound above — the polynomial factor is
      (1 + latticeNorm k) with no square root, and the rate is the explicit c = 1/2.
      The hypothesis t in [0,T] is carried but genuinely unused (named _ht) and T does
      not appear in the constant, because the right-hand side is t-independent; the
      source flags this as uniform_in_time. Hypotheses also include the M008.a data
      bundle, adding fibre measurability to the packet's bare "h in L2". RE-PROVED in the
      P11 slice-3 repair, statement verbatim, witnesses different: the chain is now
      Cauchy-Schwarz alone, with no Sobolev embedding and no S3Reg bundle. The two decorative
      factors are paid for on the support of the cutoff, where the mode satisfies
      latticeNorm k at most 1/eps, and off that support the trace vanishes outright. The
      witnesses are (8 pi eps^2)^{-d/4} times (1 + 1/eps)^q times exp(1/2), and c = 1/2. The
      threshold d < 2q is now unused by the proof and is named _hq; it is kept in the
      signature because every consumer supplies it and the statement is quoted verbatim.
  - label: eq:P00A-density-trace-bound
    declaration: densityTrace_bound
    status: proved
    divergence: the displayed inequality of the corollary above; one label, one
      declaration, and the two rows differ only in which of the packet's two labels
      they cite. Same divergences apply.
tags:
  - field-trace
  - density-trace
  - sobolev-embedding
  - gaussian-decay
  - lattice-norm
  - d1-quarantine
  - landau-damping
---

# The two-factor fibre bound and the pointwise density-trace bound

P00A's `M008.h` and `M009`. Six declarations, arriving with Phase 4 Stage 5 slice 6c, and
**closing the `M008`/`M009` chain** with two labelled deliverables.

## Main definitions

- `Cabs` — the absorption constant `e^{q²/(2ε²)}`. Explicit, finite, positive.

## Main theorems

- `one_add_pow_le_exp_quadratic` — **a Gaussian dominates a polynomial**:
  `(1+r)^q ≤ e^{q²/(4b)}·e^{b r²}` for `b > 0`, `r ≥ 0`. From `1 + r ≤ e^r` raised to the `q`-th
  power, plus `q·r ≤ q²/(4b) + b r²`, which is the perfect square `(2br − q)²/(4b) ≥ 0`.
  **Mentions no Landau-damping object** — logged in the promotion ledger.
- `Cabs_pos` — positivity.
- `exp_neg_latticeNormSq_le` — **the absorption step**:
  `e^{-ε²|k|²} ≤ Cabs ε q · (1+|k|)^{-q} · e^{-(ε²/2)|k|²}`. Note the rate on the right is `ε²/2`,
  not `ε²`.
- `densityTrace_bound` — **`cor:P00A-density-trace-bound` / `eq:P00A-density-trace-bound`.** The
  pointwise bound on `ρ̂_ε[h](t,k)`, with witnesses `(8πε²)^{-d/4}·(1+1/ε)^q·e^{1/2}` and
  `c = 1/2`.

(`regularized_fiber_Wq2_bound` — `eq:P00A-fiber-Wq2`, the two-factor `W^{q,2}` form — was
**retired by the P11 slice-3 repair**; see the front-matter row. `Cabs` and
`exp_neg_latticeNormSq_le` above are left in place and are now unused by this chain: they are
`Seps`-side facts and deleting them is a separate decision.)

## `M008.h`: the polynomial factor is *absorbed*, not proved

`M008.g` already gives the stronger single-Gaussian bound. The packet's `(1+|k|)^{-q}` factor comes
out of it by **halving the Gaussian exponent** — the polynomial factor is *paid for* with half the
rate.

So the two-factor form was **strictly weaker** than `etaSobolevNorm_Jeps_le`, and existed only
because it is the shape the packet states and the downstream field bounds cite. Both are retired
(P11 slice 3); the paragraph is kept because `Cabs` and `exp_neg_latticeNormSq_le` still stand
here and this is what they were for.

## `M009`: uniform in time, and that is free

`densityTrace ε a t k = Ĵ_ε h_k(k·t)` evaluates the fibre at a single point. `M007.g`'s embedding
is **pointwise** — which is precisely what slice 3's routing through Fourier inversion rather than
an `L^∞` estimate bought — so it applies at that point with no continuity-in-`t` argument, and
`‖J_ε a k‖_{W^{q,2}}` contains no `t`.

Hence the bound holds for **every real `t`**, and `t ∈ [0,T]` is carried only to match the shapes
the downstream pullback estimates use. It is genuinely unused (`_ht`), and `T` does not appear in
the constant. **The seventh unused source hypothesis in Phase 4, and the first that is unused *by
design*** — the source flags it `uniform_in_time` rather than having overlooked it.

## `√(latticeFreqSq k)` is `latticeNorm k`

The source writes the polynomial factor as `(1 + √(latticeFreqSq k))^{-q}`. Under the Stage-4
re-typing `latticeFreqSq k` is `latticeNorm k ^ 2`, and `latticeNorm` *is* a norm, so the square
root disappears: the factor is `(1 + latticeNorm k)^{-q}`. **A simplification of the statement, not
a change to it** — it removes a `Real.sqrt` that existed only because the source lacked a named
lattice norm. Two `have`s of the source's proof become trivial as a result, which is why this proof
is shorter than its source.

## What the `M008`/`M009` chain now delivers

With this module, every P00A label in the `M006`–`M009` range is `proved`:

| label | where |
|---|---|
| `eq:P00A-mixed-plancherel` | slice 2, `Plancherel` |
| `lem:P00A-continuous-fibers` (continuity clause) | slice 6a, `FiberBounds` |
| `eq:P00A-fiber-Wq2` (its quantitative clause) | **here** |
| `cor:P00A-density-trace-bound`, `eq:P00A-density-trace-bound` | **here** |

So `lem:P00A-continuous-fibers` is now closed in **both** clauses, across two modules — the split
recorded on the slice-6a page is resolved.

## Downstream users

`FieldBound` (slices 7–8): `densityTrace_bound` is the per-mode input to the lattice summation that
produces `field_WNinf_bound`. Its Gaussian factor is what makes that sum converge, and its
`(1+|k|)^{-q}` factor is what the source's summability lemma is stated against.

## Compatibility notes

- Imports `Mathlib` and the slice-6b `Wq2Aggregate` module.
- **Uses the `JepsX` pullback vocabulary** from slice 6a, and `M009` bridges to `densityTrace` on
  `EuclideanSpace` through `xToEuclidean_euclideanToX` — `densityTrace` evaluates at
  `t • latticeToEuclidean k ∈ E`, while the embedding wants a point of `X d`.
- **The constant inherits slice 6b's `c_d`-free `CepsHonest`**, so a reader comparing against the
  source will find one `(√c_d)⁻¹` fewer. It is `1` in this framework, not dropped.
- **`_hq` is now unused in `densityTrace_bound` too**, since the P11 slice-3 repair: the Sobolev
  embedding threshold `d < 2q` was the *embedding's* hypothesis, and there is no embedding in the
  chain any more. It is kept in the signature because the statement is quoted verbatim and every
  consumer supplies it.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 3013–3248 at
  TestProject tag `phase4-reference` (`d806e17`), modulo the `latticeNorm` simplification.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`one_add_pow_le_exp_quadratic` is a clean promotion candidate** — one-variable real analysis,
  no domain content. Added to the promotion ledger.
- **Not otherwise a promotion candidate**: the rest mentions `Jeps`/`densityTrace`.
