import LandauDamping.Base.FieldTrace.PullbackField.Bounds

/-!
# P00A field-trace infrastructure — the re-export shell

The **re-export shell** over `LandauDamping/Base/FieldTrace/`, closing Phase 4 Stage 5. One import
suffices: the layer's import graph has `PullbackField/Bounds` as its unique sink, and all
twenty-one modules are reachable from it — verified by reading every submodule's own `import` lines,
since this directory is *not* a linear chain (`FiberSobolev` fans out and rejoins).

It declares nothing, so by the convention in `CONTRIBUTING.md` ("Re-export shells") it carries **no
module page**, and this docstring is the layer-level record: the deliverables, the external surface,
the layout, and the two structural decisions that belong to the layer rather than to any one file.
Per-module fidelity lives on the twenty-one submodule pages.

Source of record: `p00a-field-trace-infra` (`IntakeTex/P00A_field_trace_infra.tex`) at TestProject
tag `phase4-tex-sources`; Lean reference `PDE/HarmonicAnalysis/FieldTrace/{Defs, FiberSobolev,
FieldBound, PullbackField}.lean` at tag `phase4-reference` (`d806e17`).

## What the layer delivers

Everything Stages 6–7 consume from P00A, in dependency order:

* `parseval_mixed` — the mixed Plancherel identity (`eq:P00A-mixed-plancherel`), which flipped
  Stage 4's `not-formalized` row to `proved`.
* `sobolev_sup_embedding` — `S3`, the Sobolev sup-embedding `‖g‖_∞ ≤ C_q ‖g‖_{W^{q,2}}` for
  `d < 2q`.
* `densityTrace_wellDefined` — `lem:P00A-continuous-fibers`, which **closed debt D-2**.
* `norm_Jeps_le`, `densityTrace_bound` — the mode-wise Cauchy-Schwarz fibre bound and the
  density-trace bound it feeds.
* `field_WNinf_bound` — `prop:P00A-field-WNinf-x`, the field's `W^{N,∞}_x` bound.
* `pullbackField_WNinf_bound` — `prop:P00A-main-pullback-field`, the phase-space
  `W^{N,∞}_{z,v}` bound on the free-transport pullback. **The packet's headline output.**
* `shiftedDiv_pullbackField_eq_zero` — the exact identity `𝒣_t · 𝓕_ε[h](t) = 0`.
* `pullbackField_lipschitz_diff` — the Lipschitz difference bound, with the same constant.

**The nineteen-symbol surface, checked at the close.** Stage 5's recon measured what Stage 6's
`RegularizedNonlinearFourier` and Stage 7's `SkewCancellation` / `RegularizedProfileGWP` actually
reference as **nineteen** symbols out of 287 declared: `Seps`, `sepsSymbol`(+`_nonneg`, `_le_one`,
`_factor`), `fieldCoeff`(+`_zero`), `field`(+`_apply`), `supSobolevNorm`, `phaseSupSobolevNorm`,
`pullbackField`, `shiftedDivergence`, `shiftedVelocityDeriv`(+`_def`), `mixedL2Norm`,
`field_WNinf_bound`, `pullbackField_WNinf_bound`, `shiftedDiv_pullbackField_eq_zero`. All nineteen
were looked up at the stage close as `def`/`theorem` **declarations**, not as strings, and all are
present — six in `Base/CoordSobolev.lean` and one in `Base/FieldTrace/Defs.lean`, so the check spans
the whole quarantine rather than this directory. It is the one stage-close check run against a
different artefact than the module pages, which are generated from the same parse as
`formalization_index.py coverage` and so cannot falsify each other.

**No estimate here is uniform in `ε`**, and that is intended: the packet's opening paragraph says
so explicitly. Every constant may depend on `ε, T, d`, finitely many Sobolev orders and the
potential constants.

## Module layout

Twenty-one modules under `LandauDamping/Base/FieldTrace/`, namespace `FieldTrace`. Not a linear
chain — `FiberSobolev` fans out and rejoins — so the arrows below are the real dependencies.

**Definitions.**

* `Defs` — the ε-regularizer chain remainder: `Seps`, `sepsSymbol`, `Jeps`, `densityTrace`,
  `fieldCoeff`, `MixedCoeffField`, `MixedCoeffL2`.
* `Field` — the pointwise Fourier synthesis `field` and its pullback `pullbackField`
  (`eq:P00A-pullback-field`).

**`FiberSobolev` — the `L²`-to-sup machinery (12 modules).**

* `Plancherel` — the mixed Plancherel identity and `mixedL2Norm`.
* `BracketWeight` — the bracket weight and the `EuclideanSpace`-side coordinate calculus.
* `WeightSplit` — the Cauchy–Schwarz weight split feeding the embedding.
* `SupEmbedding` — `S3`, **`sobolev_sup_embedding`**, and the `X d` ↔ `EuclideanSpace` bridge.
* `SymbolBound` — the `Seps` symbol bound and `sepsSymbol_factor`.
* `GaussianKernelBounds` — multivariate Gaussian calculus and the `θ_ε` kernel bounds.
* `KernelBounds` — the `KernelBounded` predicate and its Gaussian-decay instances.
* `YoungConvolution` — the `L^p` Young inequality in the shape `FiberBounds` needs.
* `ConvSmoothness` — smoothness of the Gaussian convolution.
* `FiberBounds` — **`densityTrace_wellDefined`**, closing D-2.
* `Wq2Aggregate` — the `W^{q,2}` aggregate and `MixedCoeffL2_sub`.
* `DensityTraceBound` — **`densityTrace_bound`** (`regularized_fiber_Wq2_bound` retired in P11 slice 3).

**`FieldBound` — the field's `W^{N,∞}_x` bound (5 modules).**

* `LatticeSummability` — Gaussian and polynomial–Gaussian sums over `ℤ^d` (`L4`).
* `ModeDerivatives` — derivatives of a single Fourier mode, with the two uniform bounds
  (coordinate and Fréchet) the series needs.
* `ModeBounds` — the per-mode coefficient bound and its summable majorants.
* `Termwise` — termwise differentiation of the field's lattice sum, in both shapes.
* `Assembly` — **`field_WNinf_bound`**, `M013` linearity, and the `H^N_x` density norm.

**`PullbackField` — the phase-space layer (2 modules).**

* `ChainRule` — Clairaut, multi-index additivity, and the exact iterated affine-pullback identity
  `∂_z^α∂_v^β[Φ(z+tv)] = t^{|β|}(∂_x^{α+β}Φ)(z+tv)` (`S4`/`L6`).
* `Bounds` — **`pullbackField_WNinf_bound`**, **`shiftedDiv_pullbackField_eq_zero`**,
  **`pullbackField_lipschitz_diff`**.

## Two structural decisions recorded at the layer, not in a module

**The Fourier fork.** The source carries a second, pointwise periodic-Fourier layer. Stage 5 ported
a *minimal pointwise synthesis* (in `Field`) and **refused the orthogonality half**
(`PeriodicBoxOrthogonality` + `FourierModeCalculus`, 548 lines): the deliverables are sup-norm
bounds, and the base's synthesis is an `L²` isometry returning an a.e.-class, so re-expressing
against the canonical API was not available. `FieldBound/ModeDerivatives` proves the one lemma the
refused modules were referenced for in two `have`s.

**`Base/CoordSobolev.lean` is outside this directory on purpose.** It is `coordDerivX`,
`iteratedCoordDerivX`, `iteratedPhaseDeriv`, the three D11 norms and the shifted derivative — no
Vlasov–Poisson content — and is written to the `AnalysisBase` promotion standard. It is imported by
`FieldBound/ModeDerivatives` and `FiberSobolev/SupEmbedding`, not by this shell.

## Provenance

Migrated over ten slices, 2026-07-30 to 2026-07-31. Source 5,945 lines / 287 declarations in four
files; migration 7,156 lines / 347 declarations in twenty-one, the growth being module docstrings
and the split of `FiberSobolev`'s 3,332-line file into twelve. Per-module fidelity, including
every `alignment:` row and every recorded divergence, is in
`Docs/formalization_map/modules/landaudamping_base_fieldtrace*`.
-/
