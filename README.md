# LandauDamping

Machine-checked **Lean 4 + Mathlib** infrastructure *toward* a formalization of Landau
damping, built on the shared [`AnalysisBase`](../AnalysisBase) foundation library.

> **There is no damping theorem here yet, and this line used to claim otherwise.**
> What is proved, unconditionally, is the machinery underneath one: the resonant echo
> Schur bounds, the Volterra density-decay transfer (including uniqueness, hence results
> about an *arbitrary* solution and not only a constructed one), and the P00A field-trace
> layer. The regularized Vlasov–Poisson global well-posedness result is proved **as an
> implication** — it is conditional on a bundle of imported estimates that this project
> never instantiates, because the packets supplying them (`P07`–`P15`) have no Lean at all.
>
> Start at [`LandauDamping/Book/MainResults.lean`](LandauDamping/Book/MainResults.lean):
> all twenty-five audited results in one place, each with its conditionality in its own
> docstring. Per-statement fidelity to the sources lives in
> [`Docs/formalization_map/`](Docs/formalization_map/) — 194 `alignment:` rows, of which
> 60 are `partial` and 9 `not-formalized`, all CI-checked. What is knowingly postponed,
> with a trigger for each, is in [`_formalization/deferrals.yaml`](_formalization/deferrals.yaml).

This is the **domain repository** in the partial-restart plan
(`ScottResearch/ANALYSIS_BASE_LANDAU_RESTART_PLAN.md`): the reusable, domain-generic
infrastructure lives in `AnalysisBase`; this repo carries the paper-specific layer (the
"bucket C" content — resonant echo sums, Volterra density decay, Gevrey-profile machinery,
and the regularized Vlasov–Poisson program), re-derived on the canonical cylinder-Fourier
foundation rather than the old five-encoding one.

- **No `sorry`, no custom `axiom`** (CI-gated). Pinned to Lean / Mathlib `v4.29.1`.
- Depends on `AnalysisBase` (path dependency; see `lakefile.toml`).
- The predecessor `TestProject` is kept as a **reference corpus**; code here is migrated
  (bucket B, re-typed) or re-derived (bucket C), not copied wholesale.

## Building

```bash
lake exe cache get   # prebuilt mathlib oleans
lake build
```

## Infrastructure index

As in `AnalysisBase`, query before building:

```bash
python scripts/formalization_index.py search "<query>"
```

## License

Apache-2.0.
