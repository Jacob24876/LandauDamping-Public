# LandauDamping

A formalization in [Lean 4](https://lean-lang.org/) and
[Mathlib](https://github.com/leanprover-community/mathlib4) of analytic foundations for nonlinear
Landau damping in the Vlasov–Poisson system.

The repository develops:

- Fourier and Gevrey estimates on phase space;
- resonant echo and Schur bounds;
- Volterra resolvent and density-decay estimates;
- regularized Vlasov–Poisson existence and energy estimates; and
- reconstruction, limiting, field-decay, and scattering results.

This is an active formalization. The public assembly results include hypotheses and some parameter
restrictions beyond the source theorem; consult the theorem statements and their docstrings for the
precise scope. The development contains no `sorry` declarations or custom axioms.

LandauDamping is built on
[`AnalysisBase`](https://github.com/Jacob24876/AnalysisBase-Public), a reusable Lean library for
analysis and PDE formalization.

## Building

The project uses Lean `v4.29.1` and fetches its AnalysisBase dependency through Lake.

```bash
git clone https://github.com/Jacob24876/LandauDamping-Public.git
cd LandauDamping-Public
lake exe cache get
lake build
```

Import the complete development with:

```lean
import LandauDamping
```

Individual modules may also be imported directly; see [`LandauDamping/`](LandauDamping/) for the
available namespaces.

## License

Licensed under the [Apache License 2.0](LICENSE).
