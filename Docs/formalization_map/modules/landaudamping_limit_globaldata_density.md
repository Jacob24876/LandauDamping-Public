---
module_path: LandauDamping/Limit/GlobalData/Density.lean
import_path: LandauDamping.Limit.GlobalData.Density
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: ass:P08-R
    declaration: summable_densityWeighted_Jeps
    status: partial
    divergence: >-
      The label's clause (Rc) is the finiteness of the whole `l^2_k` norm of the density; this
      declaration proves the square-summability of the Sobolev-Gevrey-weighted density mode family
      only OFF THE ZERO MODE (the punctured lattice this project uses throughout, `LBL-P07-F4`),
      and only at the `J_eps`-REGULARIZED density `Jeps eps b`, where the mode support is finite.
      At the bare density the support is infinite and the summability is a genuine assumption on
      the datum, which this declaration does not supply.
tags:
  - landau-damping
  - p23
  - global-data
  - density
  - finite-mode-support
  - summability
---

# `LandauDamping/Limit/GlobalData/Density.lean`

P23 **Layer G item G4** — `ass:P08-R` is free at the regularized density.

## Main theorems

- `bareTrace_Jeps_eq_zero_of_not_mem_regModes` — the regularized density trace has finite mode
  support.
- `summable_densityWeighted_Jeps` — `ass:P08-R`, with **no hypothesis at all**, at the regularized
  density.

## Mathematical role

Every declaration of `LandauDamping/Limit/Forcing/` and `LandauDamping/Limit/GlobalData/` that
touches the field carries

    hρ : Summable fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P b t l.1 ^ 2

as a hypothesis. Until this module **no declaration in either repository produced one**: it was a
binder in thirteen places and a conclusion in none, and the P23 planning pass found it by grepping
for a producer and getting nothing.

It is free at the density the consumers actually use. After GATE P22-B they state it at
`b := Jeps ε a`, and

    Jeps ε a k η = (Π_ε(k) : ℂ)·∫ θ_ε(η − ξ)·â(k, ξ) dξ

(`FieldTrace.Jeps_apply`) carries the cutoff as an **outer** factor. `Π_ε(k) = 0` as soon as
`‖k‖ > ε⁻¹`, so `Limit.bareTrace (Jeps ε a) t l` — and hence `Limit.densityWeighted` — vanishes off
the finite set `Limit.regModes`. A family supported in a `Finset` is summable, with no hypothesis on
the datum, on the potential, on the time or on `P`.

This is the mechanism `Limit/Existence/FiniteMode.lean` already exploits for `ShearSummable` and
`Limit/GlobalData/QuadEnvelope.lean` for the two shear objects, applied one layer up — to the
density rather than to the field row.

## Downstream users

None yet in the tree. The consumers are the `hρ` slots of `Limit.forcingPreQ_of_solution`,
`Limit.regQuadLicence_of_solution`, `Limit.quadEstLicence_of_solution` and every
`Limit/Forcing/Lattice.lean` / `Limit/Forcing/ShearPairing.lean` lemma, at the instantiated
density; P23 Layer J feeds it to all of them at once.

**UPDATED at the P23 Layer J landing (2026-08-30).** This section's "none yet" is no longer
true: `Limit.globalData13_of_solution` (`Limit/GlobalData/Data13.lean`),
`Limit.exists_globalData_of_classes` (`.../Assembly.lean`) and
`Limit.global_bound_of_classes` (`.../Headline.lean`) are live consumers of this module,
directly or through one hop. `thm:P14-main` now holds at a constructed solution with no
`GlobalData` hypothesis; what it still carries is the four analytic licences of
`DEC-P23-headline-licences` and the fixed regularization parameter.

## Compatibility notes

- **This does not close `ass:P08-R` at the bare density.** `Limit.bareTrace b t l` has no finite
  mode support; there the summability is a genuine assumption on the datum. The statement is
  deliberately narrow — about `Limit.Jeps ε b` and nothing else — and the `alignment:` row says so.
- **The lattice is punctured.** The subtype `{l // l ≠ 0}` is this project's standing convention
  (`LBL-P07-F4`, `DEC-P21-zero-mode`), not a weakening introduced here; the source's `‖A ρ_ε‖_{ℓ²_k}`
  runs over the full lattice and the zero mode is handled separately everywhere in
  `Limit/Forcing/`.
- **No positivity of `ε` beyond `0 < ε`, no sign condition on `t`, no potential and no solution.**

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`MATH-P23-assP08R-free-at-regularized-density` is CLOSED by this module.** What the closure
  does not claim: the thirteen landed consumers still carry `hρ` as a binder and none has been
  re-pointed at this producer — that is P23 item J3's transcription work, and until it happens the
  hypothesis is dischargeable rather than discharged.
- **`HYG-axioms-audit-hard-cap`** — not added to `Meta/AxiomsAudit.lean`, for the same reason P22
  Layers A–E did not add theirs.
