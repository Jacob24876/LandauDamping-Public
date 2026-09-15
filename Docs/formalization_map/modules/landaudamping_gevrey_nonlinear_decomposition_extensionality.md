---
module_path: LandauDamping/Gevrey/Nonlinear/Decomposition/Extensionality.lean
import_path: LandauDamping.Gevrey.Nonlinear.Decomposition.Extensionality
namespace: CylinderFourier
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: def:P08-Seps
    declaration: inner_multiplier_real_symm
    status: proved
    divergence: recorded although the row is `proved`, because the Lean is **stronger** than the
      clause it formalizes and a reader should not have to rediscover in which direction. The tex's
      Step 2 of `prop:P08-decomp` asserts that `S_eps` is self-adjoint "(`def:P08-Seps`; `sigma_eps`
      is real)" and that it commutes with `B`. The Lean proves the general fact at an **arbitrary
      real symbol** `mu : (Fin d -> Z) -> EuclideanSpace R (Fin d) -> R`, from
      `plancherel_inner_sourceNormalized` and `Complex.conj_ofReal` alone -- no integrability, no
      summability, no bound on `mu`, no smoothness, and no part of item 68. `S_eps` is the instance
      at `mu = sepsSymbol eps`; `B` is the instance at `mu = sobolevGevreyWeight sigma lam s`; and
      the commutation clause is `isMultCoeff_comm`, which is `mul_comm` on the coefficients because
      both symbols are scalars. What the row does **not** claim is that `S_eps` exists as
      an operator -- it does not, in either repository, and the multiplier relation is carried as
      `IsMultCoeff` throughout (`MATH-P08-Seps-fibre-L1`, `MATH-P08-Seps-witness`). This is also
      the **first proof** of `S_eps` self-adjointness anywhere in the two repositories --
      `RegularizedVP.Field`'s `Seps_selfAdjoint` is an assumed structure field on `H_phys d` --
      which is recorded as `PROM-P08-selfadjoint`.
tags:
  - landau-damping
  - gevrey
  - cylinder-fourier
  - plancherel
  - extensionality
  - fourier-multiplier
  - self-adjoint
  - velocity-moment
  - d1-promotion-candidate
  - kinetic
---

# P08 slice 10 -- coefficient extensionality on the cylinder, and the two multiplier facts it buys

The infrastructure layer of `prop:P08-decomp`. Nothing here is `prop:P08-decomp`; what is here is
the reason the proposition can be proved as an identity between `CylinderL2 d d` **elements**
rather than between integrals.

## Main definitions

- `IsMultCoeff` -- `Th` is the `mu`-multiplier image of `h`, on the coefficient side; the shape
  `IsWeightCoeff` already has, at the other symbols slice 10 needs (`sigma_eps` and `d^beta_eta
  sigma_eps`).

## Main theorems

- `cylinderL2_ext_of_srcCoeffIntegral` -- extensionality in the pointwise `srcCoeffIntegral` form
  `prop:P08-decomp` actually uses; `ass:P08-S` is spent only on the `srcCoeff`-to-`srcCoeffIntegral`
  bridge.
- `cylinderL2_eq_finset_sum_smul`, `cylinderL2_eq_sub_finset_sum_smul` -- the same two shapes from
  a pointwise coefficient identity; Steps 1 and 3 of `prop:P08-decomp` use one each.
- `inner_multiplier_real_symm` -- Step 2: a Fourier multiplier with a **real** symbol is
  self-adjoint on `CylinderL2 d d`.
- `isWeightCoeff_iff_isMultCoeff` -- `IsWeightCoeff` **is** `IsMultCoeff` at the Sobolev-Gevrey
  symbol, by `Iff.rfl`, so items 65/66 are untouched.
- `IsMultCoeff.unique` -- the multiplier image is unique given `ass:P08-S`, which is what makes
  "`T_mu h`" a well-defined phrase where `T_mu` has no operator form.
- `isMultCoeff_comm` -- two scalar multipliers commute; the tex's "`B` commutes with `S_eps`",
  proved rather than absorbed into a naming convention.
- `IsMultCoeff.finset_sum_smul`, `IsMultCoeff.sub_finset_sum_smul` -- a multiplier is linear on a
  finite (signed) combination. This is what applies `B(t, X)` to Steps 1, 3 and 4.
- `fiberCoeff_velocityMul`, `srcCoeffIntegral_velocityMul` -- `v^gamma` past `fiberCoeff`, and the
  mixed-coefficient consequence.

## Mathematical role

Items 34/35 (`eq:P08-vSeps`, `eq:P08-vSeps-comm`) and item 67 (`eq:P08-leibniz`) all conclude
*coefficient* identities or *pointwise* identities on the lift. The source's Steps 1, 3 and 4 then
pair those against `B u_alpha`, which naively requires exchanging a `sum'_k int_eta` with a finite
`beta`-sum -- Fubini and a summability side condition at every step.

`cylinderL2_ext_of_srcCoeffIntegral` removes all of it: two elements of `CylinderL2 d d` with the
same mixed coefficients **are** the same element. Each step of `prop:P08-decomp` therefore becomes
an equation in `CylinderL2 d d`, and the pairings come apart by `inner_sub_left`, `inner_sum` and
`inner_smul_left`, which are algebra. **No `int sum = sum int`, no Fubini and no summability
hypothesis appears anywhere in slice 10 as a consequence.**

`srcCoeffIntegral_velocityMul` is the one declaration here with Landau-damping content. It supplies
the bridge `Gevrey/Nonlinear/VelocityWeight.lean` records as missing ("nothing here commutes `v_j`
past `fiberCoeff`"), in the direction the free-variable idiom makes available: the `L^2` realization
`G` of `v^gamma F` is *named* by the caller and tied to `F` by an a.e. equation, so the `MemLp`
obligation the docstring flags stays with the caller (where item 68 puts it) and nothing here proves
one. Its consequence is that items 34/35 can be read at `phi = fiberCoeff Lg k` **on the cylinder,
with no transport at all** -- `srcCoeffIntegral_eq_srcFourier_fiberCoeff` is `funext` plus `rfl`.

## Downstream users

`Gevrey/Nonlinear/Algebraic/Steps.lean` (all five steps of `prop:P08-decomp`) and
`Gevrey/Nonlinear/Algebraic.lean` (the capstone `eq:P08-decomp`). Reached from
`Gevrey/Nonlinear/Decomposition.lean`, which imports this module.

## Compatibility notes

`IsWeightCoeff` is **not** redefined: `isWeightCoeff_iff_isMultCoeff` is `Iff.rfl`, so items 65 and
66 keep the name they carry and no statement of theirs changes.

`IsDtCoeff` is the **componentwise** analogue (a family indexed by `j : Fin d`, symbol
`i(eta - tk)_j`) and is deliberately **not** an `IsMultCoeff`; it is left alone.

The declarations in the `CylinderFourier` namespace here are stated at `n = d`, where the balanced
Plancherel constant is `1`.

### What left on 2026-08-10

**`PROM-P08-selfadjoint` is partially delivered.** Five declarations were promoted to
`AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Extensionality.lean`, unchanged and under
the same names, in one atomic cross-repository change; this file imports that module and every call
site in `Algebraic/Steps.lean` and `Algebraic.lean` reads exactly as it did. Until that date they were
declared here and this page's `## Main theorems` list carried them:

- `cylinderL2_ext_of_srcCoeff_ae` -- coefficient extensionality, a.e. form: equal `srcCoeff` slices at
  every mode force equality of the elements. The balanced Plancherel identity at `n = d`;
- `srcCoeff_finset_sum` -- the `srcCoeff` of a finite linear combination, a.e., with **no** regularity
  on the summands;
- `coeFn_finset_sum_smul` -- the `Lp`-representative twin of the same fact, on `cylinderMeasure`;
- `cylinderL2_ext_finset_sum_smul_ae`, `cylinderL2_ext_sub_finset_sum_smul_ae` -- the two
  hypothesis-free a.e. primitives for "`A` is (`B` minus) a finite combination".

None of them carried an `alignment:` row, so no row moved. `srcCoeff_finset_sum` and
`coeFn_finset_sum_smul` are stated there at general `(d, n)`, because nothing in them needs the
balance.

**Four of the nine `CylinderFourier` declarations the register entry named stayed, and the reason is a
hypothesis rather than a namespace.** `cylinderL2_ext_of_srcCoeffIntegral`,
`cylinderL2_eq_finset_sum_smul`, `cylinderL2_eq_sub_finset_sum_smul` and `inner_multiplier_real_symm`
each hypothesize `ProfileSliceRegular` (`ass:P08-S` reified, `Gevrey/Nonlinear/Interface.lean`), which
`AnalysisBase` does not have and which no promotion entry names. Moving them would mean either
promoting that bundle -- ten consumers here, and a docstring that is P08 provenance -- or weakening
the hypothesis to the single field they actually spend, which is a *statement* edit a promotion whose
safety argument is "nothing changed" may not make. So the split is: extensionality that needs no
regularity went, extensionality that needs `ass:P08-S` stayed.

## Deferred tasks

- No `sorry`/`admit`/`axiom`. `inner_multiplier_real_symm` carries a `#print axioms` probe in
  `Meta/AxiomsAudit.lean`; it is the only P08 probe reaching
  `plancherel_inner_sourceNormalized` directly.
- **`PROM-P08-selfadjoint`** is now **partially delivered** and stays open for the four declarations
  named in the section above; see there for what left and why the four could not. Until 2026-08-10
  this bullet read: "Everything in this module except `srcCoeffIntegral_velocityMul` and
  `fiberCoeff_velocityMul` carries no Landau-damping content -- coefficient extensionality on the
  cylinder and real-symbol self-adjointness -- and belongs beside
  `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Coefficient.lean`." That was measured
  against namespaces and not against hypotheses, and the hypothesis is what blocked four of the nine.
  The batch did travel with `PROM-P08-srcplancherel`, as the entry said it would, and that entry is
  closed.
- **The supersession of the assumed structure field was examined on 2026-08-10 and deliberately not
  taken.** The register entry said `inner_multiplier_real_symm` "supersedes an assumed structure
  field", `RegularizedVP.Field`'s `Seps_selfAdjoint`, and that the two merely "live on different
  carriers". The obstruction is sharper than that: `SepsPhys` is an *arbitrary function field*
  `H_phys d -> H_phys d` with no definitional tie to a Fourier multiplier, so this theorem cannot
  discharge `Seps_selfAdjoint` for it under any hypothesis. Removing the field would first require
  defining `SepsPhys` as the multiplier and bridging `H_phys d = Lp C 2 (volume on ZV d)` to
  `CylinderL2 d d` -- a construction, not a bookkeeping edit -- so no statement edit was made and no
  `alignment:` row changed. `inner_multiplier_real_symm` remains the first *proof* of the statement,
  on its own carrier.
- **`MATH-P08-Seps-fibre-L1`** is cited by `IsMultCoeff`'s docstring and is the reason the
  multiplier relation is a *relation* here and never a constructed operator: `S_eps` exists only as
  a coefficient symbol, and `Gevrey/Nonlinear/SepsWitness.lean` builds the fibre pair but leaves an
  undischargeable `Integrable (fiberCoeff Psi k)`. `prop:P08-decomp` doubles the packet's instance
  count of that obligation; the joint exhibition problem is `MATH-P08-decomp-nonvacuity`.
