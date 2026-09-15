---
module_path: LandauDamping/Gevrey/EnergyBootstrap/Instantiation.lean
import_path: LandauDamping.Gevrey.EnergyBootstrap.Instantiation
namespace: LandauDamping.EnergyBootstrap
dependency_layer: Asymptotics
status: partial
source: p09-energy-bootstrap-improvement
alignment:
  - label: eq:P09-Efun
    declaration: enerFun
    status: partial
    divergence: the alpha-wise mixed `L^2` norms are the repository's `gevreyNormB` surrogates
      (a `Real.sqrt` of a `toReal` of a weighted coefficient sum), and the coefficient family is an
      abstract input rather than the moment family of a solution -- the solution's function space
      is deliberately not fixed (register entry `D-4`).
  - label: eq:P09-Qfun
    declaration: enerSqFun
    status: partial
    divergence: the same surrogate and the same abstract coefficient family as `enerFun`, squared
      termwise. **This is a SECOND Lean `Q` alongside the pre-existing
      `Nonlinear.Fsq`** (`Gevrey/Nonlinear/Main/Functionals.lean`), and on its face that
      contradicts the source's own formalization note that the three existing scalars should be
      reused rather than re-defined. The override was necessary and was taken at decision gate G2
      of the P09 blueprint: `Fsq` is `sumMixedL2Sq` at the `mixedL2` carrier, whereas `Ener_eps` --
      the quantity the whole packet concludes about -- is built from `gevreyNormB`, so the `QE` and
      `EQ` fields of `EnergyScalars` must be stated at the `gevreyNormB` carrier to be dischargeable
      at all. Bridging the two carriers is register entry `MATH-P09-carrier-seam`; once it lands,
      one of the two definitions becomes redundant and should be retired.
  - label: eq:P09-P01quantities
    declaration: Ener_eps_eq_sSup_enerFun
    status: partial
    divergence: only the FIRST of the three displayed identifications is formalized, and it is
      definitional. The other two -- the density quantity as a weighted `L^2`-in-time norm and the
      square of the dissipation quantity as the weighted dissipation integral -- relate
      `ENNReal`-valued square roots to Bochner integrals, a bridge neither repository has (register
      entry `MATH-P09-carrier-seam`).
tags:
  - landau-damping
  - gevrey
  - energy-bootstrap
  - instantiation
  - bootstrap-quantities
  - asymptotics
---

# Instantiating `EnergyScalars` at P01's coefficient-side bootstrap quantities

## Main definitions
- `enerFun` -- **`eq:P09-Efun` at the coefficient carrier**: the sum over admissible multi-indices of the `B`-surrogate norms, which is exactly the function `Ener_eps` takes the supremum of.
- `enerSqFun` -- **`eq:P09-Qfun` at the coefficient carrier**: the same sum, squared termwise.

## Main theorems
- `Ener_eps_eq_sSup_enerFun` -- `Ener_eps` **is** the supremum of `enerFun` over the interval, definitionally.
- `enerFun_nonneg`, `enerSqFun_nonneg` -- nonnegativity, discharging two fields of the bundle.
- `EnergyScalars_of_bootstrapQuantities` -- the bundle at these two functions, with the two nonnegativity fields, both halves of `lem:P09-QE` and the cardinality bound discharged and the rest passed through.
- `Ener_eps_le_of_energyScalars` -- the master estimate read off at `Ener_eps`, with nothing transported.

## Mathematical role
This is the payoff of stating the master theorem over abstract scalars: the P01 quantity is reached
by **instantiation, not redefinition**, and the identification is `rfl`. Four fields of the bundle
are then discharged outright -- the two nonnegativities and both halves of `lem:P09-QE` -- and the
rest are exactly what the source hypothesizes.

## Downstream users
None yet. This is the interface a P01 or P14 consumer calls.

## Compatibility notes
**`enerSqFun` is a second Lean `Q`, deliberately.** `Nonlinear.Fsq` already exists and is the
source's `Q` at the `mixedL2` carrier; `enerSqFun` is the same source object at the `gevreyNormB`
carrier. The source's formalization note asks for the existing scalars to be reused rather than
re-defined, and this is the one place that instruction is overridden -- at decision gate G2, and
because `Ener_eps` lives on the `gevreyNormB` carrier, so `QE`/`EQ` have to as well. The two
definitions collapse into one once the carrier bridge lands.

**This module does not bridge the two carriers.** P07's landed background estimate lives on this
(`gevreyNormB` / `weightedCoeffSq`) carrier while P08's landed nonlinear estimate lives on the
`mixedL2` one, so supplying the `energy` and `forcing` fields from *both* landed estimates needs a
bridge that neither repository has. Register entry `MATH-P09-carrier-seam`, which also carries the
`ENNReal`-to-real bridge for the density and dissipation quantities. The hypotheses of
`EnergyScalars_of_bootstrapQuantities` are therefore genuine obligations, not formalities -- but
their shape is now pinned and the algebra above them is proved.

The cardinality is instantiated at `Nonlinear.Nm` cast to the reals, i.e. at the cardinality of the
multi-index set and nothing more; `MATH-P08-Nmchoose` stays avoided.

## Deferred tasks
The carrier bridge and the `ENNReal`-to-real bridge, both `MATH-P09-carrier-seam`. Continuity of
the horizon-indexed energy quantity, which the bootstrap closure also wants, is P01's and is
`MATH-bootstrap`; P09 supplies one of the two implications that entry waits for and does **not**
close it.
