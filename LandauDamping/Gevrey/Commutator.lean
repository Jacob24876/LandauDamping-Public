import LandauDamping.Gevrey.Commutator.Symbol
import LandauDamping.Gevrey.Commutator.Core
import LandauDamping.Gevrey.Commutator.FieldComparison
import LandauDamping.Gevrey.Commutator.FieldBridge

/-!
# Gevrey commutator -- aggregator

A thin re-export shell over the four modules of the P03-B commutator/field infrastructure, so a
consumer importing this one module resolves every name of the cluster unchanged. It declares
nothing itself.

Chain (linear -- each module imports the previous): `Symbol` -> `Core` -> `FieldComparison` ->
`FieldBridge`.

The split follows the 960-line source's own `/-! ### -/` section boundaries:

| module | source lines | content |
|---|---|---|
| `Symbol` | 1-407 | B1 segment + B2.1 E-symbol/profile + B2.3/B2.4 pointwise bound |
| `Core` | 408-564 | B2.1-B2.2 FTC bound + B2.5 absorption = `lem:B-core` |
| `FieldComparison` | 565-704 | B4 Coulomb density-field comparison (`lem:B-field`) |
| `FieldBridge` | 705-960 | M004 repository bridges, incl. `lem:B-comm` |

Two properties of the split are worth stating, because they are what made it cheap:

* **`Symbol` and `Core` carry no re-typing at all** -- they live on `EuclideanSpace ℝ (Fin n)` for a
  generic `n`, with no lattice slot. `FieldBridge`'s embedding is where `n = 2*d` enters, and its
  field specialization is where `n = d` does.
* **Only `FieldBridge` touches the ε-regularizer quarantine** of
  `LandauDamping/Base/FieldTrace/Defs.lean`, and only in two declarations. The source's own
  "theorem-drift firewall" keeps the other 33 declarations of the cluster clear of it.
-/
