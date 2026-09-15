import LandauDamping.Volterra.DensityDecayTransfer.Basic
import LandauDamping.Volterra.DensityDecayTransfer.KernelNorms
import LandauDamping.Volterra.DensityDecayTransfer.VolterraOperator
import LandauDamping.Volterra.DensityDecayTransfer.NeumannSeries
import LandauDamping.Volterra.DensityDecayTransfer.DecayTransfer
import LandauDamping.Volterra.DensityDecayTransfer.SummaryExport

/-!
# Density-decay transfer -- aggregator

A thin re-export shell over the six modules of the density-decay transfer, so a consumer
importing this one module resolves every name of the chain unchanged. It declares nothing
itself.

Chain (linear -- each module imports the previous): `Basic` -> `KernelNorms` ->
`VolterraOperator` -> `NeumannSeries` -> `DecayTransfer` -> `SummaryExport`.
-/
