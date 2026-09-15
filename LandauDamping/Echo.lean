import LandauDamping.Echo.ColumnWindowSplit
import LandauDamping.Echo.Rescale
import LandauDamping.Echo.SchurAssembly
import LandauDamping.Echo.ColumnPointwise

/-!
# Resonant echo Schur kernel on `L²_t ℓ²_k` (P06pre_b) — wiring layer

This module is the home of the P06 **resonant echo** reaction kernel and the
resonant halves of its two Schur double-sums (packet
`P06pre_b_echo_resonance_sum_corrected`, deliverable `thm:pre-b-echo`,
`cor:pre-b-schursum`).

Milestone **M001** materializes the *wiring layer* everything downstream
consumes.  It commits to the P06pre_a (`SchurTest`) **Option-B product-measure**
representation verbatim (`SchurTest.Lat`, `SchurTest.X`, `SchurTest.ν`,
`SchurTest.kernelE`) so that the nonnegative Tonelli order-swap
`SchurTest.tsum_setLIntegral_swap` applies to the resonant sums with no
compatibility layer:

* the concrete reaction kernel `Sch P s c` (D1), built from an `LDParameters d`
  bundle `P`, the Gevrey exponent `s` and the kernel rate `c`, carrying the
  actual gain/decay exponentials and the `⟨τ⟩`-time weight;
* its pointwise nonnegativity `Sch_nonneg` and joint measurability
  `measurable_Sch` in the exact `SchurTest.schur_test_l2` `hK` shape;
* the resonant `ℝ≥0∞` masses `echoRowSum` (resonant `τ`-window `[t/2, t]`) and
  `echoColSum` (transposed `t`-window `[2τ, ∞)`, the source-stated column domain
  `Set.Ici (2*τ)`; see the packet Q-D1 guard);
* the region predicates `Res`/`RegionO`/`RegionN`/`RegionM` (`τ`-sets) and
  `RegionD` (diagonal mode set), together with their measurability.

No estimate lives here — this is pure wiring.  The exponent/threshold algebra
(M002), the Gevrey integral/lattice adapters (M003/M004), the geometry and
poly-conversion infrastructure (M005/M006), and the analytic heart
(M007–M011) are downstream.
-/

/-!
## Module layout

This module is the thin re-export shell over the `LandauDamping/Echo/`
submodules, plus the packet deliverable. In dependency order, all under the
`LandauDamping/Echo/` directory, namespace `LandauDamping.Echo`:

* `Defs` -- wiring layer and drift geometry (M001, M005)
* `ExponentAlgebra` -- exponent algebra and Gevrey adapters (M002-M004)
* `ScalarEcho` -- the scalar echo bound (M006, M007)
* `ResonantCore` -- resonant core and the easy regions (M008, M009)
* `Row` -- the row bound (M010)
* `ColumnSetup` -- column far-tail setup, Gram geometry (M011.g, M011.b, M005.l)
* `GainDecay` -- the gain tau-decay engine (M011.h, M004.e, M005.b, M005.f)
* `WindowIntegral` -- window integrals, column deliverable (M005.m, M011.j/k)
* `ColumnResonant` -- the resonant column over `[tau,2tau]` (item 11)
* `ColumnWindowSplit` -- column resonant core and window split (items 11c, 11d),
  which also carries the second capstone `echo_schur_bounds_resonant`
* `Rescale` -- P12 `lem:P12-rescale`: the `LDParameters` construction `scaleRadius` scaling the
  Gevrey radius by `theta` in `(0,1]`, and its rewriting lemma `lam_scaleRadius`. It depends only
  on `Parameters`, not on the echo chain; it sits here because P12's `cor:P12-P06-operator` is its
  sole consumer
* `SchurAssembly` -- P12 `prop:P12-P06`/`cor:P12-P06-operator`: the causally truncated kernel
  `SchC` and the assembly of the four windowed masses into `SchurTest.RowBound`/`ColBound` and the
  operator bound

Split from the former single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean`
(9,020 lines, 261 declarations). **Mechanical move only** -- no statement or proof
text was altered. Layering is linear: each submodule imports the previous one.

## Provenance

Migrated from `PDE/HarmonicAnalysis/EchoResonanceSum.lean` at TestProject tag
`phase4-echo-split` (`fb9f5ff`).  Statements verbatim modulo the velocity-frequency re-typing
documented in each submodule header (`MixedFrequencyWeights.mixedBracket` with
`η : Fin d → ℝ` becomes `CylinderFourier.mixedBracket` with
`η : EuclideanSpace ℝ (Fin d)`).
-/

open MeasureTheory
open scoped ENNReal NNReal
open CylinderFourier PeriodicBox SchurTest

namespace LandauDamping.Echo

variable {d : ℕ}

/-! ### Packet deliverable `thm:pre-b-echo` (`lemma_012`, M011.l) -/

/-- **(Packet deliverable `thm:pre-b-echo`, `lemma_012`.)**  A single absolute
constant `C ≥ 0` bounds both the resonant **row** mass `echoRowSum` (uniformly in
`t ≥ 0` and the mode `k`) and the transposed **column** mass `echoColSum`
(uniformly in `τ ≥ 0` and the inner mode `ℓ`).  This is the existential
conjunction mirroring `schur_test_l2`: obtain the row constant `C_row` from the
landed `echo_row_bound` (`lemma_011`) and the column constant `C_col` from
`echo_col_bound` (M011.k) — both under the identical hypothesis bundle — then
take `C := max C_row C_col`.  Monotonicity of `ENNReal.ofReal` upgrades each
per-side bound from its own constant to the common `C`. -/
theorem echo_schur_bounds (P : LDParameters d) {s c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ t : ℝ, 0 ≤ t → ∀ k : Lat d,
        echoRowSum P s c t k ≤ ENNReal.ofReal C) ∧
      (∀ τ : ℝ, 0 ≤ τ → ∀ ℓ : Lat d,
        echoColSum P s c τ ℓ ≤ ENNReal.ofReal C) := by
  obtain ⟨C_row, hC_row0, hrow⟩ := echo_row_bound P hd hc hs hs1 ha'
  obtain ⟨C_col, hC_col0, hcol⟩ := echo_col_bound P hd hc hs hs1 ha'
  refine ⟨max C_row C_col, le_max_of_le_left hC_row0, ?_, ?_⟩
  · intro t ht k
    exact (hrow t ht k).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · intro τ hτ ℓ
    exact (hcol τ hτ ℓ).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end LandauDamping.Echo
