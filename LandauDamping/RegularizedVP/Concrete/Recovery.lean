import LandauDamping.RegularizedVP.Concrete.Carrier

/-!
# The physical recovery, as the plain inclusion of a.e.-classes

Layer C of `P16a` (blueprint item 12, branch **P-A**), and the current state of register
entry `DEC-7`.

## What is built here, and what is deliberately *not*

`eq:P00B-base-domination` compares three norms,

    ‖h‖_{L²_{z,v}}  ≤  ‖A₀ h‖_{L²_{z,v}}  ≤  ‖h‖_{X_*},

where `A₀ = m(D)` is the Gevrey multiplier with symbol `m(k,η) = e^{r_*⟨k,η⟩^{s_*}} ≥ 1`
(`eq:P00B-symbol`). This development uses the **weighted-`L²` `g`-parametrization**: the
carrier element `x` plays the role of `g = m(D)h`, so the leftmost quantity `‖h‖_{L²}`
would need the inverse multiplier `h = m(D)⁻¹ g` to be available.

**It is not built here, and that is a decision rather than a shortfall.** `physicalOf` is
the *inclusion* of a.e.-classes

    X_* = L²(P_M·μ)  ↪  L²(μ) = H_phys d,

which is `A₀` (multiplication by `v^0 = 1`) and is a contraction because `1 ≤ P_M`
(`Weight.lean`'s `one_le_weightPM`). So `physicalOf_dominated` is `le_rfl`: the recovered
physical norm is that of the carrier element itself, i.e. the `r_* = 0` normalization of
`eq:P00-Xnorm`, and the `r`/`s` parameters carried by
`ImportedRegularizedEstimates` are genuinely unused by the recovery.

## Why the inverse Gevrey multiplier was tried, landed, and then reverted

Branch **(P-B)** of gate `G3` was taken first (2026-08-21, commit `c02d259`): `physicalOf`
was `CylinderFourier.gevreyInvCLM ∘L AalphaCLM d M 0`, the literal `m(D)⁻¹`, with
`physicalOf_dominated` a theorem off `sobolevGevreyWeight_inv_le_one`. It worked, and it was
then found to **conflict with the very next item in the packet**: a nontrivial frequency
multiplier does not commute with pointwise multiplication by the field `𝓕`, which is a
function of `(z,v)`, and that non-commutation makes `L2SkewBridgeData`'s
`hf_rep`/`hL2_eq`/`htransport` triple unsatisfiable (register entry
`MATH-P16-seps-smooth-lift`). The obstruction is a genuine fact about the operators, not a
missing lemma.

Nothing else in `P16a`/`P16b` consumes the Gevrey structure of the recovery: the field
space is a sup-Sobolev space, the smoothing bound is a bounded-multiplier statement, and the
existence machinery is Banach-space content. The project's actual Gevrey-regularity
propagation lives entirely in the `Gevrey/**` coefficient-carrier development (`P07`–`P15a`),
which never mentions `Xast` or `physRep`. So the recovery is the one place `m(D)⁻¹` appeared,
it appeared only to match the source's name for the map, and dropping it costs nothing that
this repository proves elsewhere. `DEC-7` is therefore **open**, with `m(D)⁻¹` recorded as
outside this packet's scope, and `lem:P00B-base-domination` is `partial`.

The general-purpose bundling this experiment produced —
`AnalysisBase/HarmonicAnalysis/Cylinder/Multiplier/CLM.lean` — stays landed in the base
library. `multiplierCLM` is still consumed here (it is what `Concrete/Smoothing.lean` builds
`S_ε` out of); only its `gevreyInvCLM` specialization is currently unconsumed.
-/

open MeasureTheory
open CylinderFourier

namespace RegularizedVP

/-! ## The recovery -/

/-- **The physical recovery** (blueprint item 12, branch P-A): the inclusion of a.e.-classes
`X_* = L²(P_M·μ) ↪ L²(μ) = H_phys d`.

This is the graph operator `A₀`, i.e. multiplication by `v^0 = 1`, bundled as a continuous
linear map by `AalphaCLM`. It is a contraction because the polynomial velocity weight
satisfies `1 ≤ P_M`.

It is **not** the source's `m(D)⁻¹`; see the module docstring and `DEC-7` for why not. -/
noncomputable def physicalOf (d M : ℕ) : Xast d M →L[ℂ] H_phys d :=
  AalphaCLM d M (zero_mem_Aindex d M)

@[simp] theorem physicalOf_apply (d M : ℕ) (x : Xast d M) :
    physicalOf d M x = Aalpha d M 0 x := rfl

/-! ## `lem:P00B-base-domination`, at `r_* = 0` -/

/-- **The left inequality of `eq:P00B-base-domination`**, which at this recovery is an
identity: `physicalOf` *is* `A₀`, so the two sides are the same real number.

Stage 7 carried this as the bundle hypothesis `physRep_dominated`; it is what every `L²`
energy argument in `EnergyEstimates.lean` consumes. -/
theorem physicalOf_dominated (d M : ℕ) (x : Xast d M) :
    ‖physicalOf d M x‖ ≤ ‖Aalpha d M 0 x‖ := le_rfl

/-- **`eq:P00B-base-domination` at `r_* = 0`**: `‖h‖_{L²} ≤ ‖A₀h‖_{L²} ≤ ‖h‖_{X_*}`.

The left inequality is `physicalOf_dominated` (an identity at this recovery, not the
source's Plancherel-and-`m ≥ 1` argument); the right one is `norm_Aalpha_le` at `α = 0`,
which is where the source's "since `M ≥ 0` we have `0 ∈ 𝒜`" is used. -/
theorem physicalOf_two_sided (d M : ℕ) (x : Xast d M) :
    ‖physicalOf d M x‖ ≤ ‖Aalpha d M 0 x‖ ∧ ‖Aalpha d M 0 x‖ ≤ ‖x‖ :=
  ⟨physicalOf_dominated d M x, norm_Aalpha_le d M (zero_mem_Aindex d M) x⟩

/-- The recovery is a contraction `X_* → L²_{z,v}`: the collapsed form of
`physicalOf_two_sided`, and the shape every `L²`-energy argument wants. -/
theorem norm_physicalOf_le (d M : ℕ) (x : Xast d M) :
    ‖physicalOf d M x‖ ≤ ‖x‖ :=
  (physicalOf_dominated d M x).trans (norm_Aalpha_le d M (zero_mem_Aindex d M) x)

/-- **The embedding `X_* ↪ L²_{z,v}` has operator norm at most `1`** -- the final clause of
`lem:P00B-base-domination`, about a constructed operator rather than an assumed one. -/
theorem opNorm_physicalOf_le_one (d M : ℕ) : ‖physicalOf d M‖ ≤ 1 :=
  opNorm_AalphaCLM_le_one d M (zero_mem_Aindex d M)

end RegularizedVP
