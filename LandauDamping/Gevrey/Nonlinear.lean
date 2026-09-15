import LandauDamping.Gevrey.Nonlinear.Regions
import LandauDamping.Gevrey.Nonlinear.Constants
import LandauDamping.Gevrey.Nonlinear.SymbolPays
import LandauDamping.Gevrey.Nonlinear.VelocityWeight
import LandauDamping.Gevrey.Nonlinear.VelocityExpansion
import LandauDamping.Gevrey.Nonlinear.VelocityNorm
import LandauDamping.Gevrey.Nonlinear.Trilinear
import LandauDamping.Gevrey.Nonlinear.Estimates
import LandauDamping.Gevrey.Nonlinear.Cancellation
import LandauDamping.Gevrey.Nonlinear.Interface.Discharge
import LandauDamping.Gevrey.Nonlinear.Commutator
import LandauDamping.Gevrey.Nonlinear.DtBridge
import LandauDamping.Gevrey.Nonlinear.DtWitness
import LandauDamping.Gevrey.Nonlinear.SepsWitness
import LandauDamping.Gevrey.Nonlinear.Decomposition
import LandauDamping.Gevrey.Nonlinear.Algebraic
import LandauDamping.Gevrey.Nonlinear.Main.Moment
import LandauDamping.Gevrey.Nonlinear.Main.Assembly
import LandauDamping.Gevrey.Nonlinear.Main.Mismatch.Cores
import LandauDamping.Gevrey.Nonlinear.Main.Mismatch.Summands
import LandauDamping.Gevrey.Nonlinear.Main.Mismatch.Sums
import LandauDamping.Gevrey.Nonlinear.Main.Data
import LandauDamping.Gevrey.Nonlinear.Main.Terms
import LandauDamping.Gevrey.Nonlinear.Main
import LandauDamping.Gevrey.Nonlinear.Witness
import LandauDamping.Gevrey.Nonlinear.Witness.CommutatorProfile
import LandauDamping.Gevrey.Nonlinear.Witness.CalCKernel
import LandauDamping.Gevrey.Nonlinear.Witness.CalC

/-!
# P08 — the nonlinear Gevrey energy commutator estimate (re-export shell)

Thin re-export over the P08 layer. **This module declares nothing**, so per `AGENTS.md` it has no
module page (`formalization_index.py check` fails a page whose source declares nothing); the
layer-level record lives here.

Source of record: `IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, registered as
`p08-energy-nonlinear-commutator`. Blueprint:
`_formalization/p08_nonlinear_commutator.blueprint.md` (approved 2026-08-04, all gates resolved:
G1-A, G2-B, G3-A, G4-A, G5-A, G5b-A, G6-A).

## What the layer targets

`thm:P08-main` / `eq:P08-main`, with both constants of `eq:P08-Csharp` in closed form:

```
|∑_{|α| ≤ m} 𝒯_α| ≤ C_♯ ⟨t⟩² ‖Aρ_ε(t)‖ ∑_{|β| ≤ m} ‖F_β‖²
                    + C_♭ λ ⟨t⟩^{2−κ} ‖Aρ_ε(t)‖ 𝖣(t),
C_♯ = N_m² Γ_m² (M₁ + P Ω_m),   C_♭ = N_m² Γ_m² M₂ .
```

## The structural invariant of this layer: no `LDParameters`

`\formal` item 9 of the source forbids P08 from depending on `m > d/2`, which is the one
hypothesis of `thm:P08-main` that is genuinely unused (`rem:P08-unused`). The repository's
`LDParameters` **bundles** `hm : (d:ℝ)/2 < m`, so *any* P08 declaration mentioning `LDParameters`
would reintroduce exactly the false dependency the source forbids.

**No declaration in this tree takes an `LDParameters`.** The one exception is deliberate and runs
the other way: `LandauDamping.abs_symbolB_sub_commutator_le'` in `Nonlinear/Regions.lean` is a
*corollary for `LDParameters` holders*, derived from the bare-parameter statement, so that existing
callers of the commutator core are unaffected. Every other statement takes `(σ s lam : ℝ)` free with
only the side conditions the source actually consumes.

⚠️ The cost of that arrangement, stated where it can be seen: the repository holds **two
statement-identical declarations** of the `LDParameters` form of `eq:P08-core` —
`Commutator.abs_symbolB_sub_commutator_le` and `Nonlinear.abs_symbolB_sub_commutator_le'` — each
derived separately from `symbolBE_commutator_core`. Keeping P08 free of `LDParameters` without
editing `Commutator/FieldBridge.lean` is what buys that duplication. It is a layering choice rather
than a necessity, and it is a drift surface.

The mechanical certificate of the same fact is `Nonlinear.Csharp`'s signature: `(d m : ℕ)
(s σ C_W : ℝ)`. `ε`, `T`, `t`, `α`, `λ`, `f_ε` and `ρ_ε` are type-level absent, which is
`rem:P08-quantifiers` read off the elaborator.

## Slice map — landed

| slice | module | items | content |
|---|---|---|---|
| 1 | `Nonlinear/Regions` | 1–11 | `lem:P08-Zlower`, `lem:P08-Dt`, `lem:P08-regionI`, |
| | | | `lem:P08-regionII`, `lem:P08-split-s`, `lem:P08-core` (bare) |
| 3a | `Base/…/SymbolDeriv/Hermite` | 22 (partly), 24, 25 | `eq:P08-hermite`, `κ_β < ∞` of `eq:P08-Sigma` |
| 2 | `Nonlinear/Constants` | 12–21 | `eq:P08-q`, `eq:P08-Nm`, `eq:P08-Gamma`, |
| | | | `eq:P08-Omega`, `eq:P08-M`, `eq:P08-Csharp` |
| 3b | `Base/…/SymbolDeriv/GaussianDeriv` | 22, 23 | `eq:P08-hermite` at a multi-index |
| 3b | `Base/…/SymbolDeriv/SymbolConstants` | 17, 26, 27 | `eq:P08-Sigma` (`μ_n`, `Σ^{(n)}`) |
| 3b | `Base/…/SymbolDeriv/SigmaDeriv` | 28–30 | `lem:P08-sigma-deriv`, `eq:P08-sigma-split`, |
| | | | `eq:P08-sigma-chain` |
| 3b | `Nonlinear/SymbolPays` | 31 | `eq:P08-symbol-pays` |
| 4 | `Nonlinear/VelocityWeight` | 32, 33, 36, 38–40 | `eq:P08-calculus`, `lem:P08-vSeps` |
| | | | at `\|γ\|=1`, `def:P08-mult`, `eq:P08-D1` |
| 4 | `Nonlinear/VelocityExpansion` | 34, 35 | `eq:P08-vSeps` at general `γ`, `eq:P08-vSeps-comm` |
| 4 | `Nonlinear/VelocityNorm` | 37, 41 | `lem:P08-vSeps-norm`, `lem:P08-H1` |
| 5 | `AnalysisBase` `Cylinder/Trilinear/EnnEstimate` | 42–44 | `eq:P08-T1`, `eq:P08-T2` in `ℝ≥0∞` |
| 5 (part) | `Nonlinear/Trilinear` | 45–48 | `lem:P08-field`, `eq:P08-field2`, `eq:P08-field3` |
| 8 | `Nonlinear/Estimates/Majorants` | — | the shared majorant layer of `lem:P08-T0`–`T4` |
| 8 | `Nonlinear/Estimates` | 61–64 | `lem:P08-T0`, `lem:P08-T2`, `lem:P08-T3`, `lem:P08-T4` |
| 6 | `Nonlinear/Cancellation/Realness` | 51, 53–55 | `lem:P08-real` (i), (ii), (iii) |
| 6 | `Nonlinear/Cancellation` | 50, 56, 57 | `lem:P08-annih`, `lem:P08-drift` (i), (ii) |
| 7 | `Nonlinear/Interface` | 58–60 | `lem:P08-NLfourier`, `lem:P08-mult-diag-note` |
| 7 | `Nonlinear/Interface/Convolution` | — | the torus modulation and convolution laws |
| 7 | `Nonlinear/Interface/Discharge` | — | gate G2-B, both product displays and the term |
| 10 (part) | `Nonlinear/Decomposition` | 67 | `lem:P08-leibniz` (`eq:P08-leibniz`) only |
| 11a | `Nonlinear/Main/Functionals` | 72.0–72.6 | `eq:P08-Efunctional`, `eq:P08-Dfunctional`, |
| | | | `eq:P08-D1`, `eq:P08-Omega`, and the two carrier bridges |
| 11b | `Nonlinear/Main/Moment` | 72 | `lem:P08-V` (`eq:P08-V`) |
| 11c (part) | `Nonlinear/Main/Mismatch/Cores` | 73.1, 73.2 | the four cores of `lem:P08-S` |
| 11c (part) | `Nonlinear/Main/Mismatch/Summands` | 73.3, 73.4 | `eq:P08-vaLg` split at `π_β`, one `β` |
| 11c | `Nonlinear/Main/Mismatch/Sums` | 73 | `lem:P08-S` (`eq:P08-Sout`, `eq:P08-Sin`) |
| 11d | `Nonlinear/Main/Assembly` | 74.1, 74.2 | Steps 2–5 of `thm:P08-main`, as arithmetic |
| 11e | `Nonlinear/Main/Data` | 74.3, 74.4 | the datum bundle `MainData`; H6 and H9 discharged |
| 11e | `Nonlinear/Main/Terms` | 74.5, 74.6 | `prop:P08-decomp` and the four term bounds, at it |
| 11f | `Nonlinear/Main` | 74, 75 | **`thm:P08-main`**, `cor:P08-verbatim` |

**Runs R1 and R2 landed slices 3b/4-part and 5/8 concurrently and independently.** The independence
was a prediction of the re-slice (§11a of the blueprint) and it held: `Trilinear`/`Estimates` reach
`Regions`, `Constants`, `Background.Field` and `AnalysisBase` only, never the symbol-derivative
chain or `VelocityWeight`.

**A consequence of gate G6-A worth keeping.** Working in `ℝ≥0∞` made the trilinear core *shorter*
than `AnalysisBase`'s real-valued one, not longer as the blueprint's risk 1 expected: `∑'` over the
lattice **is** `∫⁻ ∂Measure.count`, so `ENNReal.lintegral_mul_le_Lp_mul_Lq` supplies discrete
Cauchy–Schwarz in four lines and **discrete Young is not needed at all**.

The blueprint's ordering puts `Constants` (slice 2) before the symbol derivative (slice 3), but
`SigmaConst` (item 17) consumes `hermiteSupConst` (item 25) while items 26–31 consume
`SigmaConst`. That is a file-level cycle in the blueprint, not a statement problem, and it is
broken twice over now. **Slice 3 left this tree entirely on 2026-08-10** (`PROM-P08-sigmaderiv`,
the source's own flag F4): items 17 and 22–30 are the four modules of
`Base/FieldTrace/FiberSobolev/SymbolDeriv/`, in namespaces `Hermite` and `GaussianSymbol`, because
they are statements about `FieldTrace.sepsSymbol` and its Hermite/Gaussian machinery rather than
about the commutator. `Constants` now *imports* `SigmaConst` from there, and only item 31
(`eq:P08-symbol-pays`, which names `jbr`) stayed, as `Nonlinear/SymbolPays`. No statement changed.

## The type seam of slice 3b, and how it is said

The blueprint writes items 22, 23 and 28–31 with `CoordSobolev.iteratedCoordDerivX`, which **cannot
typecheck** there: that operator acts on the sup-normed `Geometry.X d` while `sepsSymbol`'s
velocity-frequency slot is `EuclideanSpace ℝ (Fin d)`. The repo's bridge for the seam,
`Background.coordDerivFamily`, is ℂ-valued and `σ_ε` is real. Slice 3b therefore builds the
codomain-general twin `CoordSobolev.euclidCoordDerivFamily` in
`Base/CoordSobolev/Separable.lean` — together with the multi-index derivative of a
coordinate-separable product, which is what makes the Gaussian cheap — and states every
`∂^β_η` on the `ℓ²` carrier. The two carriers are the same set with equivalent norms, so this is a
choice of how to *say* the derivative, not a change of statement. Register entry
`MATH-P08-sigmaderiv-open` records the seam; slice 3b resolves it.

A measured refinement of that entry's diagnosis: `coordDerivX`/`iteratedCoordDerivX` were
**already** generic in the codomain, so the ℂ-vs-ℝ obstruction was only ever in
`coordDerivFamily`, and the twin is a four-line copy. What the seam actually cost is the
separable-product calculus.

## Slice map — NOT landed in this pass

**Slice 4 is complete, as of the run that landed items 34, 35, 37 and 41.** The multi-index
expansion `eq:P08-vSeps` and its `eq:P08-vSeps-comm` rearrangement are in
`Nonlinear/VelocityExpansion.lean`; `lem:P08-vSeps-norm` and `lem:P08-H1` are in
`Nonlinear/VelocityNorm.lean`. The route taken was **G4-A** as decided: induction on `|γ|` from the
`|γ| = 1` case, applying `eq:P08-calculus` only at order one, never a bare-multi-index
frequency-derivative rule. Register entry `MATH-P08-vSeps-multiindex` is discharged.

Two support layers came with it, both quarantined promotion candidates: `Base/MultiIndex.lean`
gained Pascal's rule at a multi-index and the `Finset.Iic` sum split (pure combinatorics over an
opaque `AddCommMonoid`, so the truncated-`ℕ`-subtraction hazard is debuggable away from the
analysis), and `Base/MixedL2Sum.lean` is new — norm arithmetic for `CylinderFourier.mixedL2`, which
`AnalysisBase` defines but proves nothing about.

**Slice 6 is partial.** Run R3a landed items 50, 51, 53–57 — `lem:P08-annih` (the kinematic
annihilation, with its `C¹` hypothesis carried explicitly), the whole `lem:P08-real` propagation
layer on the coefficient side, and both clauses of `lem:P08-drift`. **Item 52 is absent**: the
source's elementary characterization "`h` real a.e. ⟺ `ĥ` conjugate symmetric" is what gate G3-A
selected, and it needs an `L²`-level conjugation law for the Fourier–Plancherel transform that
exists in neither Mathlib nor `AnalysisBase`. Register entry `MATH-P08-conjsym-open`. The
consequence is disclosed and local: every `lem:P08-real` statement here reads conjugate symmetry in
and writes conjugate symmetry out, and the realness hypothesis of `lem:P08-drift`(ii) is carried in
physical space, where the source also states it — so nothing in the tree silently assumes the
missing equivalence, and no landed statement is weaker for its absence except by not being able to
*supply* its own hypothesis from realness of `f_ε`.

**Slice 7 landed, and gate G2-B is fully discharged.** Items 58–60 are proved: the
`PacketCFourier` statement boundary, the profile-derivative symbol with its `ℓ`-independence, and
`eq:P08-NLfourier`. Both product displays are **proved** from new torus modulation and convolution
laws that exist in neither Mathlib nor `AnalysisBase` — `eq:P08-prodfourier2` as
`prod_plain_of_shear`, `eq:P08-prodfourier` as `prod_deriv_of_shear` on top of the finite-sum core
`srcCoeffIntegral_transported_sum_mul` — and `packetCFourier_of_shear` exhibits a term of the
structure at every dimension. The structure is retained as the statement boundary, per the
blueprint, so no consumer changed. **The first shear-sign check is done** — the `−t` convention is
confirmed against P07's pinned reference, together with the composition check that the two displays
produce the same shift; the second is at item 65, below, and is **done**.

**Item 65 of slice 9 landed** (`Nonlinear/Commutator.lean`): `eq:P08-commfourier`, the commutator's
mixed coefficient as a lattice sum against the weight difference `B(t,X) − B(t,Y)`. It carries the
**second** shear-sign check, which confirms the *composition* rather than the convention — the two
`ℓ`-sums share a summand index and collapse, which they would not under `+t`. So the blueprint's
two-check requirement is discharged. It takes a `PacketCFourier` as an argument, and that structure
is now **provably inhabited** by slice 7's `packetCFourier_of_shear`, so the vacuity exposure the
register filed as `MATH-P08-PacketC-nonvacuity` is gone: the statement is conditional on a
satisfiable hypothesis, not on an uninhabited one.

**Item 66 landed too** (`Nonlinear/Commutator.lean`, over `Commutator/Pairing.lean` and
`Commutator/RegionSplit.lean`): `eq:P08-maincomm`, the estimate half of `cor:P08-maincomm`. It is
the packet's **single** conversion point from `ℝ≥0∞` to `ℝ` (gate G6), so it concludes a
*conjunction* — the three factors of the right-hand side are each `≠ ⊤`, and only then the
inequality. Its constants are `M₁` and `M₂` of `eq:P08-M` in closed form. It carries exactly item
65's conditionality and no more: the same `PacketCFourier`, the same `IsDtCoeff`/`IsWeightCoeff`
characterizations of the operators, and the source's finiteness assumption on the profile, now for
both of `eq:P08-normnotation`'s norms.

**Item 67 of slice 10 landed** (`Nonlinear/Decomposition.lean`): `lem:P08-leibniz`
(`eq:P08-leibniz`), the Leibniz rule commuting `v^γ` past the transport operator `L = 𝓕_ε·𝒟ₜ`, with
exactly the `d` terms at `|γ| − 1` that `rem:P08-moment-drop` and correction C8 require. It is an
identity — no constant, no estimate, and no field hypothesis beyond the type of `𝓕_ε`.

**Item 68 of slice 10 landed 2026-08-07** (`Nonlinear/Decomposition/{FieldSum,ShearSum,L2}.lean`):
`lem:P08-L2`, the **four** `L²` memberships of the objects paired in `eq:P08-decomp` —
`B v^γ S_ε(Lg)`, `B(v^γ Lg)`, `B L w_γ`, `B(𝓕_{ε,j} w_γ)`. Each is stated on the coefficient side,
where `lem:P08-isometry` makes `L²(𝕋^d×ℝ^d)` the mixed space `ℓ²_k L²_η`, and each conclusion is the
pair (`MemLp` per fibre, `Summable` of the fibre norms) conjoined with the norm bound, never the
bound alone. Step 1 (`eq:P08-Xi`, `Ξ_ε(t) < ∞`) is proved from `ass:P08-W` and
`FieldTrace.densityTrace_bound` (`eq:P08-P04trace`); Step 3's `ℓ¹∗ℓ²` bound is in `ShearSum.lean`.
The constants are `ε`- and `T`-dependent, which `rem:P08-eps-dep` licenses precisely because
`lem:P08-L2` justifies identities and enters no estimate. **`lem:P08-L2` licenses nothing on its
own**: the identities it would license are `prop:P08-decomp`'s Step 2 and `eq:P08-topgone`, items
69 and 70, and those landed 2026-08-07 without needing it — Step 2 is a 22-line consequence of
`plancherel_inner_sourceNormalized` (`inner_multiplier_real_symm`) and Step 5 is item 57 at the
cylinder carrier, so item 68 is **not** a dependency of either.

**The `𝒟ₜ` synthesis bridge landed 2026-08-07** (`Nonlinear/DtWitness.lean`, over the base layer
`Base/CylinderEnvelope.lean`). `DtBridge.lean` proved `def:P08-field`'s multiplier identity from a
differential operator but left the `L²` obligation with the caller, so `IsDtCoeff` had no term at
nonzero data. `memLp_dtField` supplies it —
`MemLp (fun p => dtField t G Dz j p.1 p.2) 2 (cylinderMeasure d d)` from an `L¹∩L²` velocity
envelope on the representative, with `dtField_boxToTorus` identifying that field with
`CoordSobolev.shiftedVelocityDeriv t (dtLift G)` on the box so the object is the honest operator's
image — and `exists_isDtCoeff_of_mFourier_mul_schwartz` exhibits an `IsDtCoeff` at every `t`, every
`d`, an arbitrary lattice mode and an arbitrary Schwartz profile, `norm_isDtCoeff_witness` giving
that profile's norm as `‖χ‖_{L²}`. `ProfileSliceRegular` is exhibited too
(`profileSliceRegular_dtField`). The multiplier route was **rejected** at the gate, not deferred:
`exists_unique_realizes_of_tsum_lintegral_lt_top` produces a class related to `h` only a.e. at
`srcCoeff` while `IsDtCoeff` is pointwise at `srcCoeffIntegral`, and identifying such a class with a
derivative needs the derivative to already be an `L²` class — the obligation itself.
**Claim the narrow thing only.** Nothing derives that envelope bundle for `S_ε f_ε`
(`MATH-P08-Seps-dtbundle`), `IsWeightCoeff` is exhibited nowhere, no declaration exhibits
`IsDtCoeff` and `IsWeightCoeff` jointly at one datum, and no consumer here has been re-pointed at
the witness. One existing statement changed: `ProfileSliceRegular.slice_integrable` weakened from
`∀ v` to `∀ᵐ v` (gate G2-a), which is the only form an `L²`-class profile can meet and is where both
consumers already spent it.

**Items 69, 70 and 71 landed 2026-08-07, completing slice 10** (`Nonlinear/Algebraic.lean`,
`Nonlinear/Algebraic/Steps.lean`, over `Nonlinear/Decomposition/Extensionality.lean`):
`prop:P08-decomp` (`eq:P08-decomp`) as `Nonlinear.decomposition`, `eq:P08-topgone` as
`Nonlinear.inner_Bw_BLw_eq_commutator`, `eq:P08-vaLg` as `Nonlinear.B_velocityMul_Lg_eq`, together
with the four quantities `eq:P08-Talpha`/`-Cdef`/`-Vdef`/`-Sindef`/`-Soutdef` and the five steps of
the source's proof. The mechanism is coefficient extensionality on the cylinder: two `CylinderL2`
elements with the same mixed coefficients are equal, so Steps 1, 3 and 4 are **element** identities
and the pairings come apart by `inner_sub_left`/`inner_sum`/`inner_smul_left`. There is no Fubini,
no summability side condition, no `ℝ≥0∞` and no `toReal` anywhere in item 69.

**Read what item 69 is, exactly.** It is a *conditional* identity: it holds for any objects
satisfying the stated coefficient and representative relations, **not** for `f_ε(t)`, because no
datum in either repository jointly exhibits them (`MATH-P08-decomp-nonvacuity`, ten hypothesis
classes H1–H10, of which H10 — a descent map from Euclidean lifts to `CylinderL2` — is exhibited
nowhere). And real-valuedness of `B v^α S_ε f_ε(t)` is carried as a hypothesis on the lift rather
than derived (`MATH-P08-conjsym-open`); both weakenings are `alignment:` rows.

**Item 72 landed 2026-08-08, opening slice 11** (`Nonlinear/Main/Functionals.lean`,
`Nonlinear/Main/Moment.lean`): `lem:P08-V` (`eq:P08-V`) as `Nonlinear.abs_V_le`, together with the
four functionals `𝖤(t)`, `𝖣₁(t)`, `𝖣(t)` and `∑_{|β|≤m}‖F_β‖²` at the source's own families, the
`eq:P08-Omega` maximum in the direction Step 3 consumes, and the two carrier bridges that make
`cor:P08-maincomm`'s right-hand side and `lem:P08-vSeps-norm`'s the **same real number** (they rest
on `srcCoeffIntegral_velocityMul`, the `v^γ`-past-`fiberCoeff` seam that
`Nonlinear/VelocityWeight.lean`'s docstring still describes as missing). It is the packet's second
`ℝ≥0∞ → ℝ` conversion, handled as item 66 handles the first: every finiteness is a `≠ ⊤` conjunct of
`abs_inner_field_mul_le`'s conclusion.

**Item 72 is conditional in exactly the sense items 66 and 69 are.** It holds for any datum meeting
the naming, coefficient and regularity relations, not for `f_ε(t)`; its left-hand side carries
`(2π)^d`, the repository↔source pairing normalization, with Audit 6's caveat that the exponent is
`n` and equals `d` only because P08 runs at `n = d`; and its density norm is the full-lattice
`streamNormA` rather than `eq:P08-Arho`'s punctured sum (`LBL-P07-F4`, the safe direction). All
three are on its `alignment:` row.

**Item 73's four cores and item 74's arithmetic landed 2026-08-08**
(`Nonlinear/Main/Mismatch/Cores.lean`, `Nonlinear/Main/Assembly.lean`). The cores are the two
displayed pairing bounds of each half of `lem:P08-S`, with `eq:P08-symbol-pays` spent in the
`[0,∞]` pointwise-majorant form the proof consumes; the **slot-one/slot-two split is four separate
theorems**, never a flag, because the moduli agree and a wrong slot would otherwise build clean.
The arithmetic layer is Steps 2–5: the `eq:P08-Omega` comparison (the only place the *definition*
of `Ω_m` is used) and the `C_♯`/`C_♭` assembly, in which **`N_m` enters twice** — as the cardinality
of the index set and again through `eq:P08-D1` — which is why both constants carry `N_m²`.

**Item 73 completed 2026-08-08** (`Nonlinear/Main/Mismatch/Summands.lean`,
`Nonlinear/Main/Mismatch/Sums.lean`): `abs_Sout_le` and `abs_Sin_le` are `lem:P08-S`'s two halves,
summed over the punctured `{0 ≠ β ≤ α}`. The two weights differ — `(1 + |α−β|)` against
`(1 + |α|)` — because `eq:P08-vaLg` is spent at `γ = α−β` in one half and at `γ = α` in the other,
and added termwise they give `2 + |α| + |α−β|`, exactly the bracket `eq:P08-Omega` maximizes.
Item 71 enters as its **conclusion**, once per `β`, the `decomposition`/`hstep4` precedent.

**Items 74 and 75 landed 2026-08-08, completing the approved blueprint's item list**
(`Nonlinear/Main/Data.lean`, `Nonlinear/Main/Terms.lean`, `Nonlinear/Main.lean`):
`Nonlinear.nonlinear_commutator_estimate` is `thm:P08-main` (`eq:P08-main`) and
`Nonlinear.nonlinear_commutator_estimate_absorbed` is `cor:P08-verbatim`
(`eq:P08-verbatim-proved`). `MATH-P08-slices4to11` is closed; every item 1–75 is in the tree.

**Read both halves of what that means, always together.** *The theorem half*: every constant is
`eq:P08-Csharp`'s character for character, the parameters `(s, σ, C_W, γ_W, λ, ε, t)` are free
reals, the six side conditions plus `0 < ε` are all inside `ass:P08-params`/`ass:P08-W`/
`def:P08-Seps`, and **no `LDParameters` enters** — so `m > d/2`, `s > 1/3`, `b > 6`, Penrose and
every smallness hypothesis are type-level absent, which is `rem:P08-unused` mechanized.
*The conditional half*: the estimate is proved for any datum satisfying `Nonlinear.MainData`, the
reified bundle of `ass:P08-S`, `ass:P08-R`, the `S_ε`/`∂^β_ησ_ε` coefficient relations,
`lem:P08-drift`'s four gates, realness of the lift and a descent map. So a citation of
`thm:P08-main` must carry `MainData` with it (`MATH-P08-main-conditional`), and **"P08's headline
is proved *for `f_ε(t)`*" is not a sentence this layer supports.**

⚠️ **Corrected 2026-08-09.** The conditional half said "**Nothing in either repository exhibits
that bundle at one profile, and the all-zero datum satisfies it**
(`MATH-P08-decomp-nonvacuity`)". Both clauses are now false. `Nonlinear.Witness.witnessMainData`
(`Gevrey/Nonlinear/Witness.lean`) is a term of `MainData` with `lam`, `σ`, `ε`, `m`, `t` and the
field mode `ℓ₀` free, on `0 < d` and `0 ≤ s < 2`; `Witness.witness_nondegenerate` proves eleven
nondegeneracy conjuncts at every multi-index, the load-bearing one being `BLw α ≠ LBW α`, which
rules the all-zero datum out; and `Witness.witness_main_estimate` is `thm:P08-main` read there.
`MATH-P08-decomp-nonvacuity` and `MATH-P08-witness-Sin-nondegenerate` are **closed**. What survives
is weaker and different: the exhibited datum is a finite-mode Gaussian packet, and the *pairing*
`𝒞 = ⟪B w_α, [B,L] w_α⟫` is proved nonzero nowhere (`MATH-P08-witness-calC-nonzero`).

**What changed against the claim this docstring carried for eleven slices, precisely.** It used to
say that *"no declaration sums any of them over `{|α| ≤ m}`, `sum_abs_T_le_of_perAlpha` taking the
per-`α` bound as a hypothesis and therefore asserting nothing about `𝒯_α`."* That was exactly right
until item 74. Item 74 **is** the declaration that discharges the per-`α` hypothesis — from
`prop:P08-decomp`'s identity and the four bounds of `cor:P08-maincomm`, `lem:P08-V` and
`lem:P08-S` — and asserts the sum about `𝒯_α`. The conditionality did not disappear; it moved from
*"there is no such declaration"* to *"there is one, over a bundle nothing meets"*.

**`MainData` pays two of `prop:P08-decomp`'s ten hypothesis classes and identifies the two
fields.** H6 (the `𝒟ₜ` bundle) is discharged by `isDtCoeff_of_shiftedVelocityDeriv`, at the cost of
one `DtBridgeRegular` per multi-index, which is `ass:P08-S` again; H9 (`hdivfree`) by
`lem:P08-annih`, at the cost of `def:P08-field`'s pullback identity and componentwise
differentiability of the field. And `hFpull`/`hEfield` tie the drift field of `lem:P08-drift` to
the coefficient field that defines `L`, so `𝒞_α` is the paper's commutator rather than the more
general `⟪B w_α, B L_E w_α − L_F B w_α⟫` that `decomposition_composed` alone states (finding F-A,
the promise of commit `4c576d0`). That identification is why both headlines thread `hWre`/`hWev`:
`lem:P08-drift`'s field is real **by type** (`MATH-P08-Wreal`).

`cor:P08-verbatim` takes the absorption hypothesis (D) **explicitly** with `dotlam_neg` a free
real, so it imports neither P01's `λ` nor `LDParameters`; the unconditional `prop:P08-verbatim` is
stated **nowhere**, being false at `t = 0` (`prop:P08-t0-failure`, `\formal` item 8).
-/
