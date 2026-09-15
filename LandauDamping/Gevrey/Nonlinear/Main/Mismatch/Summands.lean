import Mathlib
import LandauDamping.Gevrey.Nonlinear.Main.Mismatch.Cores

/-!
# P08 slice 11c — one `β`-summand of `lem:P08-S`, either half

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, inside the proof of `lem:P08-S`.

`Main/Mismatch/Cores.lean` bounds a *single pairing*; `𝒮ᵒᵘᵗ` and `𝒮ⁱⁿ` are sums over the punctured
`{0 ≠ β ≤ α}` whose `β`-summand is itself **not** a single pairing — `eq:P08-vaLg` splits the
transport image into one transport term and `d` field terms.  This module is that splitting, and
the two per-`β` bounds it produces:

    (2π)^d |⟪B u_α, T_{π_β} B(v^γ L g)⟫| ≤ Σ^{(|β|)}·P·Γ_m²·⟨t⟩²·‖Aρ_ε(t)‖·𝖤(t)²·(1 + |γ|)
    (2π)^d |⟪T_{π_β} B u_δ, B(v^α L g)⟫| ≤ Σ^{(|β|)}·P·Γ_m²·⟨t⟩²·‖Aρ_ε(t)‖·𝖤(t)²·(1 + |α|)

with `γ = α − β` and `δ = α − β` at the use sites.  The `(1 + |·|)` is `1` for the transport term
and `|·|` for the `d` field terms — of which only `|·|` many are nonzero, the Leibniz coefficients
`γ_j` summing to `|γ|`.

## Where the two halves differ, and where they do not

`𝒮ᵒᵘᵗ` carries the symbol on the **transport image**, so `T_{π_β}` must be pushed *through*
`eq:P08-vaLg`'s splitting: that is `Tsymbol_velocityMul_Lg_split`, one application of
`IsMultCoeff.sub_finset_sum_smul` after `isMultCoeff_comm` has moved `T_{π_β}` past `B`.  `𝒮ⁱⁿ`
carries the symbol on the **other** slot, so its splitting is `eq:P08-vaLg` itself with nothing
done to it, and `inner` is linear in slot two, so the Leibniz coefficients pass unconjugated.

⚠️ The **slot** is what the two summand theorems fix, and it is fixed by which argument of `inner`
carries the symbol — never by a flag.  See `Main/Mismatch/Cores.lean`'s docstring: the moduli agree,
so a wrong slot builds clean.

## The unregularized slot costs no `Γ_m`

`lem:P08-V` pairs two `S_ε`-images, so both factors go through `lem:P08-vSeps-norm`.  Each half of
`lem:P08-S` pairs one `S_ε`-image against `B u_γ` with `u_γ = v^γ f_ε(t)`, and for that slot
`B·\widehat{u_γ}` **is** a member of the `𝖤`-family
(`memLp_summable_and_mixedL2_weightMul_le_Efun`), bounded by `𝖤(t)` with no expansion.  The
statements below still read `Γ_m²`, because `1 ≤ Γ_m` and the source's display carries `Γ_m²`; the
proof spends the second factor only through `one_le_GammaConst`.

## Regime

`ass:P08-params` (`q ≤ σ`, `0 < s < 1`, `0 ≤ λ`), `ass:P08-W` (`0 < C_W`, `1 ≤ γ_W`, the mode bound
off the zero mode), `0 ≤ t`, `0 < ε`, `β ≠ 0`, `|α| ≤ m` and `|γ| ≤ m`; `ass:P08-S` as
`ProfileSliceRegular`, `ass:P08-R`(Rb) as the velocity-moment integrability of the two profiles and
the `𝖤`-family's own finiteness, and `def:P08-Seps` as the coefficient relation between them.
**No `LDParameters`.**

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-S`'s proof (tex 2059–2127),
`eq:P08-vaLg`, `eq:P08-symbol-pays`, `eq:P08-sigma-deriv`, `eq:P08-T0`.
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier FieldTrace LandauDamping.Background MultiIndex GaussianSymbol
open scoped ENNReal ComplexConjugate

noncomputable section

variable {d : ℕ}

/-! ## `eq:P08-vaLg` with the symbol pushed through -/

/-- **`eq:P08-vaLg` after `T_{π_β}`** — `𝒮ᵒᵘᵗ`'s summand, split.

`eq:P08-vaLg` (item 71) reads `B(v^γ L g) = B(L w_γ) − ∑_j γ_j B(𝓕_{ε,j} w_{γ−e_j})`.  Applying the
symbol multiplier `T_{π_β}`, `π_β = ∂^β_η σ_ε`, gives

    T_{π_β} B(v^γ L g) = T_{π_β} B(L w_γ) − ∑_j γ_j T_{π_β} B(𝓕_{ε,j} w_{γ−e_j}) .

Two moves, both already in the repository.  `isMultCoeff_comm` turns `B(T_{π_β} u)` — which is what
`prop:P08-decomp` names as `ToutB β`, the weight applied to `Tout β` — into `T_{π_β}(B u)`, the form
`Main/Mismatch/Cores.lean` is stated at; that is the source's "`B` is a Fourier multiplier, hence
commutes with the symbol", **proved** rather than absorbed, exactly as `decomposition` proves it for
its `β = 0` term.  `IsMultCoeff.sub_finset_sum_smul` then applies the multiplier to the identity.

⚠️ **Item 71's *conclusion* is the hypothesis `hstep`, not its ~30 primitives.**  The composition
`decomposition_composed` performs stays compiler-checked because item 74 produces `hstep` from
`B_velocityMul_Lg_eq` itself; carrying the conclusion here keeps this module free of the `𝒟ₜ`
bundle, which it does not otherwise touch.

Regime: every `d`, `β`, `γ`, every `(ε, σ, lam, s)`, and any elements satisfying the coefficient
relations and `ass:P08-S`.  No estimate, no norm, no `ℝ≥0∞`. -/
theorem Tsymbol_velocityMul_Lg_split {ε σ lam s : ℝ} (β γ : Fin d → ℕ)
    (vγLg BvγLg TvγLg ToutB BLwγ TBLwγ : CylinderL2 d d)
    (BFw TBFw : Fin d → CylinderL2 d d)
    (hstep : BvγLg = BLwγ - ∑ j : Fin d, (γ j : ℂ) • BFw j)
    (hTvγLg : IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) vγLg TvγLg)
    (hBvγLg : IsWeightCoeff σ lam s vγLg BvγLg)
    (hToutB : IsWeightCoeff σ lam s TvγLg ToutB)
    (hTBLwγ : IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) BLwγ TBLwγ)
    (hTBFw : ∀ j, IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) (BFw j) (TBFw j))
    (hregBvγLg : ProfileSliceRegular d BvγLg) (hregBLwγ : ProfileSliceRegular d BLwγ)
    (hregBFw : ∀ j, ProfileSliceRegular d (BFw j))
    (hregToutB : ProfileSliceRegular d ToutB) (hregTBLwγ : ProfileSliceRegular d TBLwγ)
    (hregTBFw : ∀ j, ProfileSliceRegular d (TBFw j)) :
    ToutB = TBLwγ - ∑ j : Fin d, (γ j : ℂ) • TBFw j :=
  IsMultCoeff.sub_finset_sum_smul hstep (isMultCoeff_comm hTvγLg hBvγLg hToutB) hTBLwγ
    (fun j _ => hTBFw j) hregBvγLg hregBLwγ (fun j _ => hregBFw j) hregToutB hregTBLwγ
    (fun j _ => hregTBFw j)

/-! ## `𝒮ᵒᵘᵗ`'s `β`-summand -/

/-- **One `β`-summand of `𝒮ᵒᵘᵗ`** (tex 2059–2083).  With `γ` the multi-index at which
`eq:P08-vaLg` is spent (`γ = α − β` at the use site),

    (2π)^d |⟪B u_α, T_{π_β} B(v^γ L g)⟫|
      ≤ Σ^{(|β|)}·P·Γ_m²·⟨t⟩²·‖Aρ_ε(t)‖·𝖤(t)²·(1 + |γ|) .

`Tsymbol_velocityMul_Lg_split` splits the second slot into the transport term and the `d` field
terms; `abs_inner_symbol_transport_slot_two_le` bounds the first at `⟨t⟩²`,
`abs_inner_symbol_field_slot_two_le` bounds each of the rest at `⟨t⟩`, and the source's own
`⟨t⟩ ≤ ⟨t⟩²` (`one_le_jbr`) puts them on one footing.  The Leibniz coefficients `γ_j` sum to `|γ|`,
which is where `(1 + |γ|)` comes from.

The two weighted norms are converted by `lem:P08-vSeps-norm` (item 37) on the `S_ε`-side and by
`memLp_summable_and_mixedL2_weightMul_le_Efun` on the unregularized side; see the module docstring
on why the latter costs no `Γ_m`.

Regime: the module's, plus `|α| ≤ m`, `|γ| ≤ m` and `β ≠ 0` — the last is `eq:P08-symbol-pays`'s own
hypothesis and is false without it. -/
theorem abs_inner_symbol_Sout_summand_le {m : ℕ} {ε σ s lam C_W γW : ℝ} (hε : 0 < ε)
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (hE : Summable fun ℓ : Fin d → ℤ => ‖fieldSymbol W ρ ℓ‖)
    (hrho : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (β : Fin d → ℕ) (hβ : β ≠ 0) (α γ : Fin d → ℕ)
    (hα : α ∈ multiIndexLeDeg d m) (hγ : (∑ j, γ j) ≤ m)
    (f g uα Buα wγ Lwγ BLwγ TBLwγ ToutB : CylinderL2 d d)
    (Dtwγ wj Fw BFw TBFw : Fin d → CylinderL2 d d)
    -- ▸ `ass:P08-R`(Rb), `def:P08-Seps` and the `𝖤`-family's finiteness
    (hφ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff f k v‖))
    (hφm : ∀ k, AEStronglyMeasurable (fiberCoeff f k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hψ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff g k v‖))
    (hψm : ∀ k, AEStronglyMeasurable (fiberCoeff g k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSeps : ∀ (k : Fin d → ℤ) (ζ : EuclideanSpace ℝ (Fin d)),
      Background.srcFourier (fiberCoeff g k) ζ
        = ((sepsSymbol ε k ζ : ℝ) : ℂ) * Background.srcFourier (fiberCoeff f k) ζ)
    (hmemf : ∀ δ ∈ multiIndexLeDeg d m, ∀ k, MemLp (energyFamily σ lam s f δ k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumf : ∀ δ ∈ multiIndexLeDeg d m, Summable fun k =>
      fiberL2 (energyFamily σ lam s f δ) k ^ 2)
    -- ▸ the naming equations
    (hu : (uα : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial α p.2 * (f : Cylinder d d → ℂ) p)
    (hwγ : (wγ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial γ p.2 * (g : Cylinder d d → ℂ) p)
    (hwj : ∀ j, (wj j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial (γ - Pi.single j 1) p.2 * (g : Cylinder d d → ℂ) p)
    (hFw : ∀ j, (Fw j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) j
        * (wj j : Cylinder d d → ℂ) p)
    (hLwγ : (Lwγ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) j
        * (Dtwγ j : Cylinder d d → ℂ) p)
    -- ▸ the coefficient relations, and `eq:P08-vaLg` after the symbol
    (hBuα : IsWeightCoeff (σ + 1) lam s uα Buα)
    (hDtwγ : IsDtCoeff t wγ Dtwγ) (hBLwγ : IsWeightCoeff (σ + 1) lam s Lwγ BLwγ)
    (hBFw : ∀ j, IsWeightCoeff (σ + 1) lam s (Fw j) (BFw j))
    (hTBLwγ : IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) BLwγ TBLwγ)
    (hTBFw : ∀ j, IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) (BFw j) (TBFw j))
    (hsplit : ToutB = TBLwγ - ∑ j : Fin d, (γ j : ℂ) • TBFw j)
    -- ▸ `ass:P08-S`
    (hregBuα : ProfileSliceRegular d Buα)
    (hregDtwγ : ∀ j, ProfileSliceRegular d (Dtwγ j))
    (hregTBLwγ : ProfileSliceRegular d TBLwγ)
    (hregwj : ∀ j, ProfileSliceRegular d (wj j))
    (hregTBFw : ∀ j, ProfileSliceRegular d (TBFw j))
    -- ▸ measurability
    (hmeasu : ∀ k, Measurable (srcCoeffIntegral d d uα k))
    (hmeaswγ : ∀ k, Measurable (srcCoeffIntegral d d wγ k))
    (hmeaswj : ∀ (j : Fin d) (k : Fin d → ℤ), Measurable (srcCoeffIntegral d d (wj j) k)) :
    (2 * Real.pi) ^ d * ‖(inner ℂ Buα ToutB : ℂ)‖
      ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t ^ 2
          * streamNormA σ lam s t ρ * Efun m σ lam s f ^ 2 * (1 + (∑ j, γ j : ℝ)) := by
  classical
  have hPn : (0 : ℝ) ≤ Pconst d s σ C_W := Pconst_nonneg hC_W.le
  have hsA : (0 : ℝ) ≤ streamNormA σ lam s t ρ := streamNormA_nonneg _ _ _ _ _
  have hΓ1 : (1 : ℝ) ≤ GammaConst d m := one_le_GammaConst d m
  have hEf : (0 : ℝ) ≤ Efun m σ lam s f := Efun_nonneg _ _ _ _ _
  have hSig : (0 : ℝ) ≤ SigmaConst d (∑ j, β j) := SigmaConst_nonneg d _
  have hjb0 : (0 : ℝ) ≤ jbr t := (jbr_pos t).le
  have hjb1 : (1 : ℝ) ≤ jbr t := one_le_jbr t
  have hjbsq : jbr t ≤ jbr t ^ 2 := by nlinarith [hjb1, hjb0]
  have hc1 : (0 : ℝ) ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t ^ 2
      * streamNormA σ lam s t ρ :=
    mul_nonneg (mul_nonneg (mul_nonneg hSig hPn) (pow_nonneg hjb0 2)) hsA
  have hc2 : (0 : ℝ) ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t
      * streamNormA σ lam s t ρ :=
    mul_nonneg (mul_nonneg (mul_nonneg hSig hPn) hjb0) hsA
  set Z : ℝ := SigmaConst d (∑ j, β j) * Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t ^ 2
    * streamNormA σ lam s t ρ * Efun m σ lam s f ^ 2 with hZdef
  -- ▸ the `𝖤`-family at the unregularized slot, and `lem:P08-vSeps-norm` at the two others
  obtain ⟨hmemu, hsumu, hleu⟩ :=
    memLp_summable_and_mixedL2_weightMul_le_Efun σ lam s f uα hα hu hmemf hsumf
  have hleu' : mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uα))
      ≤ GammaConst d m * Efun m σ lam s f := le_trans hleu (le_mul_of_one_le_left hEf hΓ1)
  obtain ⟨hmemw, hsumw, hlew⟩ :=
    memLp_summable_and_mixedL2_weightMul_le_GammaConst_Efun hε γ hγ σ lam s f g wγ
      hφ hφm hψ hψm hSeps hmemf hsumf hwγ
  -- ▸ the transport term: `⟨t⟩²` already
  have hTr : (2 * Real.pi) ^ d * ‖(inner ℂ Buα TBLwγ : ℂ)‖ ≤ Z := by
    obtain ⟨-, -, -, hb⟩ :=
      abs_inner_symbol_transport_slot_two_le hε hσq hs0 hs1 hlam hC_W hγW S t ht W ρ hW β hβ
        uα Buα wγ Lwγ BLwγ TBLwγ Dtwγ hE hregDtwγ hDtwγ hLwγ hBLwγ hTBLwγ hBuα hregBuα
        hregTBLwγ hmeasu hmeaswγ hrho hmemu hsumu hmemw hsumw
    refine le_trans hb ?_
    calc SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t ρ
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uα))
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d wγ))
        ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t ρ
            * (GammaConst d m * Efun m σ lam s f)
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                (srcCoeffIntegral d d wγ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleu' hc1) (mixedL2_nonneg _)
      _ ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t ρ
            * (GammaConst d m * Efun m σ lam s f) * (GammaConst d m * Efun m σ lam s f) :=
          mul_le_mul_of_nonneg_left hlew
            (mul_nonneg hc1 (mul_nonneg (by linarith) hEf))
      _ = Z := by rw [hZdef]; ring
  -- ▸ the `d` field terms: `⟨t⟩`, bought up to `⟨t⟩²`
  have hFj : ∀ j : Fin d, (2 * Real.pi) ^ d * ‖(inner ℂ Buα (TBFw j) : ℂ)‖ ≤ Z := by
    intro j
    have hsubj : (∑ i, (γ - Pi.single j 1 : Fin d → ℕ) i) ≤ m :=
      le_trans (Finset.sum_le_sum fun i _ => Nat.sub_le (γ i) ((Pi.single j 1 : Fin d → ℕ) i)) hγ
    obtain ⟨hmemwj, hsumwj, hlewj⟩ :=
      memLp_summable_and_mixedL2_weightMul_le_GammaConst_Efun hε (γ - Pi.single j 1) hsubj
        σ lam s f g (wj j) hφ hφm hψ hψm hSeps hmemf hsumf (hwj j)
    obtain ⟨-, -, -, hb⟩ :=
      abs_inner_symbol_field_slot_two_le hε hσq hs0 hs1 hlam hC_W hγW S t ht W ρ hW β j
        uα Buα (wj j) (Fw j) (BFw j) (TBFw j) hE (hregwj j) (hFw j) (hBFw j) (hTBFw j) hBuα
        hregBuα (hregTBFw j) hmeasu (hmeaswj j) hrho hmemu hsumu hmemwj hsumwj
    refine le_trans hb ?_
    calc SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uα))
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                (srcCoeffIntegral d d (wj j)))
        ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
            * (GammaConst d m * Efun m σ lam s f)
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                (srcCoeffIntegral d d (wj j))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleu' hc2) (mixedL2_nonneg _)
      _ ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
            * (GammaConst d m * Efun m σ lam s f) * (GammaConst d m * Efun m σ lam s f) :=
          mul_le_mul_of_nonneg_left hlewj
            (mul_nonneg hc2 (mul_nonneg (by linarith) hEf))
      _ ≤ Z := by
          rw [hZdef]
          have hbase : (0 : ℝ) ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W
              * streamNormA σ lam s t ρ * (GammaConst d m * Efun m σ lam s f)
              * (GammaConst d m * Efun m σ lam s f) :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hSig hPn) hsA)
              (mul_nonneg (by linarith) hEf)) (mul_nonneg (by linarith) hEf)
          nlinarith [hbase, hjbsq]
  -- ▸ `eq:P08-vaLg` after the symbol, in the pairing
  have hinner : (inner ℂ Buα ToutB : ℂ)
      = (inner ℂ Buα TBLwγ : ℂ) - ∑ j : Fin d, (γ j : ℂ) * (inner ℂ Buα (TBFw j) : ℂ) := by
    rw [hsplit, inner_sub_right, inner_sum]
    exact congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => inner_smul_right _ _ _)
  have hnorm : ‖(inner ℂ Buα ToutB : ℂ)‖
      ≤ ‖(inner ℂ Buα TBLwγ : ℂ)‖
        + ∑ j : Fin d, (γ j : ℝ) * ‖(inner ℂ Buα (TBFw j) : ℂ)‖ := by
    have hs : ‖∑ j : Fin d, (γ j : ℂ) * (inner ℂ Buα (TBFw j) : ℂ)‖
        ≤ ∑ j : Fin d, (γ j : ℝ) * ‖(inner ℂ Buα (TBFw j) : ℂ)‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_natCast]
    rw [hinner]
    have := norm_sub_le (inner ℂ Buα TBLwγ : ℂ)
      (∑ j : Fin d, (γ j : ℂ) * (inner ℂ Buα (TBFw j) : ℂ))
    linarith
  have h2pi : (0 : ℝ) ≤ (2 * Real.pi) ^ d := by positivity
  have hmul : (2 * Real.pi) ^ d * ‖(inner ℂ Buα ToutB : ℂ)‖
      ≤ (2 * Real.pi) ^ d * ‖(inner ℂ Buα TBLwγ : ℂ)‖
        + ∑ j : Fin d, (γ j : ℝ) * ((2 * Real.pi) ^ d * ‖(inner ℂ Buα (TBFw j) : ℂ)‖) := by
    calc (2 * Real.pi) ^ d * ‖(inner ℂ Buα ToutB : ℂ)‖
        ≤ (2 * Real.pi) ^ d * (‖(inner ℂ Buα TBLwγ : ℂ)‖
            + ∑ j : Fin d, (γ j : ℝ) * ‖(inner ℂ Buα (TBFw j) : ℂ)‖) :=
          mul_le_mul_of_nonneg_left hnorm h2pi
      _ = (2 * Real.pi) ^ d * ‖(inner ℂ Buα TBLwγ : ℂ)‖
            + ∑ j : Fin d, (γ j : ℝ) * ((2 * Real.pi) ^ d
              * ‖(inner ℂ Buα (TBFw j) : ℂ)‖) := by
          rw [mul_add, Finset.mul_sum]
          exact congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => by ring)
  refine le_trans hmul ?_
  have hsum : ∑ j : Fin d, (γ j : ℝ) * ((2 * Real.pi) ^ d * ‖(inner ℂ Buα (TBFw j) : ℂ)‖)
      ≤ ∑ j : Fin d, (γ j : ℝ) * Z :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hFj j) (Nat.cast_nonneg (γ j))
  have hcollect : ∑ j : Fin d, (γ j : ℝ) * Z = (∑ j, γ j : ℝ) * Z := by
    rw [← Finset.sum_mul]
  have hring : Z * (1 + (∑ j, γ j : ℝ)) = Z + (∑ j, γ j : ℝ) * Z := by ring
  linarith [hTr, hsum, hcollect.le, hcollect.ge, hring.le, hring.ge]

/-! ## `𝒮ⁱⁿ`'s `β`-summand -/

/-- **One `β`-summand of `𝒮ⁱⁿ`** (tex 2110–2127).  With `δ` the multi-index of the unregularized
slot (`δ = α − β` at the use site),

    (2π)^d |⟪T_{π_β} B u_δ, B(v^α L g)⟫|
      ≤ Σ^{(|β|)}·P·Γ_m²·⟨t⟩²·‖Aρ_ε(t)‖·𝖤(t)²·(1 + |α|) .

The symbol sits in **slot one**, so the cores used are the slot-one pair; and `eq:P08-vaLg` splits
the *other* slot, where `inner` is linear, so its Leibniz coefficients `α_j` pass unconjugated and
the weight is `(1 + |α|)` — the source's own asymmetry with `𝒮ᵒᵘᵗ`, whose weight is `(1 + |α−β|)`.

Nothing is done to the symbol here: `hsplit` is `eq:P08-vaLg` at `γ = α` verbatim.

Regime: the module's, plus `|α| ≤ m`, `|δ| ≤ m` and `β ≠ 0`. -/
theorem abs_inner_symbol_Sin_summand_le {m : ℕ} {ε σ s lam C_W γW : ℝ} (hε : 0 < ε)
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (hE : Summable fun ℓ : Fin d → ℤ => ‖fieldSymbol W ρ ℓ‖)
    (hrho : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (β : Fin d → ℕ) (hβ : β ≠ 0) (α δ : Fin d → ℕ)
    (hα : (∑ j, α j) ≤ m) (hδ : δ ∈ multiIndexLeDeg d m)
    (f g uδ Buδ TinB wα Lwα BLwα BvaLg : CylinderL2 d d)
    (Dtwα wj Fw BFw : Fin d → CylinderL2 d d)
    -- ▸ `ass:P08-R`(Rb), `def:P08-Seps` and the `𝖤`-family's finiteness
    (hφ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff f k v‖))
    (hφm : ∀ k, AEStronglyMeasurable (fiberCoeff f k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hψ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff g k v‖))
    (hψm : ∀ k, AEStronglyMeasurable (fiberCoeff g k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSeps : ∀ (k : Fin d → ℤ) (ζ : EuclideanSpace ℝ (Fin d)),
      Background.srcFourier (fiberCoeff g k) ζ
        = ((sepsSymbol ε k ζ : ℝ) : ℂ) * Background.srcFourier (fiberCoeff f k) ζ)
    (hmemf : ∀ e ∈ multiIndexLeDeg d m, ∀ k, MemLp (energyFamily σ lam s f e k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumf : ∀ e ∈ multiIndexLeDeg d m, Summable fun k =>
      fiberL2 (energyFamily σ lam s f e) k ^ 2)
    -- ▸ the naming equations
    (hu : (uδ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial δ p.2 * (f : Cylinder d d → ℂ) p)
    (hwα : (wα : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial α p.2 * (g : Cylinder d d → ℂ) p)
    (hwj : ∀ j, (wj j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial (α - Pi.single j 1) p.2 * (g : Cylinder d d → ℂ) p)
    (hFw : ∀ j, (Fw j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) j
        * (wj j : Cylinder d d → ℂ) p)
    (hLwα : (Lwα : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) j
        * (Dtwα j : Cylinder d d → ℂ) p)
    -- ▸ the coefficient relations, and `eq:P08-vaLg` at `γ = α`
    (hBuδ : IsWeightCoeff (σ + 1) lam s uδ Buδ)
    (hTinB : IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) Buδ TinB)
    (hDtwα : IsDtCoeff t wα Dtwα) (hBLwα : IsWeightCoeff (σ + 1) lam s Lwα BLwα)
    (hBFw : ∀ j, IsWeightCoeff (σ + 1) lam s (Fw j) (BFw j))
    (hsplit : BvaLg = BLwα - ∑ j : Fin d, (α j : ℂ) • BFw j)
    -- ▸ `ass:P08-S`
    (hregTinB : ProfileSliceRegular d TinB)
    (hregDtwα : ∀ j, ProfileSliceRegular d (Dtwα j))
    (hregBLwα : ProfileSliceRegular d BLwα)
    (hregwj : ∀ j, ProfileSliceRegular d (wj j))
    (hregBFw : ∀ j, ProfileSliceRegular d (BFw j))
    -- ▸ measurability
    (hmeasu : ∀ k, Measurable (srcCoeffIntegral d d uδ k))
    (hmeaswα : ∀ k, Measurable (srcCoeffIntegral d d wα k))
    (hmeaswj : ∀ (j : Fin d) (k : Fin d → ℤ), Measurable (srcCoeffIntegral d d (wj j) k)) :
    (2 * Real.pi) ^ d * ‖(inner ℂ TinB BvaLg : ℂ)‖
      ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t ^ 2
          * streamNormA σ lam s t ρ * Efun m σ lam s f ^ 2 * (1 + (∑ j, α j : ℝ)) := by
  classical
  have hPn : (0 : ℝ) ≤ Pconst d s σ C_W := Pconst_nonneg hC_W.le
  have hsA : (0 : ℝ) ≤ streamNormA σ lam s t ρ := streamNormA_nonneg _ _ _ _ _
  have hΓ1 : (1 : ℝ) ≤ GammaConst d m := one_le_GammaConst d m
  have hEf : (0 : ℝ) ≤ Efun m σ lam s f := Efun_nonneg _ _ _ _ _
  have hSig : (0 : ℝ) ≤ SigmaConst d (∑ j, β j) := SigmaConst_nonneg d _
  have hjb0 : (0 : ℝ) ≤ jbr t := (jbr_pos t).le
  have hjb1 : (1 : ℝ) ≤ jbr t := one_le_jbr t
  have hjbsq : jbr t ≤ jbr t ^ 2 := by nlinarith [hjb1, hjb0]
  have hc1 : (0 : ℝ) ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t ^ 2
      * streamNormA σ lam s t ρ :=
    mul_nonneg (mul_nonneg (mul_nonneg hSig hPn) (pow_nonneg hjb0 2)) hsA
  have hc2 : (0 : ℝ) ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t
      * streamNormA σ lam s t ρ :=
    mul_nonneg (mul_nonneg (mul_nonneg hSig hPn) hjb0) hsA
  set Z : ℝ := SigmaConst d (∑ j, β j) * Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t ^ 2
    * streamNormA σ lam s t ρ * Efun m σ lam s f ^ 2 with hZdef
  -- ▸ the `𝖤`-family at the unregularized slot, and `lem:P08-vSeps-norm` at the two others
  obtain ⟨hmemu, hsumu, hleu⟩ :=
    memLp_summable_and_mixedL2_weightMul_le_Efun σ lam s f uδ hδ hu hmemf hsumf
  have hleu' : mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uδ))
      ≤ GammaConst d m * Efun m σ lam s f := le_trans hleu (le_mul_of_one_le_left hEf hΓ1)
  obtain ⟨hmemw, hsumw, hlew⟩ :=
    memLp_summable_and_mixedL2_weightMul_le_GammaConst_Efun hε α hα σ lam s f g wα
      hφ hφm hψ hψm hSeps hmemf hsumf hwα
  -- ▸ the transport term
  have hTr : (2 * Real.pi) ^ d * ‖(inner ℂ TinB BLwα : ℂ)‖ ≤ Z := by
    obtain ⟨-, -, -, hb⟩ :=
      abs_inner_symbol_transport_slot_one_le hε hσq hs0 hs1 hlam hC_W hγW S t ht W ρ hW β hβ
        uδ Buδ TinB wα Lwα BLwα Dtwα hE hregDtwα hDtwα hLwα hBLwα hBuδ hTinB hregTinB
        hregBLwα hmeasu hmeaswα hrho hmemu hsumu hmemw hsumw
    refine le_trans hb ?_
    calc SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t ρ
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uδ))
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d wα))
        ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t ρ
            * (GammaConst d m * Efun m σ lam s f)
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                (srcCoeffIntegral d d wα)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleu' hc1) (mixedL2_nonneg _)
      _ ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t ρ
            * (GammaConst d m * Efun m σ lam s f) * (GammaConst d m * Efun m σ lam s f) :=
          mul_le_mul_of_nonneg_left hlew
            (mul_nonneg hc1 (mul_nonneg (by linarith) hEf))
      _ = Z := by rw [hZdef]; ring
  -- ▸ the `d` field terms
  have hFj : ∀ j : Fin d, (2 * Real.pi) ^ d * ‖(inner ℂ TinB (BFw j) : ℂ)‖ ≤ Z := by
    intro j
    have hsubj : (∑ i, (α - Pi.single j 1 : Fin d → ℕ) i) ≤ m :=
      le_trans (Finset.sum_le_sum fun i _ => Nat.sub_le (α i) ((Pi.single j 1 : Fin d → ℕ) i)) hα
    obtain ⟨hmemwj, hsumwj, hlewj⟩ :=
      memLp_summable_and_mixedL2_weightMul_le_GammaConst_Efun hε (α - Pi.single j 1) hsubj
        σ lam s f g (wj j) hφ hφm hψ hψm hSeps hmemf hsumf (hwj j)
    obtain ⟨-, -, -, hb⟩ :=
      abs_inner_symbol_field_slot_one_le hε hσq hs0 hs1 hlam hC_W hγW S t ht W ρ hW β j
        uδ Buδ TinB (wj j) (Fw j) (BFw j) hE (hregwj j) (hFw j) (hBFw j) hBuδ hTinB
        hregTinB (hregBFw j) hmeasu (hmeaswj j) hrho hmemu hsumu hmemwj hsumwj
    refine le_trans hb ?_
    calc SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uδ))
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                (srcCoeffIntegral d d (wj j)))
        ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
            * (GammaConst d m * Efun m σ lam s f)
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                (srcCoeffIntegral d d (wj j))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleu' hc2) (mixedL2_nonneg _)
      _ ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
            * (GammaConst d m * Efun m σ lam s f) * (GammaConst d m * Efun m σ lam s f) :=
          mul_le_mul_of_nonneg_left hlewj
            (mul_nonneg hc2 (mul_nonneg (by linarith) hEf))
      _ ≤ Z := by
          rw [hZdef]
          have hbase : (0 : ℝ) ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W
              * streamNormA σ lam s t ρ * (GammaConst d m * Efun m σ lam s f)
              * (GammaConst d m * Efun m σ lam s f) :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hSig hPn) hsA)
              (mul_nonneg (by linarith) hEf)) (mul_nonneg (by linarith) hEf)
          nlinarith [hbase, hjbsq]
  -- ▸ `eq:P08-vaLg` in slot two, where `inner` is linear
  have hinner : (inner ℂ TinB BvaLg : ℂ)
      = (inner ℂ TinB BLwα : ℂ) - ∑ j : Fin d, (α j : ℂ) * (inner ℂ TinB (BFw j) : ℂ) := by
    rw [hsplit, inner_sub_right, inner_sum]
    exact congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => inner_smul_right _ _ _)
  have hnorm : ‖(inner ℂ TinB BvaLg : ℂ)‖
      ≤ ‖(inner ℂ TinB BLwα : ℂ)‖
        + ∑ j : Fin d, (α j : ℝ) * ‖(inner ℂ TinB (BFw j) : ℂ)‖ := by
    have hs : ‖∑ j : Fin d, (α j : ℂ) * (inner ℂ TinB (BFw j) : ℂ)‖
        ≤ ∑ j : Fin d, (α j : ℝ) * ‖(inner ℂ TinB (BFw j) : ℂ)‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_natCast]
    rw [hinner]
    have := norm_sub_le (inner ℂ TinB BLwα : ℂ)
      (∑ j : Fin d, (α j : ℂ) * (inner ℂ TinB (BFw j) : ℂ))
    linarith
  have h2pi : (0 : ℝ) ≤ (2 * Real.pi) ^ d := by positivity
  have hmul : (2 * Real.pi) ^ d * ‖(inner ℂ TinB BvaLg : ℂ)‖
      ≤ (2 * Real.pi) ^ d * ‖(inner ℂ TinB BLwα : ℂ)‖
        + ∑ j : Fin d, (α j : ℝ) * ((2 * Real.pi) ^ d * ‖(inner ℂ TinB (BFw j) : ℂ)‖) := by
    calc (2 * Real.pi) ^ d * ‖(inner ℂ TinB BvaLg : ℂ)‖
        ≤ (2 * Real.pi) ^ d * (‖(inner ℂ TinB BLwα : ℂ)‖
            + ∑ j : Fin d, (α j : ℝ) * ‖(inner ℂ TinB (BFw j) : ℂ)‖) :=
          mul_le_mul_of_nonneg_left hnorm h2pi
      _ = (2 * Real.pi) ^ d * ‖(inner ℂ TinB BLwα : ℂ)‖
            + ∑ j : Fin d, (α j : ℝ) * ((2 * Real.pi) ^ d
              * ‖(inner ℂ TinB (BFw j) : ℂ)‖) := by
          rw [mul_add, Finset.mul_sum]
          exact congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => by ring)
  refine le_trans hmul ?_
  have hsum : ∑ j : Fin d, (α j : ℝ) * ((2 * Real.pi) ^ d * ‖(inner ℂ TinB (BFw j) : ℂ)‖)
      ≤ ∑ j : Fin d, (α j : ℝ) * Z :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hFj j) (Nat.cast_nonneg (α j))
  have hcollect : ∑ j : Fin d, (α j : ℝ) * Z = (∑ j, α j : ℝ) * Z := by
    rw [← Finset.sum_mul]
  have hring : Z * (1 + (∑ j, α j : ℝ)) = Z + (∑ j, α j : ℝ) * Z := by ring
  linarith [hTr, hsum, hcollect.le, hcollect.ge, hring.le, hring.ge]

end

end LandauDamping.Nonlinear
