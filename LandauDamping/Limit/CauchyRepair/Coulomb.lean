import LandauDamping.Limit.CauchyRepair.UniqWitness
import LandauDamping.Volterra.Resolvent.Perturbative.Witness

/-!
# `thm:P15a-uniqueness` at the three-dimensional Coulomb exponent

The uniqueness class `Limit.UnregClass` used to carry, as a field, the finiteness side condition
`hside : d/2 < q_0 + γ_W − N` of `bareFieldCoeff_mode_sum_le` read at the commutator group's data
order `P_w := q_0`. Together with the class's own integer-order bookkeeping
`hN : (N : ℝ) = q_0 + 1` that condition is exactly

    γ_W > d/2 + 1 ,

so at `d = 3`, `γ_W = 1` — the Coulomb exponent — it says `1 > 2.5` and **the class was
uninhabitable**: `thm:P15a-uniqueness` was vacuous at the physically central case, and had been for
a packet, precisely because nobody instantiated it there.

The repair (P19 Layer B) reads the same condition at the landed intermediate order
`P_w := p_mid = q_0 + d + 1` (`eq:P15-pmid`), where it is `d/2 < d + γ_W` — true in every dimension
for every `γ_W ≥ 1`, with no hypothesis. It is therefore no longer a field but the theorem
`Limit.hside_pmidOf`, and the class controls `X_mid` (`def:P15-Xmid`) instead of one Sobolev order
above `q_0`.

## What this file is for

`Limit.unreg_uniqueness_coulomb` is an **actual instantiation** at `d = 3`, `q_0 = 4`, `N = 5`,
`γ_W = 1`, `C_W = ¼` — not a remark, not a `True`-valued placeholder. That is the only check of the
repair that cannot rot: the vacuity was invisible for a packet because no declaration in the
repository named those parameters. Here `p_mid = pmidOf 4 3 = 8`, so the deleted `hside` would have
read `1.5 < 8 + 1 − 5 = 4` ✓ where at `P_w := q_0 = 4` it read `1.5 < 4 + 1 − 5 = 0` ✗.

`Limit.unreg_uniqueness_no_gamma_threshold` re-exports the arithmetic under the name a later reader
will grep for, with the negative claim in its docstring.

## Disclosure — what this does and does not establish

`Volterra.Resolvent.witnessPotential` is a witness for the **hypothesis set** `ass:P00-potential` at
`C_W = ¼`, `γ_W = 1` *with equality*; it is **not** the physical Coulomb/Poisson potential at this
repository's normalization (`Perturbative/Witness.lean`'s own module docstring says so, and
`_formalization/deferrals.yaml#MATH-P07-maxwellian` is open). What this file establishes is that the
class's exponent conditions no longer exclude `γ_W = 1` at `d = 3` — which is exactly and only what
the vacuity finding was about. The datum `b`/`f0` is threaded from hypotheses, as in
`Limit.unreg_uniqueness_nonvacuous`, so this is not the all-zero degeneracy either.

## Interval and regime

`d = 3` exactly; `q_0 = 4` (the canonical admissible choice `q_0 := d + 1`); `N = 5`; `γ_W = 1`;
`C_W = ¼`; every horizon `T ≥ 0` and every size `M`; no `ε` anywhere.

## Source

Inhabitation certificate; no source label of its own. The theorem it certifies is
`thm:P15a-uniqueness` (`IntakeTex/P15a_cauchy_repair_pedantic.tex`), through
`Limit.unreg_uniqueness_nonvacuous`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

/-! ## The arithmetic, twice -/

/-- `p_mid = 8` at the parameters of `Limit.unreg_uniqueness_coulomb`. -/
theorem pmidOf_four_three : pmidOf (4 : ℝ) 3 = 8 := by
  rw [pmidOf]; norm_num

/-- **No threshold on `γ_W` beyond `1 ≤ γ_W` survives in `Limit.UnregClass`.**

The class's applied commutator estimate reads `bareFieldCoeff_mode_sum_le`'s finiteness side
condition at the intermediate order `p_mid = q_0 + d + 1`, where it is `d/2 < d + γ_W` and holds
unconditionally. `Limit.hside_pmidOf` is the same statement; this is the name a reader looking for
the *absence* of a Coulomb obstruction will search for.

⚠ **Claims absent:** there is no hypothesis of the form `γ_W > d/2 + 1`, or any other lower bound on
`γ_W` beyond `hgam : 1 ≤ γ_W`, anywhere in `Limit.UnregClass`, `Limit.unreg_lin_pairing_le`,
`Limit.unreg_cauchy_stability` or `Limit.unreg_uniqueness`. The superseded `P_w := q_0` form of the
side condition imposed exactly that, and it is what P19 Layer B deleted. -/
theorem unreg_uniqueness_no_gamma_threshold {d : ℕ} {q0 gamma : ℝ} {N : ℕ}
    (hN : (N : ℝ) = q0 + 1) (hgam : 1 ≤ gamma) :
    (d : ℝ) / 2 < pmidOf q0 d + gamma - (N : ℝ) :=
  hside_pmidOf hN hgam

/-! ## The witness potential's conjugate symmetry -/

/-- `Ŵ(−k) = conj(Ŵ(k))` for the witness potential: it is a nonnegative real multiple of
`|k|^{-2}`, and `|·|` is even. This is `GATE-B(β)`'s `hWconj` for
`Volterra.Resolvent.witnessPotential`, which `ass:P00-potential` alone does not supply
(`MATH-P08-Wreal`). -/
theorem witnessPotential_conj {d : ℕ} (k : LatticeVec d) :
    Volterra.Resolvent.witnessPotential d (-k)
      = (starRingEnd ℂ) (Volterra.Resolvent.witnessPotential d k) := by
  have hk : latticeNorm (-k) = latticeNorm (d := d) k := by
    rw [latticeNorm, latticeNorm]
    have hlin : latticeToEuclidean (-k) = -latticeToEuclidean (d := d) k := by
      refine PiLp.ext fun i => ?_
      simp
    rw [hlin, norm_neg]
  rw [Volterra.Resolvent.witnessPotential_apply, Volterra.Resolvent.witnessPotential_apply, hk,
    Complex.conj_ofReal]

/-! ## The instantiation certificate -/

/-- **`thm:P15a-uniqueness` covers three-dimensional Coulomb.**

At `d = 3`, `q_0 = 4`, `N = 5`, `γ_W = 1`, `C_W = ¼` and `Ŵ = Volterra.Resolvent.witnessPotential 3`
— the exponent `γ_W = 1` being the Coulomb one, and the witness satisfying `ass:P00-potential`
*with equality* there — every hypothesis of `Limit.unreg_uniqueness` is simultaneously satisfiable
on a family with one free parameter, and the theorem's conclusion is obtained by applying
`Limit.unreg_uniqueness_nonvacuous`, not by restating it.

The deleted field `hside` would have read `1.5 < pmidOf 4 3 + 1 − 5 = 4` ✓ here, and
`1.5 < 4 + 1 − 5 = 0` ✗ at the superseded data order `P_w := q_0`. That gap is the whole content of
the P19 Layer B repair.

Faithfulness: exact (inhabitation; no source label). See the module docstring for the disclosure
that `witnessPotential` is a hypothesis-set witness and not the physical Coulomb potential at this
repository's normalization. -/
theorem unreg_uniqueness_coulomb (P : LDParameters 3) {T M : ℝ} (hT0 : 0 ≤ T)
    (hq : 3 < 2 * Nat.floor P.m)
    (b f0 : (Fin 3 → ℕ) → MixedCoeffField 3 3)
    (hbvel : IsVelocityMomentFamily b)
    (hbmeas : ∀ α : Fin 3 → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α)) (coeffMeasure 3 3))
    (hbhom : ∀ (α : Fin 3 → ℕ) (k : LatticeVec 3), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin 3), b α k η = 0)
    (hbconj : ∀ (k : LatticeVec 3) (η : EuclideanSpace ℝ (Fin 3)),
      b 0 (-k) (-η) = (starRingEnd ℂ) (b 0 k η))
    (hbreg : ∀ m : LatticeVec 3, ContDiff ℝ ∞ (fun ζ : X 3 => b 0 m (xToEuclidean ζ)))
    (hbS3 : ∀ k : LatticeVec 3, S3RegX (Nat.floor P.m) (fun ζ : X 3 =>
      ((sobolevGevreyWeight 4 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * b 0 k (xToEuclidean ζ)))
    (hbS3mid : ∀ k : LatticeVec 3, S3RegX (Nat.floor P.m) (fun ζ : X 3 =>
      ((sobolevGevreyWeight (pmidOf 4 3) 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * b 0 k (xToEuclidean ζ)))
    (hbL2 : ∀ k : LatticeVec 3, ∀ α ∈ multiIndexLeDeg 3 (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin 3) =>
        (sobolevGevreyWeight (pmidOf (uniqSigma 4 3) 3) 0 0 k ξ * ‖b α k ξ‖) ^ 2))
    (hbfin : ∀ α ∈ multiIndexLeDeg 3 (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (pmidOf (uniqSigma 4 3) 3))
        (mixedCoeffUncurry (b α)) ≠ ⊤)
    (hbbound : xmidNorm P (uniqSigma 4 3) (fun α => mixedCoeffUncurry (b α)) ≤ M)
    (hf0vel : IsVelocityMomentFamily f0)
    (hf0hom : ∀ (α : Fin 3 → ℕ) (k : LatticeVec 3), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin 3), f0 α k η = 0)
    (hf0meas : ∀ α : Fin 3 → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (f0 α)) (coeffMeasure 3 3))
    (hf0fin : ∀ α ∈ multiIndexLeDeg 3 (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (pmidOf 4 3)) (mixedCoeffUncurry (f0 α)) ≠ ⊤)
    (hf0bound : xmidNorm P 4 (fun α => mixedCoeffUncurry (f0 α)) ≤ M)
    (hf0reg : ∀ m : LatticeVec 3, ContDiff ℝ ∞ (fun ζ : X 3 => f0 0 m (xToEuclidean ζ)))
    (hf0L2 : ∀ k : LatticeVec 3, ∀ α ∈ multiIndexLeDeg 3 (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin 3) =>
        (sobolevGevreyWeight (pmidOf (4 + 1) 3) 0 0 k ξ * ‖f0 α k ξ‖) ^ 2)) :
    ∃ (U : UnregProfileSolution P (Volterra.Resolvent.witnessPotential 3))
      (CU : UnregClass P (Volterra.Resolvent.witnessPotential 3) 4 T M (1 / 4) 1 5 U)
      (_L : UnregDiffLicense P (Volterra.Resolvent.witnessPotential 3) 4 T U U),
      U.a = (fun _ => b) ∧ U.f0 = f0
      ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg 3 (Nat.floor P.m),
          HasDerivAt (fun s => sobolevNormQ 4 (mixedCoeffUncurry ((U.a s - U.a s) α)) ^ 2)
            (2 * (coeffPairing (sobolevMulCoeff 4 ((U.a t - U.a t) α))
                  (sobolevMulCoeff 4 (unregDiffRhs (Volterra.Resolvent.witnessPotential 3) t
                    (U.a t) (U.a t) U.f0 α))).re) t)
      ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg 3 (Nat.floor P.m),
          mixedCoeffUncurry (U.a t α) =ᵐ[coeffMeasure 3 3] mixedCoeffUncurry (U.a t α) := by
  have hsig : ((3 : ℕ) : ℝ) < P.sigma := dim_lt_sigma P
  have hq0 : q0Admissible P (4 : ℝ) := by
    refine ⟨by norm_num, ?_⟩
    have : (3 : ℝ) < P.sigma := by exact_mod_cast hsig
    linarith
  have hN : ((5 : ℕ) : ℝ) = (4 : ℝ) + 1 := by norm_num
  have hCW : (0 : ℝ) < 1 / 4 := by norm_num
  have hgam : (1 : ℝ) ≤ 1 := le_rfl
  have hW : ∀ k : LatticeVec 3, k ≠ 0 →
      ‖Volterra.Resolvent.witnessPotential 3 k‖
        ≤ (1 / 4 : ℝ) * latticeNorm k ^ (-(1 + (1 : ℝ))) :=
    fun k _ => le_of_eq (Volterra.Resolvent.norm_witnessPotential k)
  exact unreg_uniqueness_nonvacuous P (Volterra.Resolvent.witnessPotential 3) (T := T) (M := M)
    hT0 hq hq0 hN hCW hgam hW (fun k => witnessPotential_conj k) b f0 hbvel hbmeas hbhom hbconj
    hbreg hbS3 hbS3mid hbL2 hbfin hbbound hf0vel hf0hom hf0meas hf0fin hf0bound hf0reg hf0L2

end Limit

end LandauDamping
