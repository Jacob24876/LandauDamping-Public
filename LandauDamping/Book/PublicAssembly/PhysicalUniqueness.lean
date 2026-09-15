import LandauDamping.Book.PublicAssembly.Existence
import LandauDamping.Book.PublicAssembly.PhysicalUniquenessOn
import LandauDamping.Physical.EquilibriumDilation

/-!
# Item 20.5 — textbook uniqueness of the constructed Vlasov solution

The public face of the physical uniqueness clause.  It asserts, with **no coefficient-space
vocabulary in the uniqueness conjunct**, that the constructed solution is the *only* classical
solution of the literal Vlasov equation in the physical class with the same initial datum:

    ∀ K L, floors ≤ (K,L) → ∀ T₁ > T, ∀ F' n₀, PhysicalCompetitor W T₁ K L n₀ f⁰ F' →
      (∀ x v, F'(0,x,v) = F(0,x,v)) →
      ∀ t ∈ [0,T], ∀ x v, F'(t,x,v) = F(t,x,v) .

The competitor `F'` is **arbitrary**: `Limit.PhysicalCompetitor` is `cleanLD.tex`'s own bundle of
classical-solution hypotheses — periodicity, `C¹` on the half-open horizon, real-valuedness,
`H^K_L` membership with a continuous norm, a continuous density, conserved mass, and the pointwise
equation at the density's own field.  Nothing about Fourier coefficients, Gevrey radii, smallness,
or the `ε`-regularization appears in it.

`K`, `L` and the competitor's horizon `T₁` are quantified **inside** the existential, so this is
one function `F` that is unique against competitors of *every* regularity level at or above the
floors and on *every* horizon beyond `T` — not one `F` per regularity level.  That is a
strengthening of the blueprint's binder shape, which put `K`, `L`, `T₁` outside; it costs nothing,
because the constructed solution is produced before they are read.

## Item 20.6 — the zero-leak audit of the uniqueness conjunct

Run against the **pretty printer's output**, not against this source text — `AGENTS.md`: a check
built from the same assumption as the change cannot falsify it.  The command is

    #check @LandauDamping.Limit.exists_physicalVlasovSolution_unique

and the uniqueness conjunct it prints is, verbatim,

    ∀ (K L : ℕ), physClassFloorK d ≤ K → physClassFloorL d ≤ L → ∀ (T1 : ℝ), T < T1 →
      ∀ (F' : ℝ → Geometry.X d → EuclideanSpace ℝ (Fin d) → ℂ) (n0 : ℂ),
      PhysicalCompetitor W T1 K L n0 g0 F' →
      (∀ (x : Geometry.X d) (v : EuclideanSpace ℝ (Fin d)), F' 0 x v = F 0 x v) →
      ∀ t ∈ Set.Icc 0 T,
        ∀ (x : Geometry.X d) (v : EuclideanSpace ℝ (Fin d)), F' t x v = F t x v

Fifteen forbidden tokens were grepped over that printed substring on 2026-09-12, and **re-run on
the same day against the statement as amended by the pinning repair below** — the amendment is in
the pinning half, so the conjunct above is unchanged, but the grep was redone rather than assumed.
**All fifteen are absent**: `MixedCoeffField`, `CoeffIndex`, `coeffMeasure`, `EpsilonLimitSetup`,
`EpsilonLimitEquationSetup`, `UnregClass`, `UnregProfileSolution`, `HkmSolution`,
`limitCoeffRep`, `limitMomentRep`, `profileReconstruction`, `physicalField`, `coeff`, `Coeff`,
`LatticeVec`.

`LatticeVec` is absent from the uniqueness conjunct, and in fact from the whole conclusion —
counted on the printer's output, it occurs **three** times in the statement and **zero** times
after the conclusion's leading `∃ S,`.  It survives only in the **types of the binders `W`, `hW`
and `hWconj`** far above, because
`cleanLD.tex` states the kernel hypothesis as `|Ŵ(k)| ≤ C_w|k|^{-2}` over the dual lattice; that
occurrence is shared with the existence clause and inherited from the landed
`Limit.thm_MV_public`.  It is item 16's, not this one's.

**One name the pinning half does carry, deliberately: `Limit.HasMixedGevreyDecay`.**  The second
conjunct is `∃ C lam sig, ∀ t ∈ Set.Icc 0 T, HasMixedGevreyDecay (b t) C lam sig` — a
coefficient-space *class* predicate, in the half 20.6 exempts.  The next section is why it is
there and why nothing smaller will do.

**What the audit deliberately does NOT cover, and why the existence half keeps its vocabulary.**
`profileReconstruction` appears in the pinning conjuncts and in the initial-datum conjunct, and
`physicalField` appears in the Vlasov conjunct.  Those are the blueprint's own exemption: item
20.5 says the Vlasov clause is copied verbatim "including its `physicalField W (limitCoeffRep t)`
spelling, and is therefore *not* part of the uniqueness clause's vocabulary audit (20.6)", and the
datum-side leak is item 17's (`MATH-R10-datum-physical-bridge`).

That exemption is not a loophole; it is load-bearing.  **An earlier draft of this theorem
existentially quantified the field as a bare `Efield : ℝ → X d → Fin d → ℂ` with nothing relating
it to `F`, and that was a real weakening**: with `Efield` free and occurring in no other conjunct,
the Vlasov clause asserted only that `F` solves *some* linear transport equation with a
velocity-independent drift, and `W` disappeared from the existence half of the conclusion
entirely — the theorem then demanded the self-consistent field of the *competitor* while asserting
nothing about the field of the *constructed solution*.  That is not what `cleanLD.tex`'s
classical-solution definition says, and buying a cleaner token list at that price would have been
the wrong trade.

## Exactly what ties the field to `F`, and exactly what does not

Read this before strengthening or quoting the Vlasov conjunct; the trap below is easy to fall into
twice.

* The reconstruction conjunct sees `b t` **only through an integral in the velocity frequency**:
  `Limit.profileReconstruction (b t) z v = velocitySynthesis (latticeProfile (b t) z) v`, so it
  constrains `b t` only up to equality almost everywhere in `η`.
* `Limit.physicalField W (b t)` sees `b t` **only at the countably many points `t · k`**:
  `Limit.bareTrace (b t) t k = b t k (t • latticeToEuclidean k)`, one value per lattice mode.

A countable set is Lebesgue-null at `1 ≤ d`.  So the reconstruction conjunct **alone does not
determine the field**: adding to `b t` the indicator of the set `{t · k : k}` changes no
reconstruction and changes every `bareTrace`.

**Continuity of the fibres alone does not fix it either — that is the second trap, and it is
sharper than the first.**  `Limit.latticeProfile` is a `tsum` over the *infinite* lattice, so it
falls back on Mathlib's junk value `0` on any family that is not summable.  Take the constant
family `fun _ _ => (1 : ℂ)`.  Every fibre is a constant function, hence continuous; but
`‖fourierMode k z‖ = fourierModeNormalization d` is a nonzero constant independent of `k`
(`FieldTrace.norm_fourierMode`), so the lattice series is not summable and its
`profileReconstruction` is identically `0` — indistinguishable, under the reconstruction conjunct,
from the zero family — while `bareTrace (fun _ _ => 1) t k = 1 ≠ 0` by `rfl`.  A bare
`∀ k, Continuous (b t k)` conjunct admits that family and the field is again unconstrained.

The structural reason is visible in the reconstruction argument itself:
`Limit.continuous_latticeProfile_freq` closes by `continuous_tsum` from **two** inputs — the
fibre continuity `h.fiber_cont` *and* the summable Gevrey majorant `h.summable_latticeTermBound`
with `h.norm_latticeTerm_le`.  Extracting only `fiber_cont` from the decay class drops precisely
the half that makes the series converge.

**That is why the statement carries the whole predicate**,
`∃ C lam sig, ∀ t ∈ Set.Icc 0 T, HasMixedGevreyDecay (b t) C lam sig`.  It supplies the majorant
and the fibre continuity together, excludes both families above, and is exactly the law the
`ε`-limit's own representative satisfies — which is also why the parent
`Limit.exists_publicVlasovSolution` never needed to state it: its `D` carries the law, and
eliminating `D` from the conclusion is what loses it.

**The three constants are bound outside the time binder, and that is not cosmetic.**  `AGENTS.md`
requires constants uniform in what they are uniform in (`∃ C, ∀ t`, never `∀ t, ∃ C`), and here
the uniform form is simply true: the discharge is
`Limit.EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep_horizon`, whose triple
`(gevreySupConst d P 0 D.M, lam P D.T, P.s)` is `t`-free.  The per-time lemma
`hasMixedGevreyDecay_limitCoeffRep` produces a pair that moves with `t` and would state strictly
less at no saving.  The bound variable is named `sig` rather than `s` so that the printed
statement cannot be misread as sharing the theorem's own Gevrey exponent `s`.

**What is still not asserted**, and it is inherited rather than introduced here: that
`Limit.physicalField W (b t)` is `F`'s **own** field, i.e. `∇W ∗ (ρ_F − n₀)` for `ρ_F = ∫F dv`.
That reading needs `∫F dv = physicalDensity`, whose velocity-integrability hypotheses are
`MATH-R8-velocity-integrability`; `Limit.EpsilonLimitEquationSetup.classicalSolution`'s own
docstring records the same limitation in the same words.  A reader who wants only the displayed
PDE at the displayed field owes nothing; a reader who wants the interpretive claim owes that
register entry.

A **different** question, raised by the closing audit and deliberately left open here: whether the
pinning conjuncts determine `b` *uniquely* given `F`.  They would if a mixed-Gevrey family were
determined by its reconstruction, which is ordinary Fourier uniqueness on a family the decay class
already makes absolutely summable in `k` and integrable in `η` — so it looks reachable on its own
and **not** owned by `MATH-R8-velocity-integrability`, whose content is the different identity
`∫F dv = physicalDensity`.  Unverified either way; nothing in this file depends on the answer,
because the theorem asserts a *pair* `(F, b)` and the Vlasov conjunct's field is built from the
`b` it exhibits.

## What is inherited and what is new

The theorem calls `Limit.exists_publicVlasovSolution` and inherits **that theorem's** recorded
counts (not `Limit.thm_MV_public`'s, which are a different, only partly overlapping list): the
narrowed exponent range `s ∈ (1/3,1)` (locked decision 11), the strengthened moment order
`m > d + 4` (locked decision 13), a single horizon `T` rather than "every `T > 0`", the carried
hypothesis classes, and the coefficient-spelled initial datum.  It further inherits item 19.32's
three recorded divergences and `MATH-P15a-uniqueness-assembly`'s open residuals through item 20.2.

**Two counts of its own, on the uniqueness clause, and they are the largest ones here.**

* **GATE U1's strengthened `(k, ℓ)` admissibility.**  `Limit.physClassFloorK d = 5d+6` and
  `Limit.physClassFloorL d = 2d+4` against `cleanLD.tex`'s `k > d/2+1`, `ℓ > d/2`.  At `d = 3`
  that is `k ≥ 21`, `ℓ ≥ 10` against the source's `k ≥ 3`, `ℓ ≥ 2`.  This is precisely *which
  competitors the clause covers*, so it is the single largest narrowing in the statement; it is
  forced by the internal order the landed coefficient uniqueness spends
  (`DEBT-R9-class-order-enlargement`) and is owned by `MATH-R10-physical-class-order`.
* **Item 19.31's two counts on `Limit.PhysicalCompetitor`**: `hreal` (the `ℂ`-valued carrier makes
  real-valuedness an added hypothesis rather than a consequence of the type) and the
  `ContDiff ℝ K` conjunct of `Limit.MemPhysHkEll`, which the source's `H^k_ℓ` does not ask for
  (GATE U4-a).

It also adds two binders the source's sentence does not name:

* `hM0n : d + 3 ≤ M0` — the equilibrium's analytic moment order must reach the uniqueness moment
  range `2·momentTraceOrder d`, which the landed `hM0 : d/2 + 1 < M0` does not guarantee.  It
  constrains the *equilibrium datum*, not the competitor.
* `hg0real` — the equilibrium is real-valued.  `cleanLD.tex` has this by the type of a
  distribution function; the Lean carrier is `ℂ`-valued, so it is stated.

and it takes the equilibrium in the dilated spelling `Limit.velocityDilate g0`, which is what makes
the equilibrium summand of the constructed solution literally `g0` rather than a `2π`-rescaling of
it (`MATH-R10-competitor-coefficient-convention`).

## Interval and regime

`t ∈ Set.Icc 0 T` with `0 ≤ T`, the competitor on `[0, T₁)` for an arbitrary `T₁ > T`; class
floors `physClassFloorK d ≤ K`, `physClassFloorL d ≤ L` at an arbitrary `K`, `L`; `1 ≤ d`; the
landed public parameter window plus `d + 3 ≤ M0`.

## Fidelity

Blueprint item 20.5, label `thm:MV`.  **weaker** — see the counts above.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ComplexConjugate

noncomputable section

variable {d : ℕ}

/-- **Item 20.5 — the constructed solution is the unique classical solution in the physical
class.**

Regime: as the module docstring.  The uniqueness conjunct carries no coefficient-space vocabulary;
item 20.6's table is the audit. -/
theorem exists_physicalVlasovSolution_unique {s lam0 lam1 lam2 : ℝ} {M0 m : ℕ}
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ)) (hM0n : d + 3 ≤ M0) (hm : (d : ℝ) + 4 < (m : ℝ))
    {P : LDParameters d}
    (hP : P = publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm)
    {C_W delta0 T Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hCW : 0 < C_W) (hT0 : 0 ≤ T)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    (g0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hg0real : ∀ v : EuclideanSpace ℝ (Fin d), conj (g0 v) = g0 v)
    (hfinL2 : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate g0)))
    (hmom : physicalMomentSum M0 lam0
      (analyticMomentFamilyOfSchwartz (velocityDilate g0)) ≤ delta0)
    (hdelta0 : delta0 ≤ bridgeDelta0 d (publicQ M0) (publicLamEq lam0 lam1) C_W)
    {f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (MD : MomentData d ((d : ℝ) + 1) Sf0 Sin
      (analyticMomentFamilyOfSchwartz (velocityDilate g0)) f_in)
    (GD : GevData d P Gf0 Gin (analyticMomentFamilyOfSchwartz (velocityDilate g0)) f_in)
    (hf0conj : conjRefl (analyticMomentFamilyOfSchwartz (velocityDilate g0) 0)
      = analyticMomentFamilyOfSchwartz (velocityDilate g0) 0)
    (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ S : ∀ eps : ℝ, RegProfileSolution P eps W,
      ∀ M : ℝ,
        (∀ eps : ℝ, 0 < eps → RegClassResidual P eps W ((d : ℝ) + 1) T M (S eps)) →
        ∃ (F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ)
          (b : ℝ → MixedCoeffField d d),
          -- `F` is the equilibrium plus the free-transport pullback of `b`'s reconstruction.
          -- Without this conjunct the equation below would say only that `F` solves *some* linear
          -- transport equation with a velocity-independent drift.
          (∀ (t : ℝ) (x : X d) (v : EuclideanSpace ℝ (Fin d)),
              F t x v = g0 v
                + (fourierModeNormalization d : ℂ)⁻¹
                    * profileReconstruction (b t) (x - t • euclideanToX v) v)
            -- **and `b` has mixed Gevrey decay, at ONE triple for the whole horizon.**  This is
            -- not decoration: see the module docstring.  The conjunct above sees `b t` only
            -- through an integral in the velocity frequency, while `Limit.physicalField` reads it
            -- only at the countably many points `t·k`; carrying the whole decay predicate — not
            -- just its `fiber_cont` field — is what restores the law the `ε`-limit's own
            -- representative carries and what eliminating its setup would otherwise lose.
            -- The constants are bound OUTSIDE the time binder (`AGENTS.md`, constants
            -- uniform-by-type), which is what `hasMixedGevreyDecay_limitCoeffRep_horizon`
            -- supplies; `sig` is named apart from the theorem's Gevrey exponent `s` so the
            -- printed statement cannot be misread as sharing it.
            ∧ (∃ C lam sig : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, HasMixedGevreyDecay (b t) C lam sig)
            -- the initial datum
            ∧ (∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                F 0 x v = g0 v
                  + (fourierModeNormalization d : ℂ)⁻¹ * profileReconstruction (f_in 0) x v)
            -- the physical Vlasov equation, at every point of the open horizon, at the field
            -- `Limit.physicalField W (b t)` built from the SAME `b` and the source's own kernel
            ∧ (∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                ∃ Lf : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ,
                  HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
                      F q.1 q.2.1 q.2.2) Lf (t, x, v)
                    ∧ Lf ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))
                      + ∑ j : Fin d, physicalField W (b t) t x j
                          * Lf ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ)) = 0)
            -- **uniqueness against an arbitrary classical solution in the physical class**,
            -- at every regularity level at or above the floors and every horizon beyond `T`
            ∧ (∀ (K L : ℕ), physClassFloorK d ≤ K → physClassFloorL d ≤ L →
                ∀ (T1 : ℝ), T < T1 →
                ∀ (F' : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ) (n0 : ℂ),
                PhysicalCompetitor W T1 K L n0 g0 F' →
                (∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)), F' 0 x v = F 0 x v) →
                ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                  F' t x v = F t x v) := by
  classical
  obtain ⟨S, hS⟩ := exists_publicVlasovSolution hd hs_lo hs_hi hlam2pos hlam21 hlam10 hM0 hm hP
    hCW hT0 W hW hWconj (velocityDilate g0) hfinL2 hmom hdelta0 MD GD hf0conj hinconj hNin
  refine ⟨S, fun M hres => ?_⟩
  obtain ⟨D, hDW, hDT, hinit, hpde, hDf0, _hDS, hDconj⟩ := hS M hres
  -- the numerology: the uniqueness moment range and the parameter budget
  have hmFloor : d + 4 ≤ Nat.floor P.m := by
    rw [hP, publicLDParameters_m, Nat.floor_natCast]
    exact_mod_cast hm.le
  have hqnat : d < 2 * momentTraceOrder d := lt_two_mul_momentTraceOrder d
  have hnq : (d : ℝ) / 2 < (momentTraceOrder d : ℝ) := by
    have hcast : (d : ℝ) < 2 * (momentTraceOrder d : ℝ) := by exact_mod_cast hqnat
    linarith
  have hn : (d : ℝ) / 2 < ((2 * momentTraceOrder d : ℕ) : ℝ) := by
    have hcast : (d : ℝ) < 2 * (momentTraceOrder d : ℝ) := by exact_mod_cast hqnat
    push_cast
    linarith
  have hmt : momentTraceOrder d = d / 2 + 1 := rfl
  -- the equilibrium's analytic moment datum, at the uniqueness range
  have hlam0pos : (0 : ℝ) < lam0 := by linarith
  have hfinL2' : AnalyticProfileL2 (2 * momentTraceOrder d + 1) lam0
      (schwartzProfile (velocityDilate g0)) := by
    intro mu hmu
    refine hfinL2 mu (le_trans hmu ?_)
    rw [hmt]
    omega
  have AD : AnalyticMomentDatum (2 * momentTraceOrder d) (lam0 / 2)
      (analyticMomentFamilyOfSchwartz (velocityDilate g0)) :=
    analyticMomentDatum_of_schwartz (2 * momentTraceOrder d) (by linarith) (by linarith)
      (velocityDilate g0) hfinL2'
  -- the equilibrium bounds the uniqueness assembly reads off the Schwartz datum
  have hq0 : q0Admissible P ((d : ℝ) + 1) := by
    rw [hP]
    exact (publicLDParameters_s3Admissible (d := d)).q0Admissible
  have hequilv : ∀ v : EuclideanSpace ℝ (Fin d),
      profileReconstruction (D.toEpsilonLimitSetup.f0 0) (0 : X d) v
        = ((fourierModeNormalization d : ℝ) : ℂ) * g0 v := by
    intro v
    rw [hDf0]
    exact profileReconstruction_velocityDilate g0 (0 : X d) v
  refine ⟨D.classicalSolution, D.toEpsilonLimitSetup.limitCoeffRep,
    fun t x v => ?_,
    ⟨_, _, _, fun t ht => D.toEpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep_horizon
      (by rw [hDT]; exact ht)⟩,
    fun x v => ?_, hpde, fun K L hKf hLf T1 hTlt F' n0 H hF0 => ?_⟩
  · rw [EpsilonLimitEquationSetup.classicalSolution, hequilv v, mul_add, ← mul_assoc,
      inv_mul_cancel₀ (fourierModeNormalization_ne_zero_complex d), one_mul]
  · rw [hinit x v]
    have hequil : profileReconstruction
        (analyticMomentFamilyOfSchwartz (velocityDilate g0) 0) (0 : X d) v
          = ((fourierModeNormalization d : ℝ) : ℂ) * g0 v :=
      profileReconstruction_velocityDilate g0 (0 : X d) v
    rw [hequil, ← mul_assoc, inv_mul_cancel₀ (fourierModeNormalization_ne_zero_complex d), one_mul]
  · have hK : 5 * d + 6 ≤ K := by rwa [physClassFloorK] at hKf
    have hLnat : 2 * d + 4 ≤ L := by rwa [physClassFloorL] at hLf
    refine D.classicalSolution_eq_of_physicalCompetitor (T := T) (T1 := T1) (C_W := C_W)
        (lam := lam0 / 2) (K := K) (L := L) (n := 2 * momentTraceOrder d)
        (nq := momentTraceOrder d) (n0 := n0) (g0 := g0) (F := F')
        hnq hqnat hn (by omega) (momentTraceOrder_double_add_two_le hmFloor)
        (by omega) hKf hLf (by rw [hmt]; omega) (by rw [hmt]; omega) hCW hW hWconj hq0 hT0 hTlt
        (by linarith) AD hg0real H hDW hDT hDf0 hDconj
        (Cf0 := schwartzMomentSupConst (momentTraceOrder d + 1) (velocityDilate g0))
        (fun gam hgam zeta => D.toEpsilonLimitSetup.norm_f0_le_of_schwartz
          (momentTraceOrder d + 1) (velocityDilate g0) hDf0 gam hgam zeta)
        (fun gam _ i mm xi tau => D.toEpsilonLimitSetup.hasDerivAt_f0_line_of_schwartz
          (velocityDilate g0) hDf0 gam i mm xi tau)
        hF0

end

end Limit

end LandauDamping
