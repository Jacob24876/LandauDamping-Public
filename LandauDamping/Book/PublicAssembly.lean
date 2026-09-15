import LandauDamping.Book.PublicAssembly.Existence
import LandauDamping.Book.PublicAssembly.Clauses
import LandauDamping.Limit.EpsilonLimit.UniquenessTransfer
import LandauDamping.Book.PublicAssembly.Uniqueness

/-!
# R10 Stage 1 — the public assembly theorem, and an honest account of what it is not

`_formalization/main_theorem_repairs_handoff.md`'s R10 asks for *"one public theorem matching
`cleanLD.tex`, whose type exposes only the public binders and conclusions"*. This module is that
theorem's **fixed-horizon** form. Read the clause table before reading `Limit.thm_MV_public`.

## ⚠ SUPERSEDED, 2026-09-11 — read `Limit.thm_MV_public_global` first

Everything below this heading describes the state of the assembly **before** R11 Part C, and it is
kept because the reasoning is the record of how the four clauses came to be separated. As of
2026-09-11 they are not separated any more:

`Limit.thm_MV_public_global` (`Book/PublicAssembly/GlobalFourClause.lean`) is **one theorem
asserting all four clauses of `thm:MV` about one and the same coefficient carrier**, at
`Limit.exists_publicGlobalVlasovSolution`'s hypotheses and under its **single** antecedent. It
removes the horizon restriction as well.

At the R11 audit (2026-09-11) its quantifier order was corrected: `K_F`, `ε_*`, the scattering
profile's Gevrey bound and the scattering constant are existentially bound **before** the datum,
which is quantified inside the conclusion, exactly as `thm:MV` binds them (and as `AGENTS.md`'s
*constants uniform-by-type* rule requires). This module's own `Limit.thm_MV_public` and
`Limit.public_field_damping` still bind theirs after the datum — see
`_formalization/deferrals.yaml#DEC-R11-fieldclause-constant-order`.

What changed was structural, not analytic. `MATH-R10-comparator-carrier-gap` -- the entry the
table below is an account of -- recorded that the clauses were proved at four different
`Classical.choose` witnesses. Every constructor now has a family-taking core
(`Limit.exists_epsilonLimitEquationSetup_of_family`,
`Limit.exists_globalEquationFamily_of_family`,
`Limit.GlobalEquationFamily.gevreyFieldDamping_global`,
`Limit.GlobalEquationFamily.unique_against_unregClass_global`,
`Limit.GlobalEquationFamily.globalScatteringData`), so one theorem supplies all of them with the
family of `Limit.exists_uniform_fieldCoeff_bound_of_classes` -- the one that also carries P14's
bundle. The fourth clause became available because
`Limit.ScatteringData` is now inhabited at the `eps`-limit carrier
(`MATH-R6-scatteringdata-unconstructed`, `MATH-R10-global-scatteringdata`, both closed).

The three theorems named below are **retained, not deleted**: `Limit.thm_MV_public` is the
fixed-horizon reading, `Limit.exists_publicVlasovSolution_fieldDamping` the fixed-horizon field
display, `Limit.public_field_damping` the fixed-`ε` one. The global theorem's residual narrowings
are on its own module page.

## `thm:MV` clause by clause, against what this project had before R11 Part C

Write `E` for `exists_publicVlasovSolution_fieldDamping`.

| `thm:MV` clause | where it is | conditional on |
|---|---|---|
| classical `C¹` solution `F` on `(0,T)` | `thm_MV_public`; also `E` | (a) |
| initial datum `F(0) = f⁰ + h_{in}` | `thm_MV_public`; also `E` | (a) |
| uniqueness of `F` | `thm_MV_public`, **as an implication** | (b) |
| field damping, radius `λ₂` | `E`, at its **own** `F`; `public_field_damping` at fixed `ε` | (c) |
| scattering, rate `(λ₁−λ₂)/10` | `public_scattering_rate` | (d) |

All four rows are superseded by `Limit.thm_MV_public_global`, which has all of them at one `F`.
All names are in namespace `LandauDamping.Limit`. The four conditions, in full:

* **(a)** the three construction licences itemized below (`hres`, `henergy`, `hrhs`) plus the two
  datum-side admissible classes;
* **(b)** coefficient-level a.e. uniqueness of two `ε`-limits over the same equilibrium — register
  entry `MATH-R9-limit-class-membership`, open;
* **(c)** nothing beyond (a), since 2026-09-11. At
  `Limit.exists_publicVlasovSolution_fieldDamping` this clause holds of the **same `F`** as the
  existence and PDE clauses, and that theorem's binder list is now **binder for binder**
  `Limit.exists_publicVlasovSolution`'s. Of the four licences it used to carry, three were
  discharged on 2026-09-10 (the all-order equilibrium fibre measurability from
  `Limit.MomentData.hf0contAll`; `hGmeas`/`hintPair`, which were dead binders; and
  `0 < Limit.publicEps1 …`, never a binder), and the fourth, `Limit.InitialClass` at the datum,
  is discharged by R11 Part A's `Limit.initialClassAt_datumRadius_of_classes` — the datum class
  is now a *theorem* from the `MomentData`/`GevData` the headline already carries
  (`Limit.initialClass_of_momentGev`). At `Limit.public_field_damping` it is still the
  `ε`-**regularized** solution at a fixed `ε > 0`, i.e. not this theorem's `F`;
* **(d)** an arbitrary `Limit.ScatteringData`. **No longer unconstructed**: since 2026-09-11
  `Limit.GlobalEquationFamily.globalScatteringData` inhabits the bundle at the `ε`-limit carrier,
  so `Limit.thm_MV_public_global` applies `public_scattering_rate` to this project's own solution.
  At `Limit.public_scattering_rate` itself the bundle is still an arbitrary one, which is what
  makes the theorem reusable.

**`thm:MV` asserts all four clauses of one function `F`, and this theorem still asserts only
three of them, which is the single most important sentence in this file.** The carrier situation,
as of R10's field-damping packet (2026-09-06):

* existence, the initial trace and the everywhere PDE hold at the `ε → 0` limit's classical
  reconstruction `Limit.EpsilonLimitEquationSetup.classicalSolution` (R8);
* **the field bound now holds there too** — `Limit.exists_publicVlasovSolution_fieldDamping`
  proves it at the limiting field `Limit.bareFieldCoeff W (D.limitCoeffRep t)`, which is the
  Fourier side of the very `Limit.physicalField` the Vlasov clause is written with. Carrier (b) of
  `MATH-R10-comparator-carrier-gap` is closed: the constants are chosen before the scale
  (`Limit.ptwise_density_and_field_bound_uniform_of_classes`), one family carries both the bundle
  and the limit (`Limit.exists_regProfileFamily_globalData_of_classes`), and the passage is
  Fatou (`Limit.EpsilonLimitSetup.gevreyFieldDamping_bare_of_uniform`).
  `Limit.public_field_damping` is kept as the fixed-`ε` reading and is unchanged;
* the scattering rate still holds only at an arbitrary `Limit.ScatteringData`, a bundle whose only
  inhabitant in this repository is the all-zero family. **That is why all four clauses are still
  not conjoined**, and it is carrier (c) of the same register entry — attempted 2026-09-06 and
  found to have six further blockers.

Conjoining the fourth would require either proving that identification — real, unbudgeted work —
or hypothesising it, which would mean hypothesising a conclusion. Neither is acceptable, so the
assembly theorem asserts exactly the clauses it holds at one solution, and the others stand beside
it, each labelled with the carrier it actually lives at. Anyone quoting this project's headline
owes the reader this table.

**The horizon, 2026-09-10.** Every theorem named above produces a classical solution on a
**single** horizon `T`, with the everywhere Vlasov equation on `Set.Ioo 0 T`, where `thm:MV` asks
for one `F` on `[0,∞)` classical on `[0,T)` for *every* `T > 0` — register entry
`MATH-R10-single-horizon`. That restriction is now removed for the existence, initial-trace and
PDE clauses: `Limit.exists_publicGlobalVlasovSolution` (`Book/PublicAssembly/Global.lean`) builds
one coefficient carrier out of integer horizons sharing a single regularized scale family
(`Limit.exists_globalEquationFamily_of_residual`) and asserts those clauses of one
`Limit.GlobalEquationFamily.globalClassicalSolution` at **every** `t > 0`. It is a third sibling,
not a replacement, and the horizon is removed at **no** cost in hypotheses: binder for binder it
asks what `Limit.exists_publicVlasovSolution` asks, minus `T` and `hT0`. What it does not have is
the other two clauses — the field display and the scattering display
(`MATH-R10-global-public-clause-count`, `MATH-R10-global-scatteringdata`); uniqueness is absent
from all three.

**All of that was resolved on 2026-09-11 by `Limit.thm_MV_public_global`**, which has the four
clauses *and* the removed horizon at one carrier, and whose antecedent list is smaller than either
sibling's: `Limit.RegEnergyInput` and the `regProfileRhs` interval-integrability licence turned
out to be theorems of the returned family's own Gevrey window once that window was exported, so
the field-damping route lost them too.

## The hypothesis list of `Limit.thm_MV_public`, itemized

Public binders (all of `thm:MV`'s, and nothing else): `d ≥ 1`; `s ∈ (1/3,1)`;
`0 < λ₂ < λ₁ < λ₀`; `M₀ > d/2 + 1`; `m > d + 4`; `C_W > 0` with
`|Ŵ(k)| ≤ C_W|k|^{-2}` and `Ŵ(−k) = conj Ŵ(k)`; a Schwartz equilibrium `f⁰` below R3's threshold.
The internal witnesses `s_∗, b, σ, λ_∞, a, δ` occur **only** inside `hP`, which pins the
`LDParameters` to R1's `Limit.publicLDParameters`; none of them is a binder.

Carried, each an already-open, separately-owned register item and **none discharged here**:

1. `MD : Limit.MomentData`, `GD : Limit.GevData` — the datum-side admissible classes. The
   *equilibrium*-side class is **not** carried: `Limit.publicEquilibriumClass` constructs it from
   `f⁰`'s Schwartz-class regularity and `thm:MV`'s own displayed analytic moment bound. There is
   no counterpart for `h_{in}`; `Limit.InitialClass`, `MomentData` and `GevData` are inhabited in
   this tree only at the all-zero datum (`Limit.initialClass_zero`).
2. `hres`, `henergy` — the `ε`-uniform `RegClassResidual` and the pairwise
   `Limit.RegEnergyInput`. `MATH-R8-epsilonlimitsetup-uniform-regclass`,
   `MATH-P15D-regclass-globaldata`.
3. `hrhs` — interval integrability of `regProfileRhs` over the retained moment range.
4. `hf0conj`, `hinconj` — the two conjugate-reflection pins of `MATH-P08-Wreal`.
5. the uniqueness clause's own antecedent — coefficient-level a.e. agreement of two `ε`-limits
   over the same equilibrium. `MATH-R9-limit-class-membership`.

Items 2 and 3 are asked **at the returned scale family**, inside the existential, so they cannot
be satisfied by choosing a convenient family.

## Why the type still mentions `LDParameters`

It has to, and this is worth saying plainly rather than apologising for. Every licence in items
1–3 is a predicate on an `LDParameters d`; a theorem that carries them cannot avoid naming one.
The public binders are nonetheless all of `thm:MV`'s, and `hP` is an *equation* pinning the
parameter bundle to a closed form in those binders — so no internal quantity is free, and reading
the type is enough to see which ones were chosen and how. When items 1–3 close, `hP` and the
licences go away together and the type becomes purely public. That is the exact shape of the
remaining debt.

## Faithfulness

**weaker** than `thm:MV`, on five recorded counts: the narrowed exponent range `s ∈ (1/3,1)`
(locked decision 11), the strengthened moment order `m > d + 4` (locked decision 13), a single
horizon `T` rather than "every `T > 0`", the five carried hypothesis classes above, and — the
structural one — the field and scattering clauses standing at their own carriers rather than at
this theorem's `F`.

## Source

`cleanLD.tex` `thm:MV` (`:105-154`). `_formalization/r10_public_assembly.blueprint.md` Stage 1,
`_formalization/r10_scoping.md`.

## Main declarations

* `Limit.thm_MV_public`
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ComplexConjugate

noncomputable section

variable {d : ℕ}

/-- **R10 — the public assembly theorem.**

At `cleanLD.tex`'s own binders, and carrying the five open licence classes of the module docstring
as explicit hypotheses, this project's `ε → 0` limit produces a function `F` on
`𝕋^d × ℝ^d` which

* has the initial datum `F(0,x,v) = f⁰(v) + h_{in}(x,v)`, each summand the physical function its
  coefficient datum represents;
* solves the physical Vlasov equation `∂_tF + v·∇_xF + E_F·∇_vF = 0` at **every** point of
  `(0,T) × 𝕋^d × ℝ^d`, with `E_F` the field of `F`'s own density; and
* is **unique** among the `ε`-limit reconstructions over the same equilibrium — *given* that their
  coefficient representatives agree almost everywhere, which is the one antecedent R9 has not
  supplied (`MATH-R9-limit-class-membership`). The implication itself is unconditional: it is R9's
  landed transfer `Limit.EpsilonLimitEquationSetup.classicalSolution_eq_of_ae_eq`, and it is what
  turns coefficient uniqueness into `thm:MV`'s "there exists a unique function `F`".

`thm:MV`'s two remaining displays are `Limit.public_field_damping` and
`Limit.public_scattering_rate`; read the module docstring's table for why they are not conjuncts
here.

Faithfulness: **weaker** — see the module docstring's five recorded counts. -/
theorem thm_MV_public {s lam0 lam1 lam2 : ℝ} {M0 m : ℕ}
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ)) (hm : (d : ℝ) + 4 < (m : ℝ))
    {P : LDParameters d}
    (hP : P = publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm)
    {C_W delta0 T Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hCW : 0 < C_W) (hT0 : 0 ≤ T)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hfinL2 : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    (hmom : physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) ≤ delta0)
    (hdelta0 : delta0 ≤ bridgeDelta0 d (publicQ M0) (publicLamEq lam0 lam1) C_W)
    {f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (MD : MomentData d ((d : ℝ) + 1) Sf0 Sin (analyticMomentFamilyOfSchwartz f0) f_in)
    (GD : GevData d P Gf0 Gin (analyticMomentFamilyOfSchwartz f0) f_in)
    (hf0conj : conjRefl (analyticMomentFamilyOfSchwartz f0 0)
      = analyticMomentFamilyOfSchwartz f0 0)
    (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ S : ∀ eps : ℝ, RegProfileSolution P eps W,
      ∀ M : ℝ,
        (∀ eps : ℝ, 0 < eps → RegClassResidual P eps W ((d : ℝ) + 1) T M (S eps)) →
        (∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
          RegEnergyInput P W ((d : ℝ) + 1) T (S eps) (S eps')) →
        (∀ eps : ℝ, 0 < eps → ∀ t ∈ Set.Icc (0 : ℝ) T,
          ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
            ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
              IntervalIntegrable
                (fun σ => regProfileRhs eps W (S eps).f0 σ ((S eps).a σ) alpha k eta)
                volume 0 t) →
        ∃ D : EpsilonLimitEquationSetup P,
          D.toEpsilonLimitSetup.W = W
            ∧ D.toEpsilonLimitSetup.T = T
            -- the initial datum, COEFFICIENT-spelled. NOT literally `F(0) = f⁰ + h_in`:
            -- the equilibrium term is `velocitySynthesis (𝓕 f⁰)`, which is `f⁰` only up to the
            -- `2π` velocity dilation recorded in `MATH-MAIN-equilibrium-public-bridge` (iv)
            -- and in `MATH-R10-competitor-coefficient-convention`.
            ∧ (∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                D.classicalSolution 0 x v
                  = (fourierModeNormalization d : ℂ)⁻¹
                      * profileReconstruction (analyticMomentFamilyOfSchwartz f0 0) (0 : X d) v
                    + (fourierModeNormalization d : ℂ)⁻¹ * profileReconstruction (f_in 0) x v)
            -- the everywhere physical Vlasov equation
            ∧ (∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                ∃ L : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ,
                  HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
                      D.classicalSolution q.1 q.2.1 q.2.2) L (t, x, v)
                    ∧ L ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))
                      + ∑ j : Fin d,
                          physicalField W (D.toEpsilonLimitSetup.limitCoeffRep t) t x j
                            * L ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ)) = 0)
            -- uniqueness, from coefficient-level a.e. uniqueness (`MATH-R9-limit-class-membership`)
            ∧ (∀ {M' : ℝ} (U' : UnregProfileSolution P W)
                (CU' : UnregClass P W ((d : ℝ) + 1) T M' C_W 1 (d + 2) U'),
                analyticMomentFamilyOfSchwartz f0 = U'.f0 →
                (∀ alpha ∈ multiIndexLeDeg d (momentTraceOrder d),
                  D.toEpsilonLimitSetup.limitMomentRep alpha 0 = U'.a 0 alpha) →
                ∀ t ∈ Set.Icc (0 : ℝ) T,
                  ∀ alpha ∈ multiIndexLeDeg d (momentTraceOrder d),
                    mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMomentRep alpha t)
                      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (U'.a t alpha))
            -- retained equality-transfer helper for a second epsilon-limit reconstruction
            ∧ ∀ D' : EpsilonLimitEquationSetup P,
                D.toEpsilonLimitSetup.f0 = D'.toEpsilonLimitSetup.f0 →
                D'.toEpsilonLimitSetup.T = T →
                (∀ t ∈ Set.Icc (0 : ℝ) T,
                  mixedCoeffUncurry (D.toEpsilonLimitSetup.limitCoeffRep t)
                    =ᵐ[coeffMeasure d d]
                      mixedCoeffUncurry (D'.toEpsilonLimitSetup.limitCoeffRep t)) →
                ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                  D.classicalSolution t x v = D'.classicalSolution t x v := by
  obtain ⟨S, hS⟩ := exists_publicVlasovSolution hd hs_lo hs_hi hlam2pos hlam21 hlam10 hM0 hm hP
    hCW hT0 W hW hWconj f0 hfinL2 hmom hdelta0 MD GD hf0conj hinconj hNin
  refine ⟨S, fun M hres _henergy _hrhs => ?_⟩
  -- the existence theorem reads only the residual class; the energy and interval-integrability
  -- premises are carried by the public statement for its consumers, not used here
  obtain ⟨D, hDW, hDT, hinit, hpde, hDf0, _hDS, hDconj⟩ := hS M hres
  have hmFloor : d + 4 ≤ Nat.floor P.m := by
    rw [hP, publicLDParameters_m, Nat.floor_natCast]
    exact_mod_cast hm.le
  have hqTrace : d < 2 * momentTraceOrder d := lt_two_mul_momentTraceOrder d
  have hnTrace : (d : ℝ) / 2 < (momentTraceOrder d : ℝ) := by
    have hcast : (d : ℝ) < 2 * (momentTraceOrder d : ℝ) := by exact_mod_cast hqTrace
    linarith
  refine ⟨D, hDW, hDT, hinit, hpde, ?_, fun D' hf0 hDT' hae t ht x v => ?_⟩
  · intro M' U' CU' hf0' h0
    exact D.unique_against_unregClass U' CU' hDW hDT (hDf0.trans hf0') hqTrace hnTrace
      (by
        have hbud := momentTraceOrder_double_add_two_le hmFloor
        omega)
      (momentTraceOrder_double_add_two_le hmFloor) hT0 hDconj
      (Cf0 := schwartzMomentSupConst (momentTraceOrder d + 1) f0)
      (fun gam hgam zeta => D.toEpsilonLimitSetup.norm_f0_le_of_schwartz
        (momentTraceOrder d + 1) f0 hDf0 gam hgam zeta)
      (fun gam _ i mm xi tau => D.toEpsilonLimitSetup.hasDerivAt_f0_line_of_schwartz
        f0 hDf0 gam i mm xi tau) h0
  · exact D.classicalSolution_eq_of_ae_eq D' (by rw [hDT]; exact ht)
      (by rw [hDT']; exact ht) hf0 (hae t ht) x v

end

end Limit

end LandauDamping
