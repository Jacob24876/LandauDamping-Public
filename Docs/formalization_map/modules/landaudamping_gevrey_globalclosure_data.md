---
module_path: LandauDamping/Gevrey/GlobalClosure/Data.lean
import_path: LandauDamping.Gevrey.GlobalClosure.Data
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p14-global-bootstrap-closure
alignment:
  - label: sec:P14-conv
    declaration: GlobalData
    status: partial
    divergence: every field is one of the source's standing hypotheses except the
      modulus-of-continuity bound `hmod` of the `GlobalDataEner` half, which is the
      hypothesis `lem:P14-pointwise-cont`'s proof consumes (register entry
      `DEC-P19-ener-modulus`) rather than something `sec:P14-conv` states; and the bundle is
      assumed rather than produced by P00's well-posedness theory, which is register entry
      `MATH-P14-improvement-plumbing`. The bundle names **no** function space and no
      `RegularizedVP` object: the superseded `X_*`-curve triple was retired in favour of the
      one `Tendsto` it was used to build.
tags:
  - bootstrap
  - closure
  - hypothesis-bundle
  - plumbing
  - landau-damping
---

# `GlobalData` — the standing regularity of `sec:P14-conv`, bundled

The single input of P14's headline theorem. Every field is a hypothesis the source's
`sec:P14-conv` states as standing — *"a solution `f_ε` meeting all of P00–P13's standing
regularity requirements"* — and **nothing that P09 or P13 concludes is a field**. The two
improvement implications the abstract closure consumes are derived from this bundle in
`GlobalClosure/Improvement.lean`, which is the packet's gate G-A resolved to branch (b) by human
ruling: the composition P09 ∘ P13 ∘ closure is machine-checked, and only the inputs are assumed.

## Main definitions

- `GlobalData13` — the forty-odd standing hypotheses of `Density.density_improvement_toReal`,
  transcribed field by field from that signature. Its `hregin` field moved from Gevrey exponent
  `s*` to `P.s` on 2026-09-04 (`MATH-MAIN-same-exponent`, R2 Stage A), tracking
  `Density.Nb_Hin_le`'s chain and `Limit.InitialClass.hregin`; `hL2in`/`hbddin` followed the same
  day, in R2 Stage C, and are at `P.s` too. Every one of the three is a hypothesis weakening
  (`W_{.,lambda_1,s} <= W_{.,lambda_1,s*}` pointwise), so P13's improvement theorem asks less of
  its datum than before.
  Pure transcription either way — this file threads the field, it never reads the weight. The
  fields are: the regularization `ε`, the potential `W`, the
  background profile and its gradient, the resolvent, the six density fields
  `ρ, H, H_in, T_HL, T_nl, H_def`, the initial moment family `fin` and the solution's family `A`.
- `GlobalData13.fcoeff`, `GlobalData13.fincoeff` — the pinned coefficient families
  `t ↦ α ↦ mixedCoeffUncurry (A t α)` and `α ↦ mixedCoeffUncurry (fin α)`.
- `GlobalDataEner` — the modulus-of-continuity data of `lem:P14-pointwise-cont`: three fields,
  `hmod` (the increments tend to `0` in the `𝖡`-surrogate norm, i.e. `LandauDamping.EnerModulus`)
  plus measurability and finiteness of each coefficient field.
- `GlobalData09` — P09's scalar data `𝖱` and `G`, the six integrability conditions, the
  integrated energy inequality (E), the **pre-absorption** forcing bound, the trace bound (T),
  and the two weighted-density bounds `eq:P09-Ibounds`.
- `GlobalData` — the bundle of the three halves.
- `GlobalData.fcoeff`, `GlobalData.rhohat`, `GlobalData.fincoeff` — the bundle's pinned families.

## Main theorems

- `GlobalData.fcoeff_eq`, `GlobalData.rhohat_eq`, `GlobalData.fincoeff_eq` — the three `rfl`
  unfoldings that put a statement written at `GD.fcoeff` and a field written at
  `GD.data13.fcoeff` into the same spelling, which `linarith`/`ring_nf` need because they
  normalize syntactically.

## Mathematical role

### What is pinned rather than assumed

`fcoeff` and `rhohat` are **not** free fields. P13 states its conclusion at
`Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T` and `Volterra.Resolvent.Nb P T rho`, so the
energy side's coefficient family is pinned to `GlobalData13.A` and the density side's to
`GlobalData13.rho`. Without that pinning the two improvement steps would be about two different
solutions and would not compose — an earlier revision of the blueprint left them free and had to
patch the gap with a side condition `G.rhohat = G.rho`.

`dotlam` and `D` are pinned as well, at `fun t => -deriv (lam P) t` and `dissD P fcoeff`. That is
the substitution `EnergyScalars`' own docstring says P09 must eventually support, and it buys
three things: `EnergyScalars.dlnn` from `deriv_lam_nonpos`, `Dnn` from `dissD_nonneg`, and the
`Diss_ε` identification `diss_eps_sq_eq_setIntegral` as a theorem rather than a hypothesis.

### What the blueprint carried as a field and this module derives

* `bddE` — `EnergyScalars`' `BddAbove (𝖤 '' [0,T])` and P13's own H37 are the *same* hypothesis
  at the pinned coefficient family, and both follow from continuity of `𝖤`. One hypothesis, two
  packets, zero fields.
* **(Λ)**, `c_λ⟨t⟩^{-2} ≤ −λ̇(t)` — the blueprint carried this as a field, and the packet's gate
  G-E recorded that it is **false at `t = 0`** under P01's closed-form Gevrey radius, so the
  bundle would not have been inhabited. The `DEC-10` Slice B packet replaced that radius by the
  tail integral `λ†`, and (Λ) is now the landed `neg_deriv_lam_ge` with `c_λ = a·δ`. The field is
  deleted and the constant pinned.
* P13's H25 `N_b[ρ̂_ε](T) ≠ ⊤` and the finiteness `Rho_ε`'s continuity needs are, after the
  packet's repair R2 re-indexed `Rho_eps` to the punctured lattice, the same hypothesis: one
  field `hfinRho`, three consumers.
* Measurability of the `Rho_ε` time-density is derived from per-mode measurability of `ρ̂_ε`.

### Why three structures and not one

Counted rather than estimated, the P13 half contributes forty-odd arrow-hypotheses and the P09
half a dozen more. The three halves have disjoint subject matter and disjoint failure modes — a
defect in the continuity data is register entry `DEC-P19-ener-modulus`, a defect in P09's scalar
data is a
`MATH-P09-carrier-seam` question, and a defect in the P13 block is a transcription error against
a landed signature — so they are separate objects and can be audited separately.

## Regime

Every pointwise field is stated on the forward half-line `Set.Ici 0`; every horizon-indexed field
holds for all `0 ≤ T`, or `0 < T` where P13's own signature asks for it. All constants are
structure *parameters*, hence bound outside everything the structure quantifies, which is the
uniform-by-type discipline.

## Downstream users

`GlobalClosure/Derived.lean` (everything the closure needs about the two bootstrap quantities),
`GlobalClosure/Improvement.lean` (the two improvement steps) and `GlobalClosure/Main.lean` (the
closure and `thm:P14-main`).

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The page is `partial` because the bundle is *assumed*: nothing in this repository constructs a
  `GlobalData` from P00's well-posedness theory. That is register entry
  `MATH-P14-improvement-plumbing`, whose remaining content is exactly this.
- `GlobalDataEner.hmod` is register entry `DEC-P19-ener-modulus`. What is missing is a proof of
  `LandauDamping.EnerModulus` for the coefficient family of a solution of the regularized equation
  — **not** a function space. Two landed sufficient conditions are available
  (`enerModulus_of_xast_curve`, the superseded `X_*` form, and `enerModulus_of_gevrey_continuity`,
  the fixed-radius Gevrey form), both in `Gevrey/GlobalClosure/EnerModulus.lean`.

## R11 Part A -- the datum radius is a field of `GlobalData13` (2026-09-11)

`GlobalData13` gained three fields: `lamin : R`, `hlaminlo : lam P 0 <= lamin` and
`hlaminhi : lamin <= P.lam1`, and its three initial-datum analytic fields `hregin`, `hL2in`,
`hbddin` are stated at `lamin` rather than at `P.lam1`.

The radius is a **field** and not a structure parameter on purpose. `GlobalData13` is embedded in
`LandauDamping.GlobalData`, which a large consumer set quantifies over; making the radius a
parameter would ripple through all of them, while making it a field leaves every
`GlobalData13 P C_R gamma C_W C_W'` type unchanged. Mathematically the field reading is the
*existential* one, which is a strictly **weaker** hypothesis bundle -- so every theorem consuming
`GlobalData13` is correspondingly stronger, and `lamin := P.lam1` recovers P13's own reading of
H28/H29/H31 verbatim. The only constructor, `Limit.globalData13_of_solution`, forwards the three
fields from `Limit.InitialClassAt` together with its radius.
