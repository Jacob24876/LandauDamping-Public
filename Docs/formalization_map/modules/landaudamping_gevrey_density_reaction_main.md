---
module_path: LandauDamping/Gevrey/Density/Reaction/Main.lean
import_path: LandauDamping.Gevrey.Density.Reaction.Main
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: partial
source: p12-density-reaction-kernel
alignment:
  - label: thm:P12-main
    declaration: Nb_THL_le
    status: partial
    divergence: Existential constants only — the two constants are existential rather than the
      closed forms `eq:P12-CHL` gives them, so the source's parameter list for each is recorded
      in the docstring and not in the statement. The two-term split of the source's first
      inequality is kept, so the constants are `ε`-free and the `O(ε)` structure is visible in the
      statement; `T` is a real, so the source's `T = ∞` endpoint is not covered.
  - label: prop:P12-verbatim
    declaration: Nb_THL_le
    status: partial
    divergence: Reached only through the three readings the source's own corollary licenses —
      the mixed norm `L²_t(0,T;ℓ²_k)` is `Volterra.Resolvent.Nb`, `T_HL` is `Density.THL`, and the
      region is P11's — and the implicit constant of `≲` is existential rather than a closed form.
  - label: cor:P12-verbatim
    declaration: Nb_THL_le
    status: partial
    divergence: Same three readings and the same existential constant as the row above; what the
      source states as `≲` with an implicit constant is a `∃ C0 C1, 0 ≤ C0 ∧ 0 ≤ C1 ∧ …` bound
      here, and no closed form is computed.
  - label: cor:P12-P11-closed
    declaration: assembly_flat_of_P12
    status: partial
    divergence: `hHL` is discharged (that is the packet's point) but three hypotheses of
      `assembly_flat` remain and are **not** P12's to remove — `hfin : Nb P T rho ≠ ⊤`
      (`rem:P11-finiteness-flat`, an `ε`-dependent qualitative input from P00), `hres`/`hid`
      (P10's resolvent, `MATH-P10-penrose`), and `hsplitHL`, the identification of P11's abstract
      `THL` with `Density.THL`, which needs P10's exact-source identity `prop:P10-volterra-exact`
      and is a P13 seam. The final `(H3)` arithmetic `Rho_ε ≤ 2Kε₀` of the second half of
      `eq:P12-assembly` is **not** an item — it belongs to P13's admissibility surface and to the
      open `DEC-P09-twoK`. `C_HL` is existential, and since P14 item 1 it is bound before `ε₀` as
      well as before the data (`HYG-P12-eps0-before-CHL`); that quantifier move changed no
      content.
tags:
  - landau-damping
  - p12
  - gevrey
  - reaction-kernel
  - assembly
---

# The reaction source estimate (`thm:P12-main`) and P11's assembly (`cor:P12-P11-closed`)

## Main theorems
- `lintegral_thetaepsHeat_gevrey_le` — `lem:P12-heat` in `ℝ≥0∞` at a general Gevrey radius:
  `∫⁻ Θ_ε(w)e^{μ⟨w⟩^p}⟨w⟩^r dw ≤ Γ_*(r,μ,p)`.
- `lintegral_thetaepsHeat_moment_le` — `lem:P12-heat-moment` at `j = 1` in `ℝ≥0∞`, the packet's
  **only** source of `ε`-smallness: the same integral against `‖w‖` is `≤ ε·Γ_*⁽¹⁾(r,μ,p)`.
- `lintegral_wfactor` — the affine-in-`‖w‖` factorization
  `∫⁻ Φ(w)(S + ‖w‖R) dw = (∫⁻Φ)S + (∫⁻Φ‖w‖)R`, which is what replaces the source's Step 2.
- `rpow_lintegral_nu_sq_add_le` — Minkowski at `p = 2` on the Schur carrier measure `ν`, the
  source's Step 3 triangle inequality in `ℓ²_kL²_t`.
- `rpow_lintegral_nu_sq_const_mul` — a constant leaves the `L²(ν)` norm.
- `Nb_le_lintegral_nu_sq` — the carrier bridge: a pointwise majorant of `⟨t⟩^b𝒜|u(t,k)|` on
  `(0,T]` by a measurable function on `SchurTest.X d` bounds `N_b[u](T)` by its `L²(ν)` norm.
- `Nb_THL_le` — **`thm:P12-main` (`eq:P12-main`)**, P12 item 26:
  `N_b[T_HL](T) ≤ (C⁽⁰⁾ + εC⁽¹⁾)·N_b[ρ̂](T)·Ener_ε(T)`, both constants uniform.
- `prefactorHyp_of_rpow` — the one-line conversion between the two spellings of correction C6's
  decay hypothesis on `Ŵ`, `|ℓ|²‖Ŵ(ℓ)‖ ≤ C_W'` versus `‖Ŵ(ℓ)‖ ≤ C_W'|ℓ|^{-2}`.
- `norm_flatRegularizer_le_one` — the concrete outer regularizer `Π_ε(k)ς_ε(k,ξ)` is a
  contraction, which is the only property `Density.THL` uses of it.
- `assembly_flat_of_P12` — **`cor:P12-P11-closed` (`eq:P12-assembly`)**, P12 item 27:
  `Density.assembly_flat` with its `hHL` discharged.

## Mathematical role
Layer E of the reaction packet. `Nb_THL_le` turns `Density.THL_majorant_le`'s pointwise majorant
into the `ℓ²_kL²_t` bound the bootstrap consumes, by (Step 1) transporting the majorant to the
Schur carrier, (Steps 3–4) applying the two operator bounds `Echo.exists_schurOperator_norm_SchC`
and `Density.exists_schurOperator_norm_RemK` at the **same** density `Density.varrhoT` and the two
heat integrals, and (Step 5) collecting with `Density.Phiinfty_le_Ener`.

`Density.lintegral_varrhoT_sq` is what makes Step 3 land: it is an **equality**, so the right-hand
side is *named* `Volterra.Resolvent.Nb P T rho` rather than merely dominated by something.

`assembly_flat_of_P12` then feeds `Nb_THL_le` to P11's assembly as its `hHL`. Both constants are
bound outside `T`, `ε`, `ρ̂`, `f`, `k`, `ℓ` and the choice of the outer regularizer, which is the
uniformity `rem:P12-ledger` records and the bootstrap consumes; no `T < ∞` occurs in either.

## Compatibility notes

**The source's Step 2 (Minkowski's integral inequality in `w`) is not needed, and is not used.**
`Density.THL_majorant_le` evaluates its two `SchurTest.TKbarE` factors at `(t, ⟨k,hk⟩)`; neither
depends on `w`. The whole `w`-dependence of the majorant is therefore the affine scalar
`Φ(w)(S + ‖w‖R)`, whose `dw` integral factors as `(∫Φ)S + (∫Φ‖w‖)R` by `lintegral_wfactor` —
three lines of `[0,∞]` algebra, with no interchange of a mixed norm with an integral. This was
blueprint risk R5's fourth named worry ("which `ENNReal` lemma actually applies to a `w`-family of
`ℓ²_kL²_t` norms is not settled here"); it does not arise. Minkowski is still used, but only as
the ordinary `ℓ²_kL²_t` triangle inequality of the source's Step 3, for the two summands
`Γ_*·S` and `εΓ_*⁽¹⁾·R` — that is `rpow_lintegral_nu_sq_add_le`, `ENNReal.lintegral_Lp_add_le` at
`p = 2`.

**The Schur test is P06pre_a's, not P10's (blueprint risk R9(a)).** The two operator bounds this
file consumes are proved from `SchurTest.lintegral_TKbarE_sq_le`; P10's `lem:P10-schur` is
recorded in `generated/CORRESPONDENCE.md` as deliberately not formalized.

**`ass:P10-D` is not assumed (blueprint risk R9(b)).** `Gevrey/Density/Repair.lean` states that
P10's `ass:P10-D` is not available to be instantiated, so `Nb_THL_le` carries P11's landed
regularity bundle (`hvel`, `hreg`, `hL2`, `hfin`, `hbddE`, `hrho`) as named hypotheses in its
place — no stronger than P11, and no weaker.

**No measurability of `T_HL` is assumed.** `Nb_le_lintegral_nu_sq` is an inequality rather than
`lintegral_varrhoT_sq`'s identity, which is precisely what lets item 26 avoid assuming anything
about `t ↦ T_HL(t,k)`. Item 27 does carry `hTHLmeas`, but only because `assembly_flat` does.

**Landed-statement edit — P14 item 1 hoisted `ε₀` inside the `∃ C_HL`.** Until P14,
`assembly_flat_of_P12` read

```
(P) (hq) (has) (hathr) (C_R gamma C_W C_W' eps0 : ℝ) (hg) (hCR0) (hCW0) :
  ∃ C_HL : ℝ, 0 ≤ C_HL ∧ ∀ (ε G0 M : ℝ), …
```

with `eps0` a **leading parameter**, bound before the existential, so the type permitted a `C_HL`
depending on `ε₀`. It now reads `… (C_R gamma C_W C_W' : ℝ) (hg) (hCR0) (hCW0) : ∃ C_HL : ℝ,
0 ≤ C_HL ∧ ∀ eps0 : ℝ, ∀ (ε G0 M : ℝ), …` with the body otherwise unchanged. The witness is
`C0 + C1` from `Nb_THL_le P P.hd hq hathr C_W'`, whose argument list contains no `eps0`, so the
independence was already a fact about the proof term; the proof gained one `intro` and nothing
else. Register entry `HYG-P12-eps0-before-CHL`, narrowed by this edit and still open for the
remainder.

**`a < s` and `1/3 < s` are derived, not carried.** `hathr : P.a < (3s-1)/2` together with
`P.hs`/`P.hsstar` (`s ≤ 1`) gives `a < s`, and together with `P.ha_lo` (`0 < a`) gives `1/3 < s`;
both are one `linarith` inside `Nb_THL_le`. Decision D2 (branch HYP) is what keeps `hathr` an
explicit hypothesis rather than an `LDParameters` field.

## Deferred tasks

**What item 27 does *not* do.** The source titles `cor:P12-P11-closed` *"P11's assembly loses its
last hypothesis"* and calls the conclusion unconditional in `T`. It loses `hHL`; it does **not**
become unconditional. `hfin`, `hres`/`hid` and `hsplitHL` survive and are not P12's to remove; the
`(H3)` arithmetic `Rho_ε ≤ 2Kε₀` is P13's and `DEC-P09-twoK`'s. The `alignment:` row for
`cor:P12-P11-closed` states this, and the wording of the source's title is deliberately not
reproduced in any docstring here.

**`Rho_ε` is reached only through `Volterra.Resolvent.Nb`.** Every statement in this file is at
`Nb`; `Volterra.Resolvent.Nb_eq_Rho_eps` is the bridge a later packet uses to read the result as
`Rho_ε` over the full lattice (`LBL-P07-F4`).

## Downstream users
P13 — the admissibility surface, which owns `hsplitHL` (P10's `prop:P10-volterra-exact`) and the
`(H3)` arithmetic.

## R11 Part A -- the datum radius threaded through (2026-09-11)

`assembly_flat_of_P12` gained `forall lam' : R, lam P 0 <= lam' -> lam' <= P.lam1 ->` before its
datum block and reads the three datum hypotheses at `lam'`; its conclusion is unchanged. This is a
pure hypothesis weakening, forwarded verbatim to `Density.assembly_flat`.

## R12 Packet B radius migration (2026-09-13)

The abstract assembly contract now quantifies lam' and mu, assumes lam P 0 <= lam' <= mu <= P.lam1, and consumes SmallDataAt P mu.
