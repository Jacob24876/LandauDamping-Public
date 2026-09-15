---
module_path: LandauDamping/Gevrey/Density/Reaction/Majorant.lean
import_path: LandauDamping.Gevrey.Density.Reaction.Majorant
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: production
source: p12-density-reaction-kernel
alignment:
  - label: eq:P12-Rem
    declaration: RemK
    status: proved
  - label: lem:P12-majorant
    declaration: THL_majorant_le
    status: proved
tags:
  - landau-damping
  - p12
  - gevrey
  - schur-test
  - reaction-kernel
  - causality
---

# `eq:P12-Rem` and `lem:P12-majorant` — the remainder kernel and the pointwise majorant

## Main definitions
- `RemK` — **`eq:P12-Rem`**: `Rem(t,τ,k,ℓ) = (⟨t⟩^b/⟨τ⟩^b)·|ℓ|⁻¹·e^{−cλ(τ)⟨k−ℓ, kt−ℓτ⟩^s}·e^{−θ(λ(τ)−λ(t))⟨k, kt⟩^s}` on `0 ≤ τ ≤ t`, and `0` elsewhere, in the `SchurTest` kernel shape `ℝ → ℝ → Lat d → Lat d → ℝ`.
- `varrhoT` — the zero extension of `def:P12-profiles`'s `ϱ` to the Schur carrier `SchurTest.X d`, `ϱ_T(τ,ℓ) = 1_{(0,T]}(τ)·ϱ(τ,ℓ)`.

## Main theorems
- `RemK_nonneg` — nonnegativity, the `hSch0` shape the Schur test consumes.
- `measurable_RemK` — joint measurability in the exact `SchurTest.lintegral_TKbarE_sq_le` `hK` shape.
- `varrhoT_apply_of_mem`, `measurable_varrhoT_fiber` — on the source's window the extension is the
  profile itself, and each mode fiber is measurable in time given `hrho`.
- `reactionKer_eq` — **Step 7 of `lem:P12-majorant`**: on `0 ≤ τ ≤ t` the collected factor
  `Density.reactionKer` equals `Echo.SchC` at the rescaled bundle `P^{θ₀}` of `lem:P12-rescale`(i)
  and decay rate `c_*/θ₀`, plus `‖w‖·RemK`.
- `THL_majorant_le` — **`lem:P12-majorant` (`eq:P12-majorant`, `eq:P12-C1`)**, the packet's Layer-C
  headline: `⟨t⟩^b𝒜(t;k,kt)·|T_HL(t,k)| ≤ C₁·Φ_∞·∫Θ_ε(w)e^{μ_*⟨w⟩^s}⟨w⟩^σ·[(Sch^{θ₀}_{c_*} + ‖w‖·Rem) applied to ϱ_T] dw`.

## Mathematical role
`eq:P12-majorant` bounds `T_HL` pointwise by a `w`-integral of two Schur operators applied to the
same density profile `ϱ`. The first is the landed reaction kernel `Echo.SchC` run at the rescaled
Gevrey radius of `lem:P12-rescale`; the second is `RemK`, which carries the `O(‖w‖)` half of the
prefactor split `eq:P12-prefactor` (`Density.prefactor_le`). `RemK` is `Echo.Sch`'s twin with the
amplitude `|k·ℓ|/|ℓ|²·(t−τ)` replaced by `1/|ℓ|`, and, like `Sch`, it is **independent of `w` and of
`ε`** — which is what makes the `w`-integral of `eq:P12-majorant` an integral against two *fixed*
operators rather than against a `w`-indexed family of them.

## Compatibility notes

**The `0 ≤ τ` guard is built in, and is not in the source's display.** The guard is `0 ≤ τ ∧ τ ≤ t`,
where `eq:P12-Rem` writes only `τ ≤ t`. This is decision D1-A applied to the remainder.
`SchurTest.ColBound` quantifies over **all** real `τ`, and at `τ < 0` the causal guard `τ ≤ t` is
satisfied by *every* `t ≥ 0`, so a kernel truncated only causally has a genuinely nonzero column
mass there and no landed lemma bounds it. `Echo.SchC` repairs the reaction kernel the same way after
the fact (`Echo/SchurAssembly.lean`); here the guard is present from the definition, so no wrapper
layer is needed and the column bound will have a `τ < 0` branch by construction. Every consumer
(`SchurTest.rowSum`, `colSum`, `TKbarE`) integrates `τ` over `Set.Ici 0`, so on the support the
kernel is exactly the source's.

**`s`, `c` and `θ` are explicit parameters, not `LDParameters` fields**, exactly as in `Echo.Sch`.
`eq:P12-majorant` instantiates them at `(P.s, cstar P.s, thetazero P.s)`; stating the kernel
generically is what lets the row and column bounds (P12 items 22–23) be proved once.

**`ass:P12-standing` is carried as P11's landed hypothesis bundle, not as `ass:P10-D`.** The
source's standing assumption for `lem:P12-majorant` includes P10 `ass:P10-D` for `f_ε`, which
`Gevrey/Density/Repair.lean:300` records as *not available to be instantiated* (register entries
`MATH-P10-regprofile`, `MATH-P10-penrose`). `THL_majorant_le` therefore carries, binder for binder,
the bundle `Density.Phiflat_le_Ener` already uses — `hvel`, `hreg`, `hL2`, `hfin`, `hbddE` — plus
`hrho`, measurability in `τ` at each fixed mode of `ρ̂`. This is the substitution the blueprint
records for items 18/20/26 (R9(b)): no stronger than P11, and no weaker. `hrho` is the only one the
proof actually consumes — the `ℓ`-sum/`τ`-integral exchange and the `dτ dw` interchange need it —
and it is carried in the narrowest available form, in `τ` alone rather than jointly in `(τ,w)`.
It is the exact analogue of P11's `hV` on `Gevrey/Density/MajorantBound.lean`.

**`hd`, `hq`, `hathr` and `heps1` are inert here.** They are the standing hypotheses of
`ass:P12-standing` / `ass:P12-params` and are carried for uniformity with P12 items 26–27, which
consume this theorem together with `Density.Phiinfty_le_Ener` and the two Schur operator bounds
(where each is used). `linter.unusedVariables` is switched off for `THL_majorant_le` alone, as for
`Density.THL`.

**`[0,∞)` versus `(0,∞)` (risk R10).** The source takes its `τ`-history over `(0,t)`, while
`SchurTest.TKbarE` integrates `τ` over `Set.Ici 0`. The seam is crossed by the *density* rather
than the domain: `varrhoT` is the zero extension of `ϱ` outside `(0,T]`, and both kernels vanish
off `0 ≤ τ ≤ t`, so enlarging `Ioc 0 t` to `Ici 0` only adds a null contribution. Same device as
`Volterra.Resolvent.wAbsTrunc` for P10.

**`C₁` is written out; the two operator constants are not.** `eq:P12-C1`'s closed form
`C₁ = 2^{σ/2}(3/2)^σC_W'` appears verbatim in the statement. The Schur operator norms of
`Echo.SchC` and `RemK` are *not* part of this statement — they enter at P12 items 24 and 26 — so
the packet's systematic existential-constant weakening does not touch this row.

**No Schur estimate is stated here.** The row bound `lem:P12-rem-row`, the column bound
`lem:P12-rem-col` and the operator bound `thm:P12-rem` are P12 slice 3 and land in
`Reaction/Remainder.lean`.

## Downstream users
P12 item 26 (`thm:P12-main`, `Density.Nb_THL_le`), which factors `THL_majorant_le`'s `w`-integral
(both Schur factors are `w`-free, so the source's Minkowski-in-`w` step is not needed) and then
applies `Echo.exists_schurOperator_norm_SchC` and `Density.exists_schurOperator_norm_RemK`;
and P12 slice 3's `exists_rowBound_RemK` / `exists_colBound_RemK` /
`exists_schurOperator_norm_RemK`, which feed `RemK` to `SchurTest.lintegral_TKbarE_sq_le`.
