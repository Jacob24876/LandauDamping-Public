---
module_path: LandauDamping/Gevrey/Density/EasyBound.lean
import_path: LandauDamping.Gevrey.Density.EasyBound
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: partial
source: p11-density-source-easy-terms
alignment:
  - label: thm:P11-easy
    declaration: Nb_easy_le
    status: partial
    divergence: the constant is `Cnl` rather than the source's closed form, differing only in the
      `Csup` factor (this repository's explicit sup-embedding constant in place of the source's
      `C^B_sup`, decision 4 of the blueprint); the right-hand side is at `Nb`, the punctured-lattice
      density functional, as every P11 statement in this repository is; and hypotheses are carried
      that the source's display does not write -- the two measurability assumptions `hV` and `hrho`,
      item 19's junk-value guards `hL2`, `hfin` and `hbddE`, and the naming/regularity pair `hvel`,
      `hreg`, all quantified over the time window. `hsplit` is a naming hypothesis for
      `T_LH + T_HH`, as the source intends, not an added assumption. The blueprint's `0 < T` turned
      out unnecessary and is absent, which is a strengthening.
  - label: eq:P11-Cnl
    declaration: Cnl
    status: partial
    divergence: identical to the source's constant except that the `Csup` factor is this
      repository's explicit sup-embedding constant rather than the source's `C^B_sup` (decision 4).
      Both are explicit and both preserve the only properties any consumer reads -- finiteness,
      positivity, and independence of `T`, of `eps`, of `f_eps` and of the datum.
  - label: cor:P11-easy-verbatim
    declaration: Nb_easy_le
    status: partial
    divergence: the corollary is the verbatim proposition read through the splitting of
      `def:P11-split` and with the implicit constant made explicit; the Lean declaration is the
      explicit-constant theorem itself, whose left-hand side is the weighted functional `Nb` rather
      than the first pass's unweighted mixed norm, and whose constant is `Cnl` (see the
      `thm:P11-easy` row).
  - label: prop:P11-easy-verbatim
    declaration: Nb_easy_le
    status: partial
    divergence: the first-pass statement, discharged only in the reading its own corollary gives it
      -- the weighted functional `Nb` on the left and the explicit `Cnl` in place of the implicit
      constant. The unweighted mixed norm of the first pass is not separately formalized.
tags:
  - landau-damping
  - p11
  - gevrey
  - density-source
  - schur-test
  - volterra
  - ennreal
---

# `thm:P11-easy` — the density source's easy terms (P11 item 23, the packet's headline)

## Main definitions
- `Cnl` — **`eq:P11-Cnl`**, the nonlinear constant.

## Main theorems
- `rpow_half_sq`, `ofReal_rpow_half`, `rpow_half_lintegral_const_mul` — the `ℝ≥0∞` root bookkeeping:
  `(x²)^{1/2} = x`, `ofReal x ^{1/2} = ofReal √x`, and `‖c·f‖_{L²} = c‖f‖_{L²}` for a finite `c`.
- `zero_le_C_W` — **`(H_W)` forces `C_W ≥ 0`**; `d ≥ 1`, so a nonzero mode exists and `(H_W)` bounds
  a nonnegative quantity by `C_W`. Carrying `0 ≤ C_W` as a hypothesis would be a needless divergence.
- `Cnl_pos` — positivity of the constant, at `0 < C_W`.
- `sqrt_schur_one`, `sqrt_schur_two` — **the two Schur constants**,
  `√(5^{b/2}c_ν·2·5^{b/2}) = 5^{b/2}√(2c_ν)` and `√(C_gap c_ν·(π/2)C_gap) = C_gap√(πc_ν/2)`.
- `ofReal_wAbs_Tnl_le` — **item 22 with `μ_w` separated and the `τ`-domain widened to `[0,∞)`**, i.e.
  the pointwise bound in the exact shape the two `k`-diagonal Schur applications consume.
- `Nb_easy_le` — **`thm:P11-easy` (`eq:P11-easy`, `eq:P11-Cnl`), the deliverable**, and with it
  `cor:P11-easy-verbatim` and `prop:P11-easy-verbatim`.

## Mathematical role
`N_b[T_{LH}+T_{HH}](T) ≤ C_nl·N_b[ρ](T)·Ener_ε(T)`, with `C_nl` depending only on
`(d,q,m,s,σ,b,a,δ,λ_∞,C_W)`. The independence of `T`, of `ε`, of `f_ε` and of the datum is the whole
point of the packet, and it is visible on the statement: neither `T` nor `eps` nor `Tnl` nor the
profile family occurs in `Cnl d ⌊m⌋₊ P C_W`.

The route, and where each landed piece enters:

1. **Item 22** (`majorant_le`) bounds the weighted modulus at a single `(t,k)` by
   `C_*·∫⁻_w Φ(w)∫⁻_τ μ_w(t,τ)V(τ,k)`.
2. **The `w`-integral is discharged first** (`EasyHeat.lean`), through the separation of `eq:P11-mu`;
   what is left is `Γ_*(σ)·∫⁻_τ N₁V + Γ_*(σ+sα)·∫⁻_τ Ñ₂V`.
3. **The two `τ`-integrals are two Schur applications**, at the `k`-diagonal kernels `N₁` and `Ñ₂`
   (`Base/SchurTestENN.lean` over `Gevrey/Density/SchurBridge.lean`'s four `[0,∞)` bounds), and one
   Minkowski (`ENNReal.lintegral_Lp_add_le` at `p = 2`) adds them.
4. **Items 20 and 19** turn `‖G‖_{L²(ν)}` into `latticeBracketConst·C_sup·Ener_ε·N_b[ρ]`
   (`EasyDensity.lean`).

## Compatibility notes

**The two Schur applications are genuinely two, and the constant says so.** `eq:P11-Cnl`'s bracket is
a *sum*: `5^{b/2}√(2c_ν)Γ_*(σ) + C_gap√(πc_ν/2)Γ_*(σ+sα)`. The first summand is `√(A₁B₁)` at the
near-branch kernel paired with the heat integral at `r = σ`; the second is `√(A₂B₂)` at the far-branch
kernel paired with the heat integral at `r = σ+sα`. The blueprint's sketch describes a *single* Schur
application at the kernel `N₁+N₂`; that reading cannot produce this constant, and the split into two
applications plus one `L²` triangle inequality is what does.

**Where the two `Γ_*` factors attach.** `⟨w⟩^{sα}` belongs to the *heat* integral, not to the Schur
constant, which is why `SchurBridge.lean` states the far-branch bounds at `tk2base` (that is, `N₂`
with its single `w`-factor already stripped) rather than at `N₂` itself.

**Hypotheses.** `hsplit` is item 22's naming hypothesis for `T_{LH}+T_{HH}`, written out from
`eq:P11-Hnl` and `lem:P11-partition` — the same pattern as item 14's `hHin`.
`hvel`/`hreg`/`hL2`/`hfin`/`hbddE` are item 19's, quantified over `[0,T]`. `hV` is item 22's
measurability assumption, `hrho` is `EasyDensity.lean`'s. `hW` is `(H_W)` in the weak form of
correction C3, and `0 ≤ C_W` is *derived* rather than assumed (`zero_le_C_W`).

**The blueprint's `hT : 0 < T` is absent.** It is never used: at `T ≤ 0` the time window is empty and
both sides are handled uniformly. Same strengthening as item 22.

**The outer regularizing factor is a slot, generalized in the P11 slice-3 commit.** `Nb_easy_le`
and `ofReal_wAbs_Tnl_le` were landed in slice 2 with `hsplit`'s outer factor hard-coded as
`σ_ε(k,ξ)²`. Under `def:P11-Pi` the repaired equation `eq:P11-Hnl-flat` carries `Π_ε(k)·σ_ε(k,ξ)`
there instead, so slice 3 replaced the concrete factor by an **arbitrary bounded symbol** `m` with
`|m| ≤ 1` — exactly the shape item 12 already used for `H^in`. This is a strengthening: the landed
statements are recovered at `m = fun k ξ => σ_ε(k,ξ)²`, and `lem:P11-repair-inert`
(`Gevrey/Density/Assembly.lean`) instantiates the same theorem at the repaired factor, so
`thm:P11-easy` holds for both models with the same `C_nl` and is proved once. The **inner**
`σ_ε(k−ℓ, ξ−ℓτ)` is untouched: it comes from the equation's inner `S_ε`, which the repair does not
move. No estimate changed; only `enorm_Tnl_le`'s Step-1 discard does, from `σ_ε² ≤ 1` to
`|m| ≤ 1`.

## Downstream users
P12 and P13 consume this together with `thm:P11-initial` (`Nb_Hin_le`); the pair is the whole of the
packet's mathematical output, and both are **repair-independent** — no declaration of slices 1–2
mentions `Jeps` or `Π_ε`.

## Deferred tasks
None. Slice 2 of the P11 blueprint closes with this item; slice 3 (the repair, items 24–30) is
tracked separately.
