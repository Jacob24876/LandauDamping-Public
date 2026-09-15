---
module_path: LandauDamping/Gevrey/Density/EasyHeat.lean
import_path: LandauDamping.Gevrey.Density.EasyHeat
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: production
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-heat
    declaration: lintegral_wblock_le
    status: partial
    divergence: the `lintegral` reading of the landed Bochner statement
      `FieldTrace.integral_thetaepsHeat_mul_gevrey_le`, specialized to the exponents
      `thm:P11-easy` uses (`r = sigma`, `mu = lambda-bar`, `p = s`); the source's lemma is stated at
      free `(r, mu, p)` and is landed in that generality elsewhere.
  - label: lem:P11-heat
    declaration: lintegral_wblock_mul_jbr_le
    status: partial
    divergence: the same `lintegral` reading at the second exponent `r = sigma + s alpha`, which is
      the form the far time branch needs.
  - label: eq:P11-mu
    declaration: lintegral_wblock_muw_eq
    status: partial
    divergence: not the definition of `mu_w` but the consequence of its separation that
      `thm:P11-easy` consumes -- the value of the `dw`-outside double integral as the pair of
      products `(int Phi)(int A_mu V) + (int Phi <w>^{s alpha})(int B_mu V)`. It carries one
      hypothesis the source does not write, measurability in `tau` of `V`.
tags:
  - landau-damping
  - p11
  - gevrey
  - density-source
  - heat-kernel
  - ennreal
---

# The velocity-frequency block of `thm:P11-easy` (P11 item 23, the `w`-half)

## Main theorems
- `s_lt_two`, `lam_zero_nonneg`, `zero_le_sigma_add` — the three parameter facts item 23 needs to
  invoke `lem:P11-heat` at its two exponents and that `Parameters.lean` does not already carry.
- `lintegral_gevreyHeat_le` — the `ℝ≥0∞` reading of item 8's integrand at a free order `r ≥ 0`; the
  Bochner integral is genuinely finite, so `ofReal_integral_eq_lintegral_ofReal` loses nothing.
- `lintegral_wblock_le` — **`∫⁻ Φ ≤ Γ_*(σ, λ̄, s)`**, the first `Γ_*` factor of `eq:P11-Cnl`.
- `lintegral_wblock_mul_jbr_le` — **`∫⁻ Φ·⟨w⟩^{sα} ≤ Γ_*(σ+sα, λ̄, s)`**, the second.
- `lintegral_wblock_muw_eq` — **the separation of `eq:P11-majorant`'s right-hand side**:
  `∫⁻_w Φ(w)·∫⁻_τ μ_w(t,τ)V(τ) = (∫⁻Φ)(∫⁻_τ A_μ V) + (∫⁻Φ⟨w⟩^{sα})(∫⁻_τ B_μ V)`.

## Mathematical role
`lem:P11-majorant` leaves the density source under a `dw` integral against
`Φ(w) = Θ_ε(w)e^{λ̄⟨w⟩^s}⟨w⟩^σ`, paired with `μ_w(t,τ)`. This file discharges that half of item 23.

## Compatibility notes

**No Minkowski inequality in `w` is needed, and that is a departure from the source's own proof.**
Step 3 of `thm:P11-easy` applies Minkowski's integral inequality a second time, in `ℓ²_kL²_t` and to
the `dw`-integral. Here the same conclusion comes out of `eq:P11-mu`'s **separation**
`μ_w(t,τ) = A_μ(t,τ) + ⟨w⟩^{sα}B_μ(t,τ)` (`Density.muw_eq_separated`), which turns the `dw dτ` double
integral into a sum of two *products* of a `w`-integral with a `τ`-integral. The `w`-integrals are
then plain constants, discharged by `lem:P11-heat` once and for all before the Schur step runs. The
route is strictly cheaper and needs no continuous Minkowski inequality in `ℝ≥0∞`.

**The two exponents are exactly the two `Γ_*` factors of `eq:P11-Cnl`**, and both are `ε`-uniform —
which is what makes `C_nl` independent of the regularization.

## Downstream users
`LandauDamping/Gevrey/Density/EasyBound.lean` — `thm:P11-easy`.
