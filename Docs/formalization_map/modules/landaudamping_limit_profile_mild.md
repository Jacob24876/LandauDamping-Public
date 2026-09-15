---
module_path: LandauDamping/Limit/Profile/Mild.lean
import_path: LandauDamping.Limit.Profile.Mild
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p10-density-volterra-reduction
alignment:
  - label: eq:P10-D-duhamel
    declaration: profile_duhamel_zero
    status: partial
    divergence: "The source derives the interval integrability of the right-hand side from
      `ass:P10-D`'s `C^1`-into-`X_*` hypothesis together with the boundedness of the mixed transform
      on `X_*`; on the coefficient carrier there is no `X_*`, so integrability at the frozen
      `(k, eta)` is an explicit hypothesis. It is the weakest form of the source's own assumption and
      is exactly what `ass:P10-D` is for."
  - label: eq:P10-D-duhamel
    declaration: profile_duhamel
    status: partial
    divergence: "Carries, since the 2026-08-22 truncation of `RegProfileSolution` (GATE P20-B branch
      (B-gamma)), an explicit `halpha : alpha in multiIndexLeDeg d floor(P.m)`: the bundle's `heqn`
      no longer holds outside that finite range, so neither does its Duhamel form. Every other
      divergence recorded on this page is unchanged. Register entry
      `DEC-P20-moment-construction`."
    divergence: "The same added integrability hypothesis as `profile_duhamel_zero`, at every
      multi-index rather than at `alpha = 0`; the source states the Duhamel formula at the top moment
      only, so this is strictly more general in `alpha` and strictly weaker in its hypotheses for the
      reason above."
  - label: eq:P10-D-step2
    declaration: profile_duhamel_trace
    status: partial
    divergence: "Two recorded narrowings. (i) `J^flat_eps` is the landed repaired regularizer
      `M_theta_eps Pi_eps`, so the outer symbol of the traced identity is `Pi_eps(k)` where the
      source's display carries `sigma_eps(k,xi)` -- the P11 repair recorded in
      `MATH-P11-repair-intake`. (ii) The Fubini interchange the source justifies from `ass:P10-D`'s
      absolute integrability on `[0,t] x R^d` is carried as the explicit hypothesis `hFubini`, along
      with the two integrability hypotheses that license splitting the `xi`-integral."
  - label: lem:P10-bg-symbol
    declaration: Jeps_regBg_trace
    status: partial
    divergence: "The source's Step-3 display carries `sigma_eps(k,xi)` as the outer symbol; the
      landed `J^flat_eps = M_theta_eps Pi_eps` gives `Pi_eps(k)` instead, per the repair recorded in
      `MATH-P11-repair-intake`, so the `J_eps Phi` half of `eq:P10-D-step2` carries no Gaussian
      factor at all. Nothing else differs: the collapse of the `l`-sum, the equilibrium evaluated at
      `xi - tau k`, and the `+k.(xi - k tau)` sign are the source's, proved rather than asserted. The
      blueprint's `hint` binder is dropped -- the integrand is rewritten pointwise, so both sides are
      the junk value `0` together on the divergent branch and no integrability is needed."
  - label: eq:P10-D-step2
    declaration: Jeps_regQuad_trace
    status: partial
    divergence: "The quadratic half of the same Step-3/Step-4 pair. The source's Step-4 display
      carries `sigma_eps(k,xi)^2`, the two factors being one from `J_eps` and one from the equation's
      outer `S_eps`; under the landed repair the `J_eps` factor becomes `Pi_eps(k)`, so the product
      is `Pi_eps(k) sigma_eps(k,xi)`. The `l`-sum is over the full lattice rather than the source's
      punctured one, which is the same number because the `l = 0` summand carries
      `E_eps(tau,0) = 0` (`FieldTrace.fieldCoeff_zero`, no hypothesis)."
tags:
  - landau-damping
  - p10
  - p11
  - duhamel
  - density-trace
---

# `LandauDamping/Limit/Profile/Mild.lean`

P10 Layer C: the mild form of `eq:reg-profile` at a frozen frequency, and the density trace obtained
by pushing it through `J^flat_eps` and evaluating at `eta = t.k`.

## Main theorems

- `profile_duhamel` — `eq:P10-D-duhamel` at **every** multi-index:
  `intervalIntegral.integral_eq_sub_of_hasDerivAt` against `heqn`. The whole point of the profile
  formulation, in the source's own words: "the equation is an ODE in `t` at each frozen `(k, eta)`",
  so this is a fundamental theorem of calculus and nothing more.
- `profile_duhamel_zero` — the same at `alpha = 0` in `regQuad` spelling, grouped as
  `-(regBg + regQuad)` because that is the grouping `eq:P10-D-step2` and `Density.bgTrace` use.
  Unconditional in `GATE-E`, via `regQuadMoment_zero`.
- `profile_duhamel_trace` — `eq:P10-D-step2`: the mild form traced through `J^flat_eps` at
  `eta = t.k`, after splitting the `xi`-integral and swapping it with the `s`-integral.
- `Jeps_regBg_trace` — `lem:P10-bg-symbol`: the background term's trace, with the shear sum
  collapsed to its single surviving term. **No integrability hypothesis.**
- `Jeps_regQuad_trace` — the quadratic term's trace, with both regularizers: `Pi_eps(k)` outside the
  `xi`-integral and `sigma_eps(k,xi)` inside.

## Mathematical role

This is what P10 Layer D needs from an equation, and it needs only `alpha = 0` at a fixed `(k,eta)`
plus the trace. `Profile/Volterra.lean` then matches the background summand against
`Density.bgTrace` and discharges `Density.volterra_flat`'s `hprofile`.

## Downstream users

`Profile/Volterra.lean` (`V3` consumes `profile_duhamel_trace` and `Jeps_regBg_trace`). P10 Layer
D's own estimates, once written, consume the same two.

## Compatibility notes

- **The `Pi_eps`-versus-`sigma_eps` correction is blueprint finding F2, and it is confirmed by two
  earlier packets rather than read off the tex.** `Density.bgTrace` (`Gevrey/Density/Repair.lean`)
  already carries `(Pieps eps k : C)` and no Gaussian, and
  `Gevrey/Density/BootstrapImprovement.lean:181-192` already carries
  `Pieps eps k' * sepsSymbol eps k' xi` for the *quadratic* term. That asymmetry — `Pi_eps` alone for
  the background term, `Pi_eps sigma_eps` for the quadratic one — is reproduced here exactly: the
  background term has no outer `S_eps` (its second factor is `grad_v f^0`), while the quadratic term
  carries `eq:reg-profile`'s own outer `S_eps`. Two modules written by two earlier packets
  independently agree with the corrected chain, and the tex is the outlier.
- **The two `Complex.I` conventions meet in `Jeps_regBg_trace` and are not cancelled there.**
  `fieldCoeff` carries `-i k_j W(k)`, `gradVCoeff` carries `+i eta_j`, and their product is the
  source's `+k.(xi - k tau)` (`eq:P10-two-i`). `Density.cdot_fieldSymbol_smul_I` already did that
  cancellation once, inside `bgTrace_eq_neg_Kflat_mul`; `run_acceleration.md` §3.3 says once only, so
  both symbols are kept in their landed spelling and `Profile/Volterra.lean` matches them factor by
  factor.
- **Items 17 and 18 need no integrability hypothesis at all**, unlike items 15 and 16: they rewrite
  an integrand pointwise, so both sides are Mathlib's junk value `0` together on the divergent
  branch. The blueprint's `hint` binder on item 17 is therefore dropped.
- `intervalIntegral.integral_const_mul` is stated at a general normed division ring, so `rw` cannot
  see through the instance path at `C` — the same `AGENTS.md` hazard as the general-normed-space
  Leibniz lemma. `profile_duhamel_trace` crosses it with an explicit `have` closed by `exact`.

## Deferred tasks

- None specific to this module. The integrability and Fubini hypotheses are `ass:P10-D`'s content and
  are meant to be supplied by a consumer that has a carrier-level regularity statement; there is no
  `X_*` on this side to derive them from.
