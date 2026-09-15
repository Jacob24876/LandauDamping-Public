---
module_path: LandauDamping/Limit/Existence/Class.lean
import_path: LandauDamping.Limit.Existence.Class
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: lem:P00-field-bound
    declaration: continuousOn_fieldCoeff_time
    status: partial
    divergence: "Not the label's norm bound: what is proved is CONTINUITY IN TIME of the
      regularized field coefficient along the iterate class, which is what the Duhamel integrand
      needs and which the label's proof asserts in passing (`the symbols depend continuously on
      t`) without stating."
tags:
  - landau-damping
  - p20
  - reg-profile
  - existence-theory
  - iterate-class
---

# `LandauDamping/Limit/Existence/Class.lean`

P20 Layer D: **the iterate class of the `alpha = 0` Picard iteration**, written down before the
estimates that use it (`run_acceleration.md` section 1.1).

## The three fields, and the operation that forces each

- `henv` — the pointwise weighted envelope, uniform on the window `[t0 - r, t0 + r]`. Forced by the
  ball estimate and by blueprint section 0.5's pointwise limit.
- `hlip` — Lipschitz continuity in time, uniform in the frequency, in the envelope norm. Forced by
  continuity of the Duhamel integrand in **time** at a frozen frequency, which `heqn`'s
  `HasDerivAt` needs.
- `hfib` — continuity of every velocity fibre. Forced by continuity of the integrand in the
  **velocity frequency**, and by `RegProfileSolution.hmeas`.

`hlip` and `hfib` together give exactly the *joint* continuity the Duhamel integrand needs without
ever asserting joint continuity as a field, by the decomposition
`c_s(k, phi(s)) - c_{s0}(k, phi(s0)) = [c_s - c_{s0}](k, phi(s)) + [c_{s0}(k,phi(s)) -
c_{s0}(k,phi(s0))]`. That is why the class needs no equicontinuity-in-`eta` field — the expensive
thing a joint-continuity field would cost.

**No `L^2` field, no measurability field, no `S3RegX` bundle.** `hfib` gives measurability for free.

## Main definitions

- `RegIterZero` — the class, three fields, on the window `[t0 - r, t0 + r]`.

## Main theorems

- `abs_le_of_mem_window` — **the window-to-absolute bridge**: `|t| <= T` for every `t` in
  `[t0 - r, t0 + r]`, given `hwin : |t0| + r <= T`. The ONLY place the elapsed radius is converted
  into the absolute bound the shear's envelope constants are stated at.
- `base_mem_window` — the base time lies in its own window.
- `abs_sub_base_le_of_mem_window` — the elapsed-time bound `|t - t0| <= r`, the elapsed-role
  counterpart of the bridge.
- `uIcc_subset_window`, `uIoc_subset_window` — `[[t0, t]]` and `Iota t0 t` stay inside the window.
  Simpler than the landed base-`0` forms, whose four-way `le_total` split is unnecessary once both
  endpoints are named.
- `uIoc_sub_subset_window` — `Iota t' t` stays inside the window for **two** window times, neither
  of them the base time. Forced by `Limit.envBound_intervalIntegral_sub`'s asymmetric hypothesis
  list (its bound is over `Set.uIoc t' t` while its two integrability slots are over `t0..t` and
  `t0..t'`); the landed `Limit.regIterZero_duhamelMapZero` builds it inline, and the graded
  construction of P20b spends it at **every** order, so it is named here. Added by P20b Part A;
  needs no base-time hypothesis and no `0 <= r`, since both endpoints are named.
- `aemeas` — measurability of every fibre, from continuity.
- `norm_sub_le` — the time-Lipschitz field, read pointwise.
- `continuousOn_comp` — **the joint-continuity decomposition**: `s |-> c_s(k, phi(s))` is continuous
  on the time interval for *any* continuous frequency path `phi`, which is exactly the shape the
  shear's shifted argument `eta - s.l` and the density trace's argument `s.l` present.
- `continuous_Jeps_fibre_of_envBound` — `J_eps g(k, .)` is continuous whenever the fibre is
  continuous and envelope-bounded. Route: the substitution `xi = eta - w` moves the whole
  `eta`-dependence onto the datum, after which `MeasureTheory.continuous_of_dominated` applies with
  an `eta`-**independent** dominator. The landed `FieldTrace.densityTrace_wellDefined` proves the
  same conclusion from `MixedCoeffL2`, which an envelope-only class does not have.
- `continuousOn_densityTrace_time` — the density trace is continuous in time along the class. The
  increment splits into a piece bounded by `L|s-s0|` (by `hlip`, through the additivity of `J_eps`)
  and a piece handled by the previous item.
- `continuousOn_fieldCoeff_time` — the same for the field coefficient; the mode and component
  prefactors are constants.

## Mathematical role

`DEC-GB-xlow-space` branch **(B1)**, hand-rolled, no bundled space instance. The class is the
minimal set of facts closed under the Duhamel map that also suffices for `heqn`'s pointwise
`HasDerivAt`.

## Downstream users

`Limit/Existence/Continuity.lean`, `Picard.lean`, `Local.lean`, `LocalExistence.lean`.

## Compatibility notes

- The interval is **two-sided**, `[t0 - r, t0 + r]`. `RegProfileSolution.heqn` asks for a two-sided
  `HasDerivAt` at every point of the open window, and a one-sided class cannot supply the left
  derivative at its left endpoint.
- **P20a Part A base-time generalization, disclosed** (`DEC-P20a-window-parameterization` branch
  (A-i), GATE P20a-B branch (B-i)). The landed class was `RegIterZero q0 S L T c` on `[-T, T]`; it is
  now `RegIterZero q0 S L t0 r c` on `[t0 - r, t0 + r]`, and every landed statement is the present one
  at `(t0, r) := (0, T)`. The four window helpers are new; the class's three fields are otherwise
  unchanged, and no fidelity verdict changes (the row above is unaffected — it is about continuity in
  time, not about the interval).

## Deferred tasks

None of its own.
