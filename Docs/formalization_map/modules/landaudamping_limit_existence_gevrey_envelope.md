---
module_path: LandauDamping/Limit/Existence/Gevrey/Envelope.lean
import_path: LandauDamping.Limit.Existence.Gevrey.Envelope
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: ass:P07-f0
    declaration: gevBound_equilibrium_zero
    source: p07-energy-linear-background
    status: proved
    divergence: "Only the label's Gevrey/moment budget clause, at the zeroth velocity moment alone.
      The landed `EquilibriumClass.hG0bd` is exactly this inequality on the velocity fibre, and the
      mode collapses by `Limit.mixedBracket_zero_mode` because the equilibrium is spatially
      homogeneous. The label's per-derivative `L^2_v` display is not restated here (register entry
      `MATH-P07-F2`). Nothing is spent: unlike `Limit.envBound_equilibrium_zero`, the Gevrey factor
      is kept rather than traded for a polynomial weight."
  - label: eq:P00-equilibrium
    declaration: GevData
    status: partial
    divergence: "The equilibrium's velocity-moment Gevrey decay is a HYPOTHESIS of this
      development, and a pointwise mode-uniform one on the coefficient carrier -- the source states
      it as an `L^2_v` bound on `e^{lambda_* <grad_v>^{s_*}} <v>^N f^0`. It is also stated only on
      the truncated range `|alpha| <= floor m`, the same divergence as blueprint item 18's
      `Limit.MomentData`, because Part B never needs more."
  - label: def:P00-Xast
    declaration: GevData
    status: partial
    divergence: "The datum's Gevrey envelope is likewise a mode-uniform pointwise HYPOTHESIS on the
      coefficient carrier, on the truncated range `|alpha| <= floor m`. The source's `X_*` is an
      `L^2_{z,v}` norm carrying velocity moments up to a fixed order `M`, not a pointwise envelope.
      The mode-uniformity is what `Limit.InitialClass.hbddin` cannot supply -- see
      `Limit.gevBound_datum` and the Compatibility notes."
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - gevrey
  - envelope
---

# `LandauDamping/Limit/Existence/Gevrey/Envelope.lean`

P20b **Layer G2, part 1** — the Gevrey envelope predicate, its algebra, and the two readings of
the landed admissibility classes. Blueprint items 42–45. The three term estimates that consume the
predicate are `Gevrey/Terms.lean` (items 46–49); the scalar atoms it is built on are
`Gevrey/Gain.lean` (items 39–41).

## Main definitions

- `GevBound` — **item 42**, the Gevrey-weighted counterpart of the landed `Limit.EnvBound`:
  `e^{lambda <k,eta>^s} ||c(k,eta)|| <= G`, at one time and one multi-index. A `Prop`, for the same
  reason `EnvBound` is one — the supremum need not be attained or finite, and `sup` would take
  Mathlib's junk value.
- `GevData` — **item 45**, Part B's Gevrey hypothesis bundle: mode-uniform Gevrey envelopes for the
  equilibrium's and the datum's velocity moments, at the fixed radius `lambda_1` and exponent
  `s_*`, on the **truncated** range `|alpha| <= floor m`.

## Main theorems

- `nonneg`, `norm_le`, `mono`, `mono_radius`, `zero`, `sub`, `add`, `sub'`, `const_mul` — the
  algebra of the predicate (all in namespace `GevBound`). `mono_radius` is the step item 52 takes
  when it replaces `lambda_1` by `lam Pp tau`.
- `real_const_mul` — a real scalar multiple, in the spelling the Leibniz sums produce.
- `toEnvBound` — **the one implication between the two envelopes**: a Gevrey envelope at a positive
  radius is a polynomial envelope at *every* nonnegative order, with the sharp constant of
  `Analysis.rpow_mul_exp_neg_rpow_le`. There is no converse and there can be none
  (`MATH-P20-gevrey-upgrade`).
- `norm_le_exp_neg`, `gevBound_of_norm_le_exp_neg` — the pointwise decay form and its converse
  packaging, which is how a class hypothesis is read as an envelope.
- `gevBound_finsetSum` — a finite sum of Gevrey-bounded fields, with the sum of the constants; the
  shape every Leibniz expansion in Layer G2 needs.
- `gevBound_equilibrium_zero` — **item 43**, `ass:P07-f0`'s Gevrey budget read off
  `EquilibriumClass`. Strictly easier than the landed `Limit.envBound_equilibrium_zero`, which
  additionally spends the Gevrey factor on a polynomial weight.
- `gevBound_datum` — **item 44**, the datum's Gevrey envelope **at one mode**, off
  `InitialClass.hbddin` and `1 <= sobolevGevreyWeight`.
- `zero_mem_range`, `hgevin`, `hgevf0`, `Gf0_nonneg`, `Gin_nonneg` — `GevData`'s readers (namespace
  `GevData`). `hgevin` is the mode-uniform datum envelope that item 44 cannot supply.

## Mathematical role

Part B's whole mechanism is that the right-hand side of `eq:reg-profile` has a Gevrey envelope that
does **not** depend on the solution's — so this predicate is only ever *concluded*, never iterated,
and there is no Gevrey fixed point anywhere in the packet. That is why `GevBound` carries no
Picard-side algebra (no Lipschitz form, no telescope) even though `EnvBound` does.

## Interval and regime

Every `d`, every real `lam`, `s`, `G`; no time and no `eps` appears in this module. The individual
lemmas gate `0 <= lam` (for `norm_le`), `0 < lam`, `0 < s` (for `toEnvBound`) and `lam' <= lam`
(for `mono_radius`) where they need it and nowhere else. `gevBound_equilibrium_zero` and
`gevBound_datum` is at the class's own `(lambda_1, P.s)` since R2 Stage C retyped
`Limit.InitialClass.hbddin` (`MATH-MAIN-same-exponent`). `GevData`'s two fields are now at
**different** exponents and that difference is the source's: `hingev` at `(lambda_1, P.s)`, the
datum's; `hf0gev` at `(lambda_1, s_*)`, the equilibrium's, bridged down by
`GevBound.mono_exponent_down` wherever it meets the `P.s` chain.

## Compatibility notes

- **P13's H27–H31 are field positions in `GlobalData13`'s signature, not labels in the source tex.**
  Blueprint item 44 cites its statement as "P13 H31"; following the precedent recorded on
  `landaudamping_limit_admissible.md`, that is **not** a citable label and `gevBound_datum`
  therefore carries no `alignment:` row of its own. Its narrowing is recorded instead in the two
  `GevData` rows above and in the module docstring, since `GevData.hingev` is what closes the gap.
- **`gevBound_datum` and `GevData.hingev` are both at `P.s`, and differ only in the uniformity.**
  `gevBound_datum` moved there in R2 Stage C (it reads `hbddin`, retyped then) and has **no
  consumer in the tree**, so its retype cost nothing. `hingev` moved in the final stage
  (2026-09-04), which cost the carrier sweep the register entry had priced: the whole of
  `Limit/Existence/Gevrey/` and its downstream consumers moved with it.
  `MATH-MAIN-same-exponent` is closed.
- **`gevBound_datum` is per mode, `GevData.hingev` is uniform in it.** `InitialClass.hbddin` is a
  `BddAbove` for each `k` separately, so the constant it produces depends on `k`; a `GevBound`
  needs one constant for all modes. Carrying the mode-uniform form as a hypothesis was the
  pre-approved branch — the alternative, a mode-uniform strengthening of the landed and audited
  `Limit.InitialClass`, edits a landed structure for one constant.
- **Duplicate short names.** `GevBound.{nonneg, norm_le, mono, zero, sub, add, sub', const_mul}`
  are short-name twins of `Limit.EnvBound.{...}` on
  `landaudamping_limit_existence_envelope.md`; `GevData.{Gf0_nonneg, Gin_nonneg, hgevin, hgevf0,
  zero_mem_range}` are new. Every genuine collision is declared in
  `Docs/formalization_map/duplicate_declarations.txt`.

## Downstream users

`Gevrey/Terms.lean` (items 46–49), `Gevrey/Closure.lean` (Layer G3), `Gevrey/Weighted.lean` and
`Gevrey/Fields.lean` (Layer G4), where the envelope becomes `GlobalData13`'s `hreg`/`hL2`/`hfinA`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- None of its own. `Gevrey/Gain.lean` (blueprint items 39–41) now has its own module page
  (`landaudamping_limit_existence_gevrey_gain.md`), closing the P20b Part B audit's finding B1.

## R2 — the same-exponent datum migration (`MATH-MAIN-same-exponent`, closed 2026-09-04)

`Limit.GevData.hingev` -- the mode-uniform **datum** envelope, and the object this register entry
came down to -- is stated at `P.s`, the exponent `cleanLD.tex` `thm:MV` measures `h^in` at and
states scattering at. `Limit.GevData.hgevin` moved with it. `Limit.GevData.hf0gev` did **not**: it
is the *equilibrium*'s envelope, `ass:P07-f0` measures `f^0` at `e^{lambda_0 |grad_v|}`, and the
two exponents differ in the source.

One new declaration makes the split work:

- `GevBound.mono_exponent_down` -- `GevBound lam s' G c -> s <= s' -> GevBound lam s G c`, at
  `0 <= lam`, with the **same** radius and the **same** constant. `1 <= <k,eta>` makes
  `<k,eta>^s <= <k,eta>^s'` (`CylinderFourier.mixedBracket_rpow_le_rpow`), so the weight only
  decreases. It is *not* `mono_radius`'s twin: that one shrinks the radius at a fixed exponent.

There is no converse and there cannot be one, which is why `hingev` had to move rather than being
bridged: an `s`-envelope on the datum does not give the `s*`-envelope the old carrier chain
demanded. `hf0gev` is the only place the exempt equilibrium path enters the `P.s`-typed carrier,
through `Limit.gevBound_gradVCoeff_total` in `Limit/Existence/Gevrey/Closure.lean`.

`gevBound_equilibrium_zero` and `gevBound_datum` are unchanged (the first is equilibrium, the
second was already at `P.s` from R2 Stage C).

## R11 Part A -- `gevBound_datum` at a parameter radius (2026-09-11)

`gevBound_datum` takes `{lam' : R} (IC : Limit.InitialClassAt P lam' f_in)` and concludes at
`e^{lam' <k,eta>^{s}}`. At `lam' = P.lam1` this is the landed statement verbatim; the item is a
strict generalization and no consumer exists to be affected. It is **subsumed** by R11 Part A's
`Limit.initialClass_of_momentGev`, which produces the mode-uniform envelope the class could not
supply -- the declaration is kept because retiring it is a documentation edit in three files and
generalizing it costs two lines.
