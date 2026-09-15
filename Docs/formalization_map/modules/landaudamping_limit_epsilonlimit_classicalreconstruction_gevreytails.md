---
module_path: LandauDamping/Limit/EpsilonLimit/ClassicalReconstruction/GevreyTails.lean
import_path: LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction.GevreyTails
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - gevrey
  - lattice-summability
  - tail-estimate
---

# Gevrey-exponent tails: a sub-exponential of any order beats every polynomial

## Main definitions

- `gevreyTailConst` — the Gevrey tail constant `K(c,s,q) = ((q/s)/c)^{q/s}·e^{-q/s}`, the **exact maximum** of `x ↦ x^q e^{-c x^s}` on `[0,∞)`, taken from the landed `Analysis.rpow_mul_exp_neg_rpow_le`. A named constant, never evaluated, and deliberately **not** uniform as `s ↓ 0` or `q ↑ ∞`.

## Main theorems

- `gevreyTailConst_pos` — `0 < K(c,s,q)` for `c > 0`, `s > 0`, `q ≥ 0`; at `q = 0` the constant is `1` by the `Real.rpow` convention `0 ^ 0 = 1`, and above it the base `q/s/c` is positive.
- `exp_neg_mul_rpow_le_rpow_neg` — **arbitrary polynomial decay from a Gevrey exponential**: `e^{-c x^s} ≤ K(c,s,q)·x^{-q}` at every `x > 0`, for every `c > 0`, every Gevrey order `s > 0` and every polynomial order `q ≥ 0`. This is the base library's sharp bound divided by `x^q`, and it is the form both comparison arguments consume, since it converts a Gevrey-exponential bound into a `p`-series comparand at whatever order a convergence threshold demands.
- `summable_exp_neg_mul_latticeBracket_rpow` — **`∑_{k ∈ ℤ^d} e^{-c⟨k⟩^s} < ∞`** for every `c > 0` and every `s > 0`, by comparison with the landed lattice `p`-series `summable_latticeBracket_rpow_neg_of_lt` at the concrete order `q₀ = d + 1 > d`.
- `integrable_pow_norm_mul_exp_neg_mul_jbr_rpow` — **`∫_{ℝ^d}‖η‖ⁿ e^{-c⟨η⟩^s} dη < ∞`** for every `c > 0`, `s > 0`, `n : ℕ`. Two pointwise steps: `norm_le_jbr` trades the norm for the bracket, then the decay bound at order `q = n + d + 1` pays for `⟨η⟩ⁿ` and leaves the landed `integrable_jbr_rpow_neg` comparand `⟨η⟩^{-(d+1)}` over.
- `integrable_exp_neg_mul_jbr_rpow` — the `n = 0` case in the shape dominated-convergence bounds want, with no spurious `‖η‖^0` factor.

## Mathematical role

`ClassicalReconstruction/Decay.lean` proved its two tail facts at the **analytic endpoint** `s = 1`,
and its own scope note recorded the gap: *"a `s < 1` version would need their `e^{-c⟨·⟩^s}` analogues
and nothing else."* This module is those analogues, and the gap is not hypothetical — it is forced
by this project's parameter record. `LDParameters` carries `hs_lo : 1/3 < P.s` together with
`hs : P.s < P.sstar` and `hsstar : P.sstar ≤ 1`, so `P.s < 1` **strictly**, and the project's actual
Gevrey weight `exp (lam · ⟨k,η⟩^{P.s})` therefore never delivers an analytic-endpoint bound. Every
consumer that wants summability or integrability out of the weight the parameters actually supply
needs the statements here rather than the ones in `Decay.lean`.

The mechanism is deliberately thin, and the scalar content is **not proved here**: it is the landed
`Analysis.rpow_mul_exp_neg_rpow_le` (`AnalysisBase/Analysis/PolyExpSharp.lean`, promoted out of this
repository at `PROM-P20-gaussian-gevrey` and already consumed by five modules of this one), read as
a decay bound and then spent twice — once against the landed lattice `p`-series and once against the
landed velocity-fibre `p`-series of `Limit/Existence/Barrier/L2Class.lean`. Nothing here re-derives
a convergence or a scalar maximum; the module's whole content is the bookkeeping that turns "a
Gevrey-order exponential outranks every polynomial order" into the two landed comparands at the
concrete order `q₀ = d + 1`.

## Downstream users

- `ClassicalReconstruction/Decay.lean` — `HasMixedGevreyDecay.integrable_fiber`,
  `fiberMass_le` and `summable_fiberMass` are exactly the two statements here read at the split
  rates `lam/2`, after `norm_le_split` divides the joint weight into its lattice and
  velocity-frequency slots. This is why the lattice statement here is phrased at `latticeBracket`
  and not, as at the analytic endpoint, at `latticeNorm`: `latticeBracket k ≤ mixedBracket k η` is
  the split with no loss.
- `ClassicalReconstruction.lean` — `continuous_profileReconstruction_position` consumes
  `integrable_exp_neg_mul_jbr_rpow` as its dominated-convergence majorant.

## Compatibility notes

**Why `latticeBracket` and not `latticeNorm`.** The predecessor `summable_exp_neg_mul_latticeNorm`
is stated at `|k|`; this one is stated at `⟨k⟩ = √(1+|k|²)`. `⟨k⟩` is already the base of the landed
lattice `p`-series, so the comparison is direct instead of routed through a second estimate, and
`latticeBracket k ≤ mixedBracket k η` is what splits the project's joint weight into its lattice
slot. The two statements are not comparable in strength as written: at `s = 1` the `|k|`-form is
the sharper one (`|k| ≤ ⟨k⟩`), which is why `Decay.lean` retains it.

**Both convergences are spent at a concrete order, not a variable one.** The two landed `p`-series
facts carry the threshold `q₀ > d`; this module instantiates them at `q₀ = d + 1` rather than
exposing `q₀`. That costs nothing, because the polynomial order in the scalar bound is arbitrary —
a Gevrey exponential pays for any order — and it keeps the statements free of a threshold hypothesis
that would then propagate to every consumer.

**No uniformity in `s` is claimed, and none is available.** `K(c,s,q) → ∞` as `s ↓ 0`. That is the
honest content of a Gevrey-order tail bound, and it is why the constant is a named `def` with its
own positivity lemma rather than an inlined expression.

**The scalar layer lives in `AnalysisBase`, deliberately.** An earlier draft of this module proved
its own workhorse `x^q e^{-c x^s} ≤ ⌈q/s⌉₊!/c^{⌈q/s⌉₊}` on the ray `x ≥ 1`, together with a natural-
exponent lemma and a factorial constant. That layer was **deleted** before landing in favour of
`Analysis.rpow_mul_exp_neg_rpow_le`, which is stronger on both axes (all of `[0,∞)`, and the attained
maximum rather than a rounded-up factorial) and was already in the import closure. The consequences
are visible in the interface: `gevreyTailConst_pos` now carries `0 < s` and `0 ≤ q` (the sharp
constant is not sign-stable without them, whereas a factorial constant would have been
unconditional), and `exp_neg_mul_rpow_le_rpow_neg` holds at every `x > 0` rather than only on
`x ≥ 1`. Register entry `PROM-R8-gevreytails-scalar-layer` records the decision and its date.

**No `alignment:` rows.** These are elementary calculus facts stated in the shape this project's
Gevrey weight needs; no source label in `cleanLD.tex` states them, and the page `source:` records
only which development they belong to. The mathematical content they discharge is the `s < 1`
remark in `Decay.lean`'s scope note.

## Deferred tasks

None. Every declaration is unconditional — no hypothesis class, no undischarged assumption, no
threshold beyond `c > 0`, `s > 0` and `q ≥ 0`.
