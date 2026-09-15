---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/CalC.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.CalC
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-Cdef
    declaration: calC_witnessMainData_eq
    status: partial
    divergence: >-
      The source's `C_alpha := <B w_alpha, [B,L] w_alpha>` is evaluated in **closed form** here, but
      only at the exhibited datum `witnessMainData` and only at the specialization `d = 1`,
      `l0 = latticeOne`, `alpha = 0`, `sigma = 1`, `lam = 0`; `eps`, `tau > 0`, `s` in `[0,2)`, the
      order `m` and the time `t` (of either sign and any size) are free. The identity is stated for
      `2 pi` times the pairing rather than for the pairing itself, the normalization sitting on the
      left where the source-normalized Plancherel identity puts it. `sigma + 1 = 2` and `lam = 0` are
      what make the weight a polynomial and a closed form exist at all; `alpha = 0` is what makes the
      integrand real. Every fixed value lies inside the datum's own admissible range, so the datum is
      unchanged by the evaluation. General parameters are open and filed as
      `MATH-P08-calC-general-parameters`.
  - label: eq:P08-Cdef
    declaration: calC_witnessMainData_ne_zero
    status: partial
    divergence: >-
      The nonvanishing of the source's `C_alpha` is proved at the exhibited datum at the same
      specialization as the closed form above, with the **additional hypotheses `2 <= tau` and
      `t /= 0`**. `2 <= tau` forces `a = tau + eps^2 >= 2`, which is what makes both sign
      polynomials negative for every `t`; it is satisfiable and is not tight (at `a = 2` they are
      `-11` and `-491`). `t /= 0` is **necessary, not cautious**: `calC_witness_eq_zero_of_t_eq_zero`
      proves the pairing is exactly `0` at `t = 0` for this datum, at every `d` and every other
      parameter. The source does not state a nonvanishing claim for `C_alpha` at all, so this is a
      statement about the exhibited datum rather than a formalization of a source assertion; it is
      recorded against the definition's label because that is the object it is about.
  - label: eq:P08-t0-exact
    declaration: calT_witnessMainData_eq_calC
    status: partial
    divergence: >-
      Transcribed from the approved blueprint's item 36, with the source's symbols rendered in ASCII
      as every page here does. Only the second equality of the cited display is formalized -- that
      `calT_0` equals `calC_0` because `calV_0`, `calS^in_0` and `calS^out_0` are empty sums; the
      source's first equality, which rewrites the left side as the physical pairing
      `<F_0, B S_eps(F_eps . grad_v S_eps f_eps)>`, is not formalized. In the other direction the
      statement here is stronger than the source's, which is asserted only at `t = 0` and `m = 0`,
      whereas this holds at every real `t` and every `m`.
tags:
  - landau-damping
  - nonvacuity
  - commutator
  - gaussian
  - sobolev-gevrey-weight
---

# P08 Stage C -- `C_0 != 0` at the witness, for every `t != 0`

**The deliverable of `_formalization/p08_calC_nonzero.blueprint.md`.**
`Witness/CalCKernel.lean` collapsed the five-mode sum of `eq:P08-Cdef` to one Gaussian times a
polynomial kernel plus its reflection; `AnalysisBase`'s `GaussMoments` supplies the moments. This
module
integrates, reads off the sign, and concludes that the commutator pairing is nonzero.

## Main definitions

- `calCQ0`, `calCQ2` -- the two sign polynomials `-a^2(t^2+6) + a(t^2+5) + 3` and `-a^2(9t^2+126) + a(t^2+5) + 3`.
- `calCValue` -- the closed form of `2 pi C_0`.

## Main theorems

- `gaussWidth_neg`, `gaussWidth_neg_sub` -- the two symmetries of the Gaussian factor the reflection uses.
- `integrable_gauss_mul_calCRm`, `norm_gaussWidth_le_one`, `continuous_gaussWidth_shift`, `integrable_calCRm_left`, `integrable_calCRm_right` -- integrability of the kernel, proved once.
- `integral_calCRm_reflect` -- the reflected half integrates to the same value as the first: it **doubles** rather than cancels.
- `calCQ0_neg`, `calCQ2_neg` -- both sign polynomials are negative for every `t`, once `2 <= tau`.
- `calCValue_ne_zero` -- the closed form is nonzero exactly when `t != 0`.
- `integral_calCRm` -- the closed form: `2 * int gaussWidth(x) gaussWidth(x-t) calCRm(x) = calCValue`.
- `integrable_calCIntegrand` -- every mode's integrand is integrable, the side condition for exchanging the mode sum with the frequency integral.
- `calC_witnessMainData_eq` -- `eq:P08-Cdef` in closed form at the datum.
- `calC_witnessMainData_ne_zero` -- **the deliverable**: the pairing is nonzero for every `t != 0`.
- `calV_eq_zero_zero`, `calSin_eq_zero_zero`, `calSout_eq_zero_zero` -- the three empty sums at `alpha = 0`.
- `calT_witnessMainData_eq_calC` -- `eq:P08-t0-exact`, second equality: `calT_0 = calC_0`.
- `calT_witnessMainData_ne_zero` -- the headline estimate's left-hand side is nonzero at `m = 0`.

## Mathematical role

**The mechanism, and why the register entry it closes had priced it wrong.**
`MATH-P08-witness-calC-nonzero` recorded the obstruction as "there is no closed form, and no sign
argument survives: the integrand is complex, and choosing the datum so the phase is constant leaves a
real integrand that is odd". Both halves are artefacts of looking at the integrand **before** the
mode sum. At `alpha = 0` the profile's mode dependence is a positive scalar and the integrand is real
with **no phase choice at all**. And the pairing reduces to a five-term mode sum whose reflected half
**doubles** the first rather than cancelling it -- that is `integral_calCRm_reflect`, and it works
because the reflection is taken on the *integral*, not on the polynomial. The sign appears only after
summing. What genuinely does not exist is a **term-by-term** sign argument: measured exactly, the
zero mode's own integral is negative for `t <= 3` and positive from `t = 5` on, while the four
nonzero modes keep the sign of `-t` throughout. (The entry's sub-claim named the wrong mode for this;
its closure note carries the correction.)

**The closed form and its sign.** After completing the square and shifting by `t/2`, the integral is
a degree-4 polynomial against `e^{-2a u^2}` with `a = tau + eps^2`, and the three even moments give

`2 pi C_0 = sqrt(pi/2a) e^{-a t^2/2} (g1 t / 2a^2) (g0 Q0 + g2 Q2)`,

with `g0, g1, g2` the mode scalars at `|k|^2 = 0, 1, 4`. `2 <= tau` forces `2 <= a`, hence
`Q0, Q2 < 0` for **every** `t` (`Q0 = -a t^2(a-1) - (6a^2-5a-3)` and
`Q2 = -a t^2(9a-1) - (126a^2-5a-3)`, with both constant brackets positive because `a^2 >= 2a`), so
the whole expression has the sign of `-t` and vanishes exactly at `t = 0`.

**Why `t != 0` is necessary rather than cautious.** `calC_witness_eq_zero_of_t_eq_zero`
(`Witness/CommutatorProfile.lean`) proves the pairing is exactly `0` at `t = 0`, at every `d` and
every other parameter, by parity. So no statement of the closed form at arbitrary `t` was ever
available, and the register entry as it stood -- which carried no restriction on `t` -- was **false**
rather than merely unproved.

**Why the specialization is an evaluation and not a redesign.** `witnessMainData` constrains only
`0 < d`, `0 < tau` and `0 <= s < 2`. So `d = 1`, `l0 = latticeOne`, `alpha = 0`, `sigma = 1`,
`lam = 0` and `2 <= tau` all lie inside its own admissible range: the datum is unchanged,
`witness_nondegenerate` and `witness_main_estimate` are untouched, and **`t` stays arbitrary** --
which is what keeps this inside the session ruling that nothing useful may drop to the trivial time.
`lam = 0` is a legitimate evaluation of a `lam`-free datum and not a retreat to a degenerate weight;
two register entries used to say otherwise and both now carry the correction.

**What makes the deliverable bite.** `calT_witnessMainData_ne_zero`: at `m = 0` the left-hand side of
`witness_main_estimate` is the norm of the sum of `calT` over `multiIndexLeDeg 1 0`, i.e. `‖calT_0‖`,
and this says that number is not `0`. So the landed headline estimate bounds a **nonzero** quantity.
Nothing in the tree said that before. It routes through `witness_decomposition` at `alpha = 0` plus
the three empty-sum lemmas, which is `eq:P08-t0-exact`'s second equality.

**Why this page is `partial` and not `production`.** A deliberate choice, recorded so it is not read
as an accident. By the criterion at the head of `scripts/check_page_status.py` -- `production` iff the
module assumes nothing -- this page would arguably qualify: `2 <= tau` and `t != 0` are satisfiable
restrictions on free parameters of the datum, not undischarged hypotheses about objects the paper
constructs, and `t != 0` is *forced* by a theorem in this development rather than by a gap. It is
marked `partial` anyway because the module's headline is a **specialization** of the source's
`C_alpha` -- fixed `d`, `sigma`, `lam`, `alpha` -- and a reader scanning statuses should see that
before reading the rows. Nothing here is conditional.

## Downstream users

None yet. This is a terminal result: `calC_witnessMainData_ne_zero` and
`calT_witnessMainData_ne_zero` are what the nonvacuity programme was for, and no further declaration
consumes them.

## Compatibility notes

**Three lemmas the approved blueprint does not price**, all integrability, all needed by more than
one consumer and so named once: `GaussMoments.integrable_quartic_mul_gauss` (written here in the
same pass, promoted to `AnalysisBase` on 2026-08-10 with the rest of that module -- see
`PROM-P08-gaussmoments`), and `integrable_calCRm_left` /
`integrable_calCRm_right` here. The second Gaussian is treated as a **bounded** factor
(`Integrable.bdd_mul`, with `norm_gaussWidth_le_one`) rather than folded into the first, which avoids
having to shift the polynomial; the reflected half is the first precomposed with `Neg.neg`
(`Integrable.comp_neg`), which avoids a second coefficient set.

`integrable_calCIntegrand` reads the *real* integrand's integrability off the **complex** one, which
`Packet.integrable_conj_mul_toSchwartz` already supplies, through `calCIntegrand_eq` and
`Integrable.re`. Mathlib has `Integrable.ofReal` but not its converse, so the transfer goes through
the real part rather than an iff.

`calCValue` is written with `gaussMode eps 0/1/2` rather than the blueprint's
`Real.exp (-(eps^2))`, `Real.exp (-2 eps^2)`, `Real.exp (-5 eps^2)`; `gaussMode_zero`,
`gaussMode_one` and `gaussMode_two` in `Witness/CalCKernel.lean` are the bridge. `calCRm` likewise
drops the blueprint's `tau` argument, which is genuinely absent from the polynomial.

The `letI D : MainData ...` binder in items 33, 34, 36 and 37 is already zeta-reduced when the tactic
block runs, so `intro D` fails; the proofs use `change` onto the packet spelling instead, or work with
the projected form directly. `show` draws a `linter.style.show` warning under `lake build` where
`change` does not.

## Deferred tasks

- `MATH-P08-calC-general-parameters` (open): the same statement at general `(d, alpha, sigma, lam)`.
  `d > 1` needs an orthogonal `EuclideanSpace` split and two more moment values; `alpha != 0` needs
  Hermite polynomials and a fresh sign computation (though the `t = 0` vanishing does generalize on
  parity alone); `lam > 0` and non-even `sigma + 1` have no closed form at all and need a
  perturbation off `lam = 0` via dominated convergence. Numerics at `lam` in `{0.3, 1.0}` say the
  statement is very likely true.
- **Not** related to `MATH-P08-t0`, which needs the pairing to be *large* at `t = 0` where this
  datum's is provably zero. That entry is untouched.
