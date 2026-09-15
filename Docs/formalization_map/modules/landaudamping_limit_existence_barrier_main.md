---
module_path: LandauDamping/Limit/Existence/Barrier/Main.lean
import_path: LandauDamping.Limit.Existence.Barrier.Main
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-continuation
    declaration: barrier_regProfileRhsZero
    status: partial
    divergence: "The label's a-priori bound, quantified over the horizon and over the solution, in
      the exact shape `Limit.exists_global_regProfileRhsZeroSolution_of_barrier`'s `hbarrier` slot
      asks for. Narrower than the label: the bound is `Limit.EnvBound` on the coefficient carrier,
      not `X_*`/`xlowNorm` (`MATH-P20-envelope-not-xlow`); it needs `(d:R) < q0`, which the
      consumer's own `hq0 : 0 <= q0` does not imply (`MATH-P20-barrier-q0-threshold`); and it needs
      conjugate symmetry of the potential, the equilibrium and the datum (`MATH-P08-Wreal`) --
      propagated to the solution itself rather than assumed. Added 2026-08-29 at the whole-packet
      audit's B3 finding: the exact graded twin (`barrier_regProfileHi`,
      `landaudamping_limit_existence_barrier_mainhi.md`) already carried this row and this one did
      not, though both theorems earn it on the same grounds."
tags:
  - landau-damping
  - p20
  - barrier
  - continuation
  - existence-theory
---

# `LandauDamping/Limit/Existence/Barrier/Main.lean`

P20 barrier, item 11: **the a-priori barrier for `eq:reg-profile` at `alpha = 0`** — item 10
quantified over the horizon `sigma` and over the solution `w`.

    forall sigma >= 0, forall w,  (w has continuous velocity fibres on [-sigma, sigma])
                 -> (w's right-hand side is interval-integrable from 0 on [-sigma, sigma])
                 -> (w lies in the envelope space on [-sigma, sigma], with some constant)
                 -> (w solves Duhamel from 0 on [-sigma, sigma] with datum c_in)
                 -> forall t in [-sigma, sigma], EnvBound q0 (B sigma) (w t)

with `B sigma = Limit.barrierConst d h_eps q0 sigma C_W gamma S_{f0} S_in N_in`.

## Main theorems

- `intervalIntegrable_conj`, `intervalIntegral_conj` — conjugation preserves interval integrability
  and commutes with the interval integral, being an `R`-linear isometry of `C`.
- `conjSymmetric_of_duhamel` — **a Duhamel solution with a conjugate-symmetric datum is
  conjugate-symmetric**, given a conjugate-symmetric potential and equilibrium and one a-priori
  envelope bound on the window. The reflected field solves the same problem
  (`Limit.regProfileRhsZero_conjRefl`) and `Limit.duhamel_unique_long` identifies the two.
- `barrier_regProfileRhsZero` — **item 11**, the packet headline.

## Mathematical role

Item 10 already carries the estimate; what this module adds is the quantification over `sigma` and
`w` in the shape the continuation chain asks for, and the discharge of the one hypothesis of item 10
that is not part of that shape — the conjugate symmetry of the solution, which is propagated from
the datum rather than assumed.

The degenerate horizon `sigma = 0` is handled separately and is a genuine instance, not a vacuity:
there the window is `{0}`, the Duhamel identity gives `w 0 = c_in`, and
`Limit.barrierConst ... 0 ... = S_in` exactly, so the statement is the datum's own bound.

## Compatibility notes

- **This theorem fills `Limit.exists_global_regProfileRhsZeroSolution_of_barrier`'s `hbarrier`
  slot** — character for character, with `B := Limit.barrierGrade d h_eps q0 C_W gamma S_{f0} S_in
  N_in` supplying the monotone grading. It did not until GATE P20-C branch (C-i') was decided
  (2026-08-29) and added the third hypothesis above to that slot. **Why the addition was necessary,
  not cosmetic:** the slot previously carried only C-i's two regularity conjuncts — fibre continuity
  and interval-integrability — and no envelope hypothesis is derivable from them. Write
  `Y(t) = sup_{k,eta} <k,eta>^{q0} ||w(t)(k,eta)||` (`Limit.envSup q0 (w t)`). Under C-i alone `Y` is
  a supremum of functions continuous in `t`, hence **lower** semicontinuous, so `{Y <= M}` is closed
  — the half the blueprint's proposed continuous induction names — but nothing makes `Y` **upper**
  semicontinuous or even locally finite: both C-i slots are pointwise in `(k, eta)` and supply no
  modulus uniform in the frequency, so `Y` may be `+infinity` at every positive time and a bound on
  `[0, t]` yields no bound on `[t, t + delta]`. The added ingredient — and, as measured, the only
  one missing — is `exists S, forall t in [-sigma, sigma], EnvBound q0 S (w t)`, with `S` arbitrary
  and **absent from the conclusion**: the Lean transcription of the source's standing
  `f_eps in C([0,T]; X_*)`, i.e. of the solution belonging to the Banach space the estimate is run
  in. `prop:P00-continuation` is a continuation criterion for such a solution, not a statement about
  an arbitrary function satisfying the integral identity. `DEC-P20-barrier-local-boundedness` is
  closed by that landing.
- **The repair taken is strictly weaker than a branch the gate already had on its menu.**
  GATE P20-C's declined branch (C-ii) was *"add the whole class `RegIterZero q0 (B sigma + 1) ...`"*;
  branch (C-i') adds the single existential slot and nothing else — an unspecified constant instead
  of `B sigma + 1`, no time-Lipschitz field, no coupling to the Picard ball radius. It reads as the
  honest continuation criterion rather than a bootstrap, and the "free at every call site" claim was
  verified by doing it and **held at all three**: each application of `hbarrier` in the order-`0`
  chain has a `Limit.RegIterZero` in hand whose `henv` field is the slot verbatim (`S := B + 1`
  inside `Limit.exists_duhamel_extend`, `S := B (n + 1)` inside
  `Limit.exists_family_regProfileRhsZeroSolution`, where it is the member's own returned bound), and
  `Limit.barrier_of_zero_potential` proves the stronger shape without using it.
- **`Limit.regIterZero_of_duhamel` shows the slot is the whole of what was missing.** Given it, the
  other two fields of `Limit.RegIterZero` are derived rather than assumed, so (C-i') and (C-ii)
  differ only in what is written down.
- **Conjugate symmetry of `w` is NOT an added hypothesis.** The blueprint left that open; it is
  propagated here, and the only conjugate-symmetry hypotheses that survive are on `W-hat`
  (`MATH-P08-Wreal`), on the equilibrium and on the datum — exactly the ones the blueprint's §7.3
  point 2 predicts.
- **Corrected 2026-08-29, at the whole-packet audit's B3 finding.** This page previously carried no
  `alignment:` row, on the reasoning that blueprint item 11 prints no `label:` of its own (its
  `faithfulness:` reads *"as item 10"*) and that `eq:P00-continuation` is claimed by
  `Limit.envBound_le_of_duhamel` in `Barrier/EnvGrowth.lean`, where the estimate itself lives. That
  reasoning is correct as far as it goes, but it produced an asymmetry with no defensible reason:
  the exact graded twin of this declaration, `barrier_regProfileHi` (item 22), carries a row at the
  same label on the same grounds — a packaging theorem that fills a specific consumer's hypothesis
  slot in the label's own shape earns a row even when the underlying estimate's own row already
  exists elsewhere. Added above. `source:` was already set for this reason.

## Downstream users

- `Limit/Existence/Barrier/Unconditional.lean` —
  `Limit.exists_global_regProfileRhsZeroSolution_unconditional` feeds this theorem into
  `Limit.exists_global_regProfileRhsZeroSolution_of_barrier`'s `hbarrier` slot, producing global
  existence for `eq:reg-profile` at `alpha = 0` with **no** barrier hypothesis. That composition is
  the packet's central deliverable.

## Deferred tasks

- `DEC-P20-barrier-local-boundedness` — **closed** with this landing (GATE P20-C branch (C-i')
  decided 2026-08-29; `hbarrier` gained the slot, all three call sites supplied it free).
- `MATH-P20-apriori-barrier` — the **order-`0`** form is discharged here and in
  `Barrier/Unconditional.lean`; the graded (`Hi`) and Gevrey forms remain open.
- `MATH-P20-barrier-q0-threshold` — binds here, through items 1, 4, 8, 9 and 10.
- `MATH-P08-Wreal` — carried as explicit hypotheses on `W-hat`, on `f0` and on the datum.
