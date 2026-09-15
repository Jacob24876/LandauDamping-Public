---
module_path: LandauDamping/Gevrey/Nonlinear/Estimates.lean
import_path: LandauDamping.Gevrey.Nonlinear.Estimates
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: lem:P08-T0
    declaration: trilinear_T0
    status: partial
    divergence: the constant is `eq:P08-T0`'s `P` verbatim, but the density norm on the right is the
      full-lattice `ennStreamNormA` rather than the source's punctured sum, which enlarges the
      right-hand side (see the `eq:P08-Arho` row on the `Trilinear` page and register entry
      `LBL-P07-F4`). The lattice sum on the left runs over the full lattice, which is *equal* to the
      source's punctured sum because the zero field mode vanishes.
  - label: lem:P08-T2
    declaration: trilinear_T2
    status: partial
    divergence: same enlargement of the density norm as the `lem:P08-T0` row; the constant
      `9^{sigma+1} sqrt 2 S_q C_W <t>^2` is `eq:P08-T2lem`'s verbatim.
  - label: lem:P08-T3
    declaration: trilinear_T3
    status: partial
    divergence: same enlargement of the density norm as the `lem:P08-T0` row; the constant
      `8 sqrt 2 S_q C_W <t>^{2-kappa}` is `eq:P08-T3lem`'s verbatim, with `kappa = sigma - q`
      written out as `sigma - qOrder d`.
  - label: lem:P08-T4
    declaration: trilinear_T4
    status: partial
    divergence: same enlargement of the density norm as the `lem:P08-T0` row; the constant
      `sqrt 2 S_q C_W C_{s,sigma} <t>^{2-kappa}` and the bracket `[ .. + (8/7) lambda .. ]` are
      `eq:P08-T4lem`'s verbatim.
tags:
  - landau-damping
  - gevrey
  - trilinear
  - commutator
  - ennreal
  - frequency-regions
  - asymptotics
---

# P08 slice 8, items 61-64 -- the four trilinear estimates

`eq:P08-T0`, `eq:P08-T2lem`, `eq:P08-T3lem`, `eq:P08-T4lem`. Each is a bound on a nonnegative
sum-integral in `[0,infinity]` and each is: choose the region, apply one variant of `lem:P08-P05`,
convert the field factor by `lem:P08-field`.

## Main theorems

- `trilinear_T0` -- **item 61**, `eq:P08-T0`: no derivative factor, both regions, constant `P`.
- `trilinear_T2` -- **item 62**, `eq:P08-T2lem`: Region I, one derivative factor, outer multiplier at the unshifted frequency.
- `trilinear_T3` -- **item 63**, `eq:P08-T3lem`: Region I, outer multiplier at the shifted frequency, with the time-decay refund.
- `trilinear_T4` -- **item 64**, `eq:P08-T4lem`: Region II, the commutator difference, the estimate that creates the dissipation term.

## Mathematical role

These four are what the main commutator corollary consumes, one per region and per position of the
outer multiplier. The second bracket term of the last one is the **only** place in the packet where a
weight is distributed symmetrically between the two coefficient factors, and it is therefore the sole
source of the dissipation-type term of the main theorem: the two half-powers land on different
arguments of the pairing, so they cost the half-derivative norm squared rather than the plain norm
squared. The time-decay refund of the third one is the entire content of the absorption discussion,
and it enters through the field conversion, hence from the zero mode being excluded.

## Downstream users

The main commutator corollary and, through it, the decomposition and the main theorem.

## Compatibility notes

**Correction C6 is discharged here and nowhere else.** The variant of `lem:P08-P05` is not a free
choice, and the source fixes it per region: Region I takes the variant with the weight on the shifted
factor, Region II the variant with the weight on the lattice symbol. Each application below names its
lemma explicitly, as a hypothesis whose statement is written out in full; **no `gcongr` picks a
variant anywhere in this file**. The two application lemmas have incompatible hypotheses on the
lattice symbol, so a wrong choice does not typecheck.

**Regions without measurable sets.** The no-derivative estimate has no indicator in the source and
its proof splits the summation domain. Rather than split the velocity integral -- which would force a
measurability obligation on the region -- the integrand is bounded **pointwise everywhere** by the
*sum* of the two region majorants, the case split being on the region inequality itself, whose two
branches are exactly the two region lemmas (their hypotheses are complementary). The other three
carry the source's own indicator in the statement; there the majorant has no indicator, so the
off-support branch closes by nonnegativity and the integral comparison needs no measurability of the
indicator integrand.

**The lattice sum runs over the whole lattice.** The source writes the punctured lattice. Every
integrand here carries the field mode, which vanishes identically at the zero mode, so the
full-lattice sum and the punctured sum are **equal**. There is no hypothesis on the density and no
subtype sum; the non-vanishing hypothesis appears only where the pointwise field conversion needs it,
spelled as `Regions.lean` spells it.

**Finiteness hypotheses the source states are absent, legitimately.** The source's `lem:P08-T0` says
"let the two data be measurable with finite outer-multiplier norm". Under the extended-nonnegative
reading the finiteness is not needed -- the bound is vacuous when the right-hand side is infinite --
so these carry only measurability, which is the source's own hypothesis. This makes the Lean
statements *stronger* than the displays as literally written, and the source itself licenses the
reading: it states that all four lemmas are about sums-integrals of nonnegative quantities and are
therefore unconditionally meaningful in `[0,infinity]`.

**Constants, character for character.** Out of `Nonlinear/Constants.lean`: `P` is `Pconst`, `S_q` is
`Sq`, `q` is `qOrder`, `C_{s,sigma}` is `profileDerivConst`. The exponent `2 - kappa` is written
`2 - (sigma - qOrder d)` since `kappa = sigma - q`. The Region-II exponential rate is the existing
`c_0 = s * 8^{s-1}`, fed to the field conversion from the existing positivity and
less-than-one lemmas rather than re-proved.

**Hypothesis audit.** All four take `s, sigma, lambda, C_W, gamma_W` as **free reals** with exactly
the side conditions they consume: `q <= sigma`, `0 < s < 1`, `0 <= lambda`, `0 < C_W`,
`1 <= gamma_W`, `0 <= t`, the potential mode bound off the zero mode, and measurability of the two
data. **No `LDParameters`**, hence no condition on the velocity-moment order, which is what the
source's remark on unused parameters demands. In the third estimate `0 < s` and `s < 1` are carried
but not consumed -- it uses only the bracket half of the Region-I lemma -- and are kept because the
parameter assumption states them.

## Deferred tasks

**File size** -- register id `HYG-P08-estimates-size`. This module is 1167 lines, over `AGENTS.md`'s
800-line soft cap and well under the 1500-line threshold `check_file_sizes.py` fails on. The split is
mechanical (T0 328 / T2 158 / T3 152 / T4 434) and deferred to the corpus-wide sweep; seven
pre-existing files are over the same cap.


None in this module. No `sorry`/`admit`/`axiom`.
