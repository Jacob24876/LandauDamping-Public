---
module_path: LandauDamping/Parameters/PublicBridge.lean
import_path: LandauDamping.Parameters.PublicBridge
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: publicLDParameters
    status: partial
    divergence: "Formalizes only `thm:MV`'s *parameter side* (`cleanLD.tex:105-112`): from the
      source's own binders `d >= 1`, `s`, `lam1 > lam2 > 0` and an integer moment order
      (the source's `lam0` and `M_0` bind the equilibrium witnesses instead, and are
      taken by `publicLamEq`/`publicQ`) it builds an `LDParameters d`, so that none of the six
      implementation-only
      quantities `s_star, b, sigma, lam_inf, a, delta` occurs in its type. Three respects in which
      it is narrower than the source. (i) The exponent range is the OPEN `1/3 < s < 1`, where
      `thm:MV` writes the closed `s in (1/3,1]`; the endpoint is unreachable, not merely
      unformalized, since `LDParameters.hs`/`hsstar` force `s < 1` and the structure cannot be
      relaxed either -- `Density.cstar 1 = 0` makes `Density.cstar_pos` false at `s = 1` and
      `lem:B-comm`'s absorbed rate window is empty there (register entry
      `MATH-R1-endpoint-s-one`, closed; human decision 11 in its final form). (ii) The moment
      order hypothesis is `hm : (d : R) + 4 < m`, strictly stronger than the source's printed
      `m > d/2 + 1`, so the bridge covers strictly fewer data than `thm:MV` states (locked
      decision 13 as amended 2026-09-06; register `MATH-R9-limit-class-membership` finding 1,
      whose sharp floor `floor P.m >= 2 floor(d/2) + 5` this clears in every dimension).
      (iii) The moment order `m` is a natural number, matching `thm:MV`'s `integers M_0, m`, while
      `LDParameters.m` is real; the bridge injects it. Nothing of `thm:MV`'s conclusion is
      claimed here."
  - label: thm:MV
    declaration: publicEquilibriumClass
    status: partial
    divergence: "Formalizes `thm:MV`'s equilibrium hypothesis at the two witnesses this bridge
      supplies -- the intermediate radius `lam_eq := (lam1+lam0)/2` and the Sobolev order
      `q := M_0 - 1` -- by applying the landed
      `Limit.equilibriumClass_of_schwartz_of_bound_at_lam0`. Its own three parameter-side asks
      (`hq`, `hlam`/`hlt`, `hlam1`) are discharged from the public data alone, and because
      `q + 1 = M_0` the surviving analytic hypotheses are read at `thm:MV`'s own moment order
      `M_0` and radius `lam0`. It inherits every divergence of
      `Limit.equilibriumClass_of_schwartz` unchanged (the radius margin `lam_eq < lam0`, the
      `(2pi)^{|alpha|}` normalisation, and the Schwartz-class `f0` of locked decision 10), plus
      the open exponent range and the strengthened moment order `m > d + 4` of
      `publicLDParameters` above."
tags:
  - landau-damping
  - parameters
  - main-theorem
  - public-interface
---

# R1 — the public-to-internal parameter compiler

## Main definitions

- `publicSstar`, `publicB`, `publicSigma`, `publicA`, `publicLamInf`, `publicDelta` — the six `LDParameters` quantities `cleanLD.tex` never mentions, in closed form from the public data: `s_* := (s+1)/2`, `b := 7`, `sigma := 4d + 20`, `a := (3s-1)/4`, `lam_inf := (lam1 + 9 lam2)/10`, `delta := (lam1 - lam2)/10`.
- `publicLDParameters` — **the R1 deliverable**: `thm:MV`'s own binders compiled into an `LDParameters d`, with none of the six above occurring in the type. A `def` because `LDParameters` is a structure in `Type`; every proof field is discharged by one of the range lemmas below.
- `publicLamEq`, `publicQ` — the two `EquilibriumBridge` witnesses that are *not* `LDParameters` fields: the intermediate radius `lam_eq := (lam1 + lam0)/2` between `P.lam1` and the public `lam0`, and the Sobolev order `q := M_0 - 1`, matched to `thm:MV`'s moment order by `q + 1 = M_0`.
- `publicEquilibriumClass` — the equilibrium half of the bridge, discharged constructively: `Limit.equilibriumClass_of_schwartz_of_bound_at_lam0` applied at `publicLamEq`/`publicQ`, leaving only the source's own datum hypotheses (`L^2`-analytic finiteness, the displayed moment bound, the smallness threshold).

## Main theorems

- `nonempty_ldParameters` — **non-vacuity, in every dimension**: `thm:MV`'s public hypothesis set is satisfiable for every `d >= 1` (witness `s = 1/2`, `lam1 = 2`, `lam2 = 1`, `m = d + 5`), so `LDParameters d` is inhabited and nothing quantified over one is empty for want of a parameter tuple. Not visible from the field list: `hsigma` and `hdelta_top` couple the fields.
- `lt_publicSstar`, `publicSstar_le_one` — `s < s_*` and `s_* <= 1`, i.e. `LDParameters.hs` and `hsstar`. **This is the only place `s < 1` is spent**, and the reason the public range is open at `1`.
- `six_lt_publicB`, `publicB_add_le_publicSigma` — `6 < b` and `b + d + 10 < sigma` (`LDParameters.hb`, `hsigma`), the latter in every dimension.
- `publicSigma_three_d_add_two_le` — `3d + 2 <= sigma`, **not** an `LDParameters` field: it is `Limit.s3Admissible`'s own requirement, and it is why `publicSigma` grows with `d` rather than being a constant. A constant witness clears `hsigma` while silently bounding the dimension, which is the provenance of the `d <= 7`/`d <= 15` hypotheses on `Limit.s3Admissible_dPlusOne` and `Limit.pmidAdmissible_dPlusOne`.
- `publicA_pos`, `publicA_lt_one` — `0 < a < 1` (`LDParameters.ha_lo`, `ha_hi`); the lower bound is where `1/3 < s` is spent.
- `publicA_lt_self`, `publicA_lt_threshold` — the two **external** ceilings on `a`, i.e. `has : P.a < P.s` and `hathr : P.a < (3 P.s - 1)/2`, hypotheses of `Limit.global_bound_of_classes` and `Limit.ptwise_density_and_field_bound_of_classes`. Neither is implied by the structural `0 < a < 1`: the naive witness `a := 1/2` fails `hathr` for `s` near `1/3`.
- `lt_publicLamInf`, `publicLamInf_lt`, `publicDelta_pos` — `lam2 < lam_inf < lam1` and `0 < delta` (`LDParameters.hlam2inf`, `hlaminf1`, `hdelta`), each reducing to the public `lam2 < lam1`.
- `lam1_sub_publicLamInf`, `publicDelta_top` — the gap identity `lam1 - lam_inf = 9 delta` and hence `LDParameters.hdelta_top`, `(1+a) delta < lam1 - lam_inf`, which at this witness pair is exactly `a < 8`.
- `publicLDParameters_s`, `publicLDParameters_sstar`, `publicLDParameters_m`, `publicLDParameters_b`, `publicLDParameters_sigma`, `publicLDParameters_lam1`, `publicLDParameters_lamInf`, `publicLDParameters_lam2`, `publicLDParameters_a`, `publicLDParameters_delta` — the ten projection `rfl`s, `@[simp]`, which are what let a downstream statement be read back in the public data.
- `publicLDParameters_d_lt_two_floor_m`, `publicLDParameters_a_lt_s`, `publicLDParameters_a_lt_threshold`, `publicLDParameters_scatDecayRate_le_lamInf` — **Stage 2 of the blueprint**: the four standing parameter-side hypotheses of the three landed public-facing consumers, discharged from the witnesses. Respectively `hq : d < 2 floor(m)`, `has`, `hathr` (all three of `Limit.global_bound_of_classes` and `Limit.ptwise_density_and_field_bound_of_classes`) and `hbudget : scatDecayRate P <= lam_inf` of `Limit.weighted_scattering_rate`, the last through `Limit.scatDecayRate_le_lamInf_iff` and met with **equality**.
- `publicLamEq_pos`, `lt_publicLamEq`, `publicLamEq_lt` — `0 < lam_eq`, `lam1 < lam_eq` and `lam_eq < lam0`, i.e. the `hlam`/`hlam1`/`hlt` of `Limit.equilibriumClass_of_schwartz`.
- `one_lt_of_publicMomentOrder`, `publicQ_add_one`, `publicQ_spec` — `1 < M_0`, `q + 1 = M_0` and `d < 2q`, all free from `thm:MV`'s own `M_0 > d/2 + 1` (which literally says `2 M_0 > d + 2`). The truncated `M_0 - 1` is harmless precisely because of the first.

## Mathematical role

`cleanLD.tex`'s `thm:MV` exposes seven parameters; `LandauDamping.LDParameters` carries six more,
and the equilibrium bridge needs two further witnesses that are not fields at all. This module is
the single point where the twelve internal quantities are chosen as explicit functions of the seven
public ones, so that a public statement can be quantified over `thm:MV`'s binders alone. It closes
the parameter half of `DEC-MAIN-public-parameter-compiler`; the public assembly theorem (R10) and
uniqueness (R9) are separate packets and are not attempted here.

Everything in the file is arithmetic. There is no new analysis: each witness is checked against the
hypotheses it must discharge, structural (`Parameters.lean:88-118`) and external
(`Limit/GlobalData/Headline.lean`, `Limit/GlobalData/PtwiseHeadline.lean`,
`Limit/WeightedScattering/Close.lean`, `Limit/EquilibriumBridge/SchwartzDatum.lean`) alike, and the
external ones are the point: the structural fields alone do not pin `a`, and the first scoping
pass's witness `a := 1/2` is refuted by `hathr` at `s` near `1/3`.

## Downstream users

Nothing yet — by design. R9/R10 are the intended consumers, and `publicEquilibriumClass` is the
shape they will need for `thm:MV`'s equilibrium hypothesis. `LandauDamping/Parameters.lean` is
untouched by this module, which imports it like every other consumer.

## Compatibility notes

**Why the page is `partial`, and which half is unconditional.** `publicLDParameters` and every
lemma feeding or reading it — the fourteen range lemmas, the ten projections, and all four Stage-2
discharges — assume nothing beyond `thm:MV`'s own binders (`d >= 1`, `1/3 < s < 1`,
`0 < lam2 < lam1`, integer `m`), read at the two human-decided narrowings the alignment rows
record (the open `s < 1`, and `m > d + 4` in place of the source's printed `m > d/2 + 1`); they are
the source's hypotheses in the source's own variables and are jointly satisfiable in every
dimension. That half is unconditional. The page is `partial` because
`publicEquilibriumClass` composes `Limit.equilibriumClass_of_schwartz_of_bound_at_lam0` and
inherits the standing of `LandauDamping/Limit/EquilibriumBridge/SchwartzDatum.lean` (itself
`partial`) unchanged: its three surviving hypotheses `hfin`, `hmom`, `hdelta0` are `thm:MV`'s own
displayed datum conditions, and no declaration in this repository exhibits an `f0` meeting them.
This module adds no conditionality of its own — it removes some, by discharging `hq`, `hlam`,
`hlt` and `hlam1` from the public data.

The constructor takes only the public data its output depends on. `lam0` and `M_0` are the
equilibrium bridge's binders, not `LDParameters` fields, so they appear on `publicLamEq`/`publicQ`
and on `publicEquilibriumClass` rather than on `publicLDParameters` — a deviation from the
blueprint's illustrative signature `publicLDParameters (d) (s lam0 lam1 lam2) (M0 m)`, made to
avoid unused binders on a public-facing declaration. Nothing is weakened: every witness the
blueprint prices is present, at the priced value.

`publicSigma` is the one witness chosen with a *future* consumer in mind
(`publicSigma_three_d_add_two_le`); if `MATH-R8-epsilonlimitsetup-uniform-regclass` later
instantiates a concrete `sigma`, that lemma is the thing to check it against.

## Deferred tasks

**Non-vacuity of the `f0` hypotheses, settled 2026-09-05, with no change here.** This module's
`publicEquilibriumClass` takes the physical Schwartz `f0` and its `hfin`/`hmom`/`hdelta0` as
hypotheses, matching `thm:MV`'s own universal quantification over the equilibrium; until the R3
Gaussian-Schwartz connector packet no `SchwartzMap` TERM had ever been fed through that interface,
so the hypothesis set was untested. `Limit.nonempty_equilibriumClass_at_schwartz_gaussian`
(`landaudamping_limit_equilibriumbridge_gaussianschwartz.md`) now exhibits one — a nonzero
`SchwartzMap (EuclideanSpace R (Fin d)) C`, concretely `c (2 pi)^{d/2} e^{-2 pi^2 ||v||^2}`,
satisfying all three at cleanLD's own radii. **The rows above are unchanged and stay `partial`:
their divergences are about `thm:MV`'s statement, not about vacuity**, and this module's quantifier
is deliberately left as the source's.

None otherwise from this module. The `s = 1` endpoint is not deferred but decided out of scope
(`MATH-R1-endpoint-s-one`, closed); reaching it needs `Density.cstar_pos` and `lem:B-comm`'s
absorbed rate window re-derived at the endpoint, which is new mathematics.
