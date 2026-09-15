---
module_path: LandauDamping/Gevrey/Nonlinear/Decomposition/L2.lean
import_path: LandauDamping.Gevrey.Nonlinear.Decomposition.L2
namespace: LandauDamping.Nonlinear
dependency_layer: Kinetic
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-crude-product
    declaration: symbolB_crude_product_le
    status: proved
    divergence: recorded although the row is `proved`. `eq:P08-crude-product` is
      `B(t,X) <= 2^{(sigma+1)/2} B(t,Y) e^{lambda <Z>^s} <Z>^{sigma+1}`; the Lean carries a
      nonnegative spectator factor `F` on both sides and recombines the two `Z`-factors into the
      on-line weight `B(t,Z) = <Z>^{sigma+1} e^{lambda <Z>^s}`, which is the same real number. The
      inequality itself is not re-proved: it is `LandauDamping.symbolB_prod_le_of_bare` (P07 item 5,
      Peetre at `p = sigma+1` plus the exp-split) at `xi = t . latticeToEuclidean l`. Holds for every
      `l`, including `l = 0`.
  - label: lem:P08-L2
    declaration: BLw_memL2
    status: partial
    divergence: the third object of `lem:P08-L2`'s displayed list, `B L w_gamma`, with the
      conclusion the PAIR (`MemLp` of every velocity fibre, `Summable` of the squared fibre norms)
      conjoined with the tex's own bound `||B L w_gamma|| <= 2^{(sigma+1)/2} <t> Xi_eps(t) ||<grad> B
      v^gamma S_eps f_eps(t)||`. The pair is in conclusion position and is the load-bearing half, per
      blueprint item 36: `mixedL2` returns `0` on either junk branch, so the inequality alone would be
      satisfiable with the object outside the space. NARROWER THAN THE SOURCE in three recordable
      ways. **First, the membership is the mixed-`l^2_k L^2_eta` one on the coefficient side, not
      literally `L^2(T^d x R^d)`** -- the identification is `lem:P08-isometry` (Plancherel, constant
      exactly `1`, already in `AnalysisBase`) but **it is not applied here**, and the object of the
      theorem is a coefficient field, not a `CylinderL2 d d`. This is the same narrowing the
      `lem:P08-H1` row on `landaudamping_gevrey_nonlinear_velocitynorm.md` records, and for the same
      reason. **Second, the coefficient identity of `eq:P08-prodfourier` is a HYPOTHESIS (`hPhi`),
      not a derivation**: the theorem says that any field whose coefficients are
      `B(X) sum'_l (E(l) . i(eta - tk)) w_gamma-hat(Y)` lies in the space. That identity has a term --
      it is `PacketCFourier.prod_deriv` composed with `lem:P08-mult-diag-note`, and
      `packetCFourier_of_shear` inhabits the structure -- but the composition is not performed in
      this module. **Third, `ass:P08-W`, `ass:P08-S` and `ass:P08-R` are not assumed**; instead the
      three consequences the proof spends are hypotheses in the exact shape the cited lemmas produce
      them (`hXi` = `eq:P08-Xi` from `Decomposition/FieldSum.lean`; `hA`/`hAs` = `lem:P08-H1`'s two
      finiteness clauses at the bracket-weighted field, i.e. item 41's conclusion object via
      `bracketSymbolBMul_velocityMul`; `hPhim` = measurability). Weaker hypotheses are a
      generalization, not a weakening -- but the consequence is that **no declaration instantiates
      `lem:P08-L2` at the packet's own profile `S_eps f_eps`**, because the `S_eps` transport bundle
      (`MATH-P08-Seps-dtbundle`), the `L^1` fibre hypotheses (`MATH-P08-Seps-fibre-L1`) and the joint
      exhibition of `IsDtCoeff` with `IsWeightCoeff` are all still open. So the lemma is proved as a
      conditional statement about any datum meeting those inputs, not as a statement about `f_eps`.
      `0 <= t <= T` is absent: `t` enters only through `<t>` and the bound holds at the given `t`.
      `|gamma| <= m` is absent: it is used only to OBTAIN `hA`/`hAs` from item 41.
  - label: lem:P08-L2
    declaration: B_field_mul_memL2
    status: partial
    divergence: the fourth object, `B(F_{eps,j} w_gamma)`, with the tex's own bound
      `||B(F_{eps,j} w_gamma)|| <= 2^{(sigma+1)/2} Xi_eps(t) ||B w_gamma||` and the same
      `MemLp`-and-`Summable` pair in conclusion position. **There is no factor `<t><Y>`**, which the
      tex records explicitly ("there is then no factor `|eta - tk|`, hence no factor `<t><Y>`"), so the
      right-hand side carries the PLAIN `B w_gamma` and not `lem:P08-H1`'s bracket-weighted field.
      NARROWER THAN THE SOURCE in exactly the three ways the `BLw_memL2` row lists, with
      `eq:P08-prodfourier2` in place of `eq:P08-prodfourier` as the hypothesised coefficient identity.
      `||E_j(l)|| <= ||E(l)||` is proved (`PiLp.enorm_apply_le`), which is why one `Xi_eps(t)` serves
      every component `j`.
  - label: lem:P08-L2
    declaration: B_velocityMul_Lg_memL2
    status: partial
    divergence: the second object, `B(v^gamma Lg)`. The tex's step is "by `lem:P08-leibniz` and the
      triangle inequality, `B(v^gamma Lg)` is a finite combination of these two types, hence in
      `L^2`", and this is that step: given the decomposition
      `B(v^gamma Lg) = B L w_gamma - sum_j gamma_j B(F_{eps,j} w_{gamma-e_j})` -- **exactly `d` terms,
      all at one order below `|gamma|`**, per `rem:P08-moment-drop` and correction C8 -- with the two
      finiteness clauses on each summand, the sum has them too, and
      `||B(v^gamma Lg)|| <= ||B L w_gamma|| + sum_j gamma_j ||B(F_{eps,j} w_{gamma-e_j})||`.
      NARROWER THAN THE SOURCE in two ways. **First**, the coefficient-side decomposition is a
      HYPOTHESIS (`hPhi`): item 67 (`velocityMul_transport_leibniz`) proves `eq:P08-leibniz` on the
      phase-space carrier `Geometry.X d x Geometry.X d`, and the transfer of that identity to mixed
      coefficients is not performed -- it is `PacketCFourier`'s business and belongs to item 71
      (`eq:P08-vaLg`), which is absent. **Second**, the coefficient-side membership narrowing of the
      `BLw_memL2` row applies verbatim. There is no parameter hypothesis at all: this step is linear
      algebra plus `Base/MixedL2Sum.lean`'s triangle inequality.
  - label: lem:P08-L2
    declaration: B_velocityMul_Seps_Lg_memL2
    status: partial
    divergence: the FIRST object of the displayed list, `B v^gamma S_eps(Lg)` -- the one the
      blueprint's three declaration names omitted. The tex's proof is "by `lem:P08-vSeps` (with
      `h = Lg`), `B v^gamma S_eps(Lg)` is a finite combination of
      `T_{d^beta_eta sigma_eps} B(v^{gamma-beta} Lg)`, and each `T_{d^beta_eta sigma_eps}` is bounded
      on `L^2` with norm `<= Sigma^{(|beta|)}`; so it too is in `L^2`", and **that is exactly
      `lem:P08-vSeps-norm` (item 37) applied at the profile `Lg` and at the plain weight `M = 1`**.
      This declaration is that instance with the `M`-slot discharged; **no new mathematics is claimed
      by it**, and it is recorded as its own declaration so that all four objects of `lem:P08-L2` are
      visible in the fidelity record rather than three. NARROWER THAN THE SOURCE in the ways the
      `eq:P08-vSeps-norm` row on `landaudamping_gevrey_nonlinear_velocitynorm.md` records (fibrewise
      `phi`/`psi` linked by `hSeps`, velocity moments in the disclosed `Integrable` form, the
      finiteness of the family as a hypothesis), plus the coefficient-side narrowing of the
      `BLw_memL2` row, plus one more: the input `hmem`/`hsumf` -- that `B v^beta Lg` is in the space
      at every `|beta| <= m` -- is what `B_velocityMul_Lg_memL2` supplies one `beta` at a time, and
      **that composition is not performed here**. `Gamma_m` is `eps`-free, so this object's constant
      is the one constant of `lem:P08-L2` that does not degenerate as `eps -> 0`; `0 < eps` is still
      needed, by `eq:P08-sigma-deriv`.
tags:
  - landau-damping
  - gevrey
  - memlp
  - mixed-l2
  - toreal-top-trap
  - crude-product
  - peetre
  - eps-dependent-constant
  - velocity-moment
  - kinetic
---

# P08 slice 10, item 68 -- `lem:P08-L2`, the four `L^2` memberships

`lem:P08-L2` (tex 1856-1946):

> Assume `ass:P08-W`, `ass:P08-S`, `ass:P08-R`, let `eps > 0` and `0 <= t <= T < infinity`. Then for
> every `gamma` with `|gamma| <= m` and every `j` the **four** functions
> `B v^gamma S_eps(Lg)`, `B(v^gamma Lg)`, `B L w_gamma`, `B(F_{eps,j} w_gamma)` belong to
> `L^2(T^d x R^d)`.

## Four objects, four theorems -- the blueprint's three names were incomplete

The blueprint names three declarations (`BLw_memL2`, `B_velocityMul_Lg_memL2`, `B_field_mul_memL2`)
while calling `lem:P08-L2` "the four `L^2` memberships". Resolved **against the tex** (tex 1861-1866,
the displayed list): the source lists four objects, and the one with no blueprint name is the
*first*, `B v^gamma S_eps(Lg)`. It is landed as `B_velocityMul_Seps_Lg_memL2`. Nothing was folded
together and nothing was dropped.

| tex object | declaration |
|---|---|
| `B v^gamma S_eps(Lg)` | `B_velocityMul_Seps_Lg_memL2` |
| `B(v^gamma Lg)` | `B_velocityMul_Lg_memL2` |
| `B L w_gamma` | `BLw_memL2` |
| `B(F_{eps,j} w_gamma)` | `B_field_mul_memL2` |

## Main definitions

- `symbolBMul` -- `B . A` with `B = sobolevGevreyWeight (sigma+1) lam s`: the coefficient field of
  `B h` when `A` is that of `h`.
- `bracketSymbolBMul` -- `<k,eta> . B . A`, `lem:P08-H1`'s object and Step 2's.

## Main theorems

- `symbolBMul_velocityMul`, `bracketSymbolBMul_velocityMul` -- reuse certificates: at a slice
  family's velocity-moment field these two ARE items 37/41's `weightedVelocityField`, by `rfl`, so
  those lemmas' conclusions are hypotheses here with no glue.
- `enorm_symbolBMul`, `enorm_bracketSymbolBMul` -- the `[0,infinity]` modulus of each.
- `symbolB_crude_product_le` -- **`eq:P08-crude-product`**, with a nonnegative spectator factor.
- `symbolB_crude_product_dt_le` -- the same with the `D_t` factor, i.e. `eq:P08-crude-product` times
  `lem:P08-Dt`'s `|eta - tk| <= <t><Y>`; this is what moves the bound from `B w_gamma` to the
  bracket-weighted `<grad> B w_gamma` of `lem:P08-H1`. **It deliberately carries no `alignment:` row**
  while its sibling `symbolB_crude_product_le` does: the labelled content of `eq:P08-crude-product` is
  the product bound itself, and this is that bound composed with a second labelled inequality
  (`lem:P08-Dt`, whose row lives on the `Regions` page) rather than a further reading of either label.
  Noted because the asymmetry looks like an omission and is not; a second `eq:P08-crude-product` row
  here would double-count the same display in `generated/CORRESPONDENCE.md`.
- `BLw_memL2` -- **`lem:P08-L2`, third object**: `B L w_gamma` is in `l^2_k L^2_eta`.
- `B_field_mul_memL2` -- **`lem:P08-L2`, fourth object**: `B(F_{eps,j} w_gamma)` is.
- `B_velocityMul_Lg_memL2` -- **`lem:P08-L2`, second object**: `B(v^gamma Lg)` is.
- `B_velocityMul_Seps_Lg_memL2` -- **`lem:P08-L2`, first object**: `B v^gamma S_eps(Lg)` is.

## Mathematical role

### "Belongs to `L^2`" is the pair `MemLp` + `Summable`, and it is the conclusion

Every statement is on the coefficient side, where `lem:P08-isometry` (Plancherel, constant exactly
`1`) makes `L^2(T^d x R^d)` the mixed space `l^2_k L^2_eta`. Membership there is **two** clauses --
each velocity fibre is `L^2`, the fibre norms are square-summable -- and both are in **conclusion**
position, conjoined with the norm bound, per blueprint item 36: `mixedL2` is
`sqrt(sum' k, (eLpNorm .).toReal^2)` and returns `0` on either junk branch (`toReal top = 0`; a real
`tsum` of a non-summable family is `0`), so an inequality-only conclusion would be satisfiable with
the object outside the space. `lem:P08-H1` (item 41) is stated the same way; this module is the sixth
and seventh site of that rule.

### The route is the tex's three steps

* **Step 1** (`eq:P08-Xi`) is `Decomposition/FieldSum.lean`, entering as the hypothesis `hXi`.
* **Step 2** is item 41, entering as the two finiteness clauses on the bracket-weighted field.
* **Step 3** is `eq:P08-crude-product` plus `lem:P08-Dt`, then the `l`-sum estimate of
  `Decomposition/ShearSum.lean`.

### Every constant is `eps`- and `T`-dependent, and that is legitimate

`rem:P08-eps-dep`. `lem:P08-L2`'s constants are `Xi_eps(t)` and `lem:P08-H1`'s `C(gamma,eps)`, and
both blow up as `eps -> 0`: `Xi_eps(t)` converges only through the Gaussian `e^{-c eps^2 |l|^2}` of
`eq:P08-P04trace`, and `C(gamma,eps)` carries a factor `eps^{-1}`. **This is not an `eps`-uniformity
failure of `thm:P08-main`.** `lem:P08-L2` exists only to license exact identities -- the
self-adjointness move of `prop:P08-decomp`'s Step 2 and the vanishing `eq:P08-topgone` -- and neither
constant occurs in `eq:P08-Csharp` or anywhere in `sec:P08-tri`-`sec:P08-proof`. A qualitative
hypothesis used to justify an identity may depend on `eps`; a constant in an estimate may not. The
`T`-dependence enters the same way, through `eq:P08-P04trace`'s `C_{eps,r,T}`. `Gamma_m` in
`B_velocityMul_Seps_Lg_memL2` is the exception: it is `eps`-free.

All constants are bound **outside** the objects they are uniform in -- each bound is a fixed
expression in `(d, sigma, lam, s, t, E)` and holds for every coefficient field `A` and every `k`,
`eta`. None has the shape `forall A, exists C`.

## Downstream users

None. The nominal consumers were blueprint items 69 and 70 (`prop:P08-decomp`'s Step 2
self-adjointness move, and `eq:P08-topgone`), **neither of which is in the tree**.

## Compatibility notes

The `l`-sums run over all of `Z^d`, matching `Nonlinear/Interface.lean` (`LBL-P07-F4`).

The majorant hypotheses are stated with `||.||_e` and `[0,infinity]`-valued `tsum`s inside the proofs
rather than real ones, so `enorm_tsum_le_tsum_enorm` applies unconditionally and no consumer carries
an absolute-convergence hypothesis for the `l`-sum. The theorems' own hypotheses `hPhi` are
**equalities** of coefficient fields, matching `eq:P08-prodfourier`/`-2` after
`lem:P08-mult-diag-note` has brought `B(X)` inside the sum.

`enorm_field_dot_dtSymbol_le` (`Nonlinear/Commutator/Pairing.lean`) is reused for the Cauchy-Schwarz
step `|E(l) . i(eta - tk)| <= |E(l)| |eta - tk|` rather than re-derived; that is the only reason this
module imports the `Commutator` subtree.

## Deferred tasks

- No `sorry`/`admit`/`axiom`. Four probes in `Meta/AxiomsAudit.lean`, one per object, plus the Step-1
  probe. Each of the four is a MEMBERSHIP statement, which is why they are probed individually: a
  `sorryAx` under a `MemLp` conclusion is invisible to a reader checking only the bound.
- **`lem:P08-L2` is not instantiated at `f_eps`.** All four declarations are conditional on inputs
  that have terms in principle but are not composed here: the `S_eps` transport-derivative bundle
  (`MATH-P08-Seps-dtbundle`), the two `L^1` fibre hypotheses (`MATH-P08-Seps-fibre-L1`), and a joint
  exhibition of `IsDtCoeff` with `IsWeightCoeff` at one datum, which exists nowhere. The four
  `alignment:` rows say this individually; the page must not be read as "the four objects of the
  packet are in `L^2`", only as "the four objects of the packet are in `L^2` whenever the inputs
  `lem:P08-L2`'s own proof spends are supplied".
- **Items 69-71 landed 2026-08-07 and do NOT consume this module.** `prop:P08-decomp` (item 69),
  `eq:P08-topgone` (item 70) and `eq:P08-vaLg` (item 71) are `Nonlinear.decomposition`,
  `Nonlinear.inner_Bw_BLw_eq_commutator` and `Nonlinear.B_velocityMul_Lg_eq` in
  `Gevrey/Nonlinear/Algebraic{,/Steps}.lean`. They are identities between `CylinderL2 d d`
  **elements**, whose `L^2`-ness is carried by their type, so the licensing `lem:P08-L2` supplies is
  never spent there -- and in particular `prop:P08-decomp`'s Step 2 turned out to be a 22-line
  consequence of `plancherel_inner_sourceNormalized`, needing no part of item 68. Nothing in this
  module or its siblings is `prop:P08-decomp`, `thm:P08-main`, or any part of the nonlinear energy
  estimate, and nothing here may be cited as one.
- `B_velocityMul_Seps_Lg_memL2` is a specialization of item 37 rather than new content, and its
  docstring says so. It is one level of wrapping, in the direction of the source's own statement
  (the `M`-slot discharged at `M = 1`), and it exists so that the fidelity record shows four objects.
