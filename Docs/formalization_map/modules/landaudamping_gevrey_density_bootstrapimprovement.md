---
module_path: LandauDamping/Gevrey/Density/BootstrapImprovement.lean
import_path: LandauDamping.Gevrey.Density.BootstrapImprovement
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: partial
source: p13-density-bootstrap-improvement
alignment:
  - label: thm:P13-main
    declaration: density_improvement
    status: proved
  - label: cor:P13-verbatim
    declaration: density_improvement_singleK
    status: proved
  - label: prop:P13-improve-verbatim
    declaration: density_improvement_singleK
    status: partial
    divergence: The first-pass proposition's "for `K` large enough and `eps0` small enough
      independently of `eps, T`" is made explicit here as `K >= K_Rho` and the displayed
      threshold `eq:P13-eps0-single`, and the regularization is restricted to the interval
      `(0, eps1]` inherited from P11 and P12 rather than to all positive `eps`. That restriction
      is correction C1 of the source itself, not a narrowing invented in Lean.
  - label: prop:P13-H-verbatim
    declaration: assembly_flat_of_P12
    status: partial
    divergence: Carried by the landed P12 corollary rather than by a declaration of this module,
      per `rem:P13-already`. What is formalized is the source estimate already composed with
      P10's Volterra reduction, so the conclusion is a bound on `Volterra.Resolvent.Nb` and not
      on the mixed norm of `H_eps` itself, and the implicit constant of the first-pass display
      appears in the assembled closed form of correction C3.
  - label: prop:P13-singleK
    declaration: density_improvement_singleK
    status: partial
    divergence: Recorded as module prose, not as a Lean declaration -- it is a meta-statement
      comparing `density_improvement_singleK` with P09's own single-`K` proposition, and has no
      formalizable content of its own. The source itself says so. The witness named here is the
      theorem whose existence is the proposition's positive half.
tags:
  - landau-damping
  - p13
  - bootstrap
  - density
  - assembly
---

# The density bootstrap improvement (`thm:P13-main`, `cor:P13-verbatim`)

## Main theorems
- `density_improvement` -- **`thm:P13-main` (`eq:P13-master`)**, the packet's deliverable: under the hypotheses of `Density.assembly_flat_of_P12`, `Ener_eps(T) <= 4 K_Ener eps0` and `eq:P13-eps0` give `Nb(T) <= ofReal (2 K_Rho eps0)`, with `K_Rho` a closed `def` fixed before `K_Ener` is quantified.
- `density_improvement_toReal` -- the same bound with the left-hand side in `ℝ`, the shape P09's `cor:P09-improve` consumes.
- `density_improvement_singleK` -- **`cor:P13-verbatim` (`eq:P13-improved-single`)**, the first-pass statement, proved from bootstrap bounds on both factors and `eq:P13-eps0-single`.

## Mathematical role
This is the `(H3)` arithmetic that `Density.assembly_flat_of_P12`'s own docstring names as
missing. `density_improvement` supplies it in the `(K_Rho, K_Ener)`-**separated** form
`DEC-P09-twoK` asks P13 for: the only bootstrap hypothesis is on `Ener_eps`, no hypothesis on
`Nb` is used beyond `hfin`, and `K_Rho` depends on `(d, P, C_R, gamma)` alone. That much of
`rem:P13-quantifiers`' ledger is expressed in the type -- `KRho` is a closed `def` and `K_Ener`
is universally quantified after it, which is what lets P09 choose `K_Ener` after `K_Rho` without
P13 being re-run.

**The ledger is now fully expressed — P14 items 2-4 made the landed-statement edit P13 deferred.**
The order at P13 was `d, P, C_R, gamma, C_W, C_W', eps0` (theorem parameters, with
`heps00 : 0 <= eps0` among the hypotheses), then `exists C_HL`, then `eps, G0, M, K_Ener`, then
`T`, then the data -- so `eps0` was fixed *before* `C_HL` existed, while the source's ledger fixes
`C_HL` from the data and chooses `eps0` last. `C_HL` was `eps0`-free in fact (it is `Nb_THL_le`'s
`C0 + C1`) but not by type, and the two `alignment:` rows above carried that as their
`divergence:`. The order is now `d, P, C_R, gamma, C_W, C_W'`, then `exists C_HL`, then
`eps0` with its `0 <= eps0`, then `eps, G0, M, K_Ener`, then `T`, then the data -- so both rows
are `status: proved`, with no divergence left on this axis. The enabling edit is P14 item 1 on
`Density.assembly_flat_of_P12`'s signature, which this packet's risk R3 had put out of scope; the
register entry `HYG-P12-eps0-before-CHL` is **closed** (2026-08-16) -- P14's own headline
(`GlobalClosure/Main.lean`'s `epsStar`/`global_bound`) spends the corrected order in its ledger
position, which is what the entry's remaining half asked for.

The route is absorption (`improvement_arith`), never substitution of an a priori bound for the
quantity being improved (`rem:P13-no-rho-hyp`).

## Compatibility notes
**The conclusion is at `Volterra.Resolvent.Nb`, and it now agrees with `LandauDamping.Rho_eps`.**
The source's `Rho_eps(T)` is P10's `N_b` over the punctured lattice (`def:P10-Nb`, quoted by
`sec:P13-conv`), which is the landed `Volterra.Resolvent.Nb`. **Superseded 2026-08-15 by P14's
repair R2 (register `LBL-P07-F4`, narrowed):** this note used to warn that `LandauDamping.Rho_eps`
was a different, larger object -- `Nb_eq_Rho_eps` reading `Rho_eps P u T = (NbAll P T u).toReal`, a
sum over all of the lattice, with `Nb_le_NbAll` running the wrong way to transfer an upper bound.
That is no longer true: `Rho_eps` is now defined over the punctured lattice `{k // k /= 0}`, and
`Nb_eq_Rho_eps` concludes `Rho_eps P u T = (Nb P T u).toReal` directly. The theorem of this module
*is* stated at `Rho_eps` elsewhere in this repo (`density_improvement_of_globalData`,
`GlobalClosure/Improvement.lean`). `LBL-P07-F4`'s Lean-side half is done; its remaining scope is
P01's tex not yet naming the lattice.

**`eps` and `eps0` are unrelated scalars.** `eps` is the regularization, restricted to
`(0, eps1]` by correction C1; `eps0` is the bootstrap smallness. Every statement here uses both
and never confuses them.

**`heps00 : 0 <= eps0` is added, and travels with `eps0`'s binder.** It is not in
`assembly_flat_of_P12`'s own signature and is needed to know `4 K_Ener eps0 >= 0`. At P13 it was
a hypothesis of the theorem *prefix*, alongside `eps0` itself; since P14 item 2 it sits
immediately inside the `exists C_HL`, as `for all eps0, 0 <= eps0 -> ...`. Everything from the
`T` quantifier onward is `assembly_flat_of_P12`'s hypothesis block, verbatim and in the same
order.

**Landed-statement edit — P14 items 2-4 hoisted `eps0` inside the `exists C_HL`.** All three
headline theorems here used to read

```
(P) (hq) (has) (hathr) (C_R gamma C_W C_W' eps0 : ℝ) (hg) (hCR0) (hCW0) (heps00 : 0 ≤ eps0) :
  ∃ C_HL : ℝ, 0 ≤ C_HL ∧ ∀ (ε G0 M K_Ener : ℝ), …
```

(`density_improvement_singleK` with `K` in place of `K_Ener`), and now read
`… (C_R gamma C_W C_W' : ℝ) (hg) (hCR0) (hCW0) : ∃ C_HL : ℝ, 0 ≤ C_HL ∧ ∀ eps0 : ℝ, 0 ≤ eps0 →
∀ (ε G0 M K_Ener : ℝ), …` with the body otherwise unchanged. Each proof gained
`intro eps0 heps00` and passes `eps0` on to its own dependency; no other proof step moved.

**The packet landed as four files, not one.** The blueprint's `targets:` names a single
`BootstrapImprovement.lean`; items 2-5 are in `BootstrapImprovement/Regions.lean`, items 6-7 in
`BootstrapImprovement/Split.lean`, item 8 and the two `[0,infinity]` arithmetic cores in
`BootstrapImprovement/Arithmetic.lean`, and items 9-12 here. One file would have been about 1250
lines, because three verbatim copies of `assembly_flat_of_P12`'s 79-line hypothesis block and six
spelled-out integrability hypotheses do not compress. All four modules declare declarations and
carry their own page; none is a zero-declaration shell.

**Item 5 of the source's own list must not substitute for item 4.** `density_improvement_singleK`
requires a bootstrap hypothesis on `Nb` itself with the *same* `K` as the one on `Ener_eps`, and
P09's obstruction forces P01's admissible set to carry two different constants. Only
`density_improvement` / `density_improvement_toReal` composes with P09's `cor:P09-improve`; the
warning is repeated verbatim in the corollary's own docstring.

## Downstream users
P14 (`global bootstrap closure`) and P09's `cor:P09-improve`, both of which need the separated
form. P01 still states its admissibility predicate with a single `K` -- source flag F1, and the
half of `DEC-P09-twoK` that is not P13's to supply.

## Deferred tasks
`HYG-P12-eps0-before-CHL` was filed by the P13 audit -- `Density.assembly_flat_of_P12` bound
`eps0` before its `exists C_HL`, so neither headline theorem here could state
`rem:P13-quantifiers`' ledger in full, and fixing it was a signature edit to a landed P12 theorem,
out of scope for P13 (risk R3). **P14 items 1-4 made that edit**, so the two rows above are
`status: proved` and the module-prose paragraph above records the old signature. The register
entry is **narrowed, not closed**: what remains open is the rest of the packet's quantifier
hygiene, which is not this module's.

`DEC-P09-twoK` is **narrowed, not closed** by this module: its trigger's P13 clause fires here,
but the other clause -- P01 restating `def:P01-bootstrap-interval` and
`prop:P01-closure-target` with two constants -- is P01's edit and is untouched.

`MATH-P11-THL` is likewise narrowed and not closed; see
`BootstrapImprovement/Split.lean`'s page.

`LBL-P07-F4` is untouched: the bridge from `Nb` over the punctured lattice to `Rho_eps` over the
full lattice is not built here, and no statement in this module pretends to it.

## R11 Part A -- the datum radius threaded through (2026-09-11)

The three improvement statements gained `forall lam' : R, lam P 0 <= lam' -> lam' <= P.lam1 ->`
immediately before the datum block, and read `hregin`/`hL2in`/`hbddin` at `lam'`. The conclusions
are unchanged (`Density.KRho` is built from `Density.Cin` at `lambda_1`, which
`Density.CinAt_le_Cin` still delivers), so this is a pure hypothesis weakening.

## R12 Packet B radius migration (2026-09-13)

All improvement contracts now quantify mu, carry lam P 0 <= lam' <= mu <= P.lam1, and consume SmallDataAt P mu.
