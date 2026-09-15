---
module_path: LandauDamping/Gevrey/Nonlinear/Constants.lean
import_path: LandauDamping.Gevrey.Nonlinear.Constants
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-q
    declaration: qOrder
    status: proved
    divergence: the source admits any `q` with `2q > d`; the Lean pins the canonical least such
      integer `floor(d/2) + 1`, so every downstream constant is a function of `d` alone.
  - label: eq:P08-q
    declaration: Sq
    status: proved
    divergence: `S_q` at the pinned `q = qOrder d`; it is `AnalysisBase`'s `latticeBracketConst`,
      whose sum runs over all of `Z^d` exactly as the display writes it.
  - label: eq:P08-Nm
    declaration: Nm
    status: partial
    divergence: N_m is the cardinality of the multi-index set of degree at most m, and its closed
      form binom(m+d,d) is not proved.
  - label: eq:P08-Gamma
    declaration: GammaConst
    status: partial
    divergence: the maximum is spelled `Finset.fold max 0`, which is total where the source's max
      over the index set is undefined; every summand is nonnegative, so the two agree wherever the
      source's is defined. Same spelling as `GaussianSymbol.SigmaConst`, which this sums.
  - label: eq:P08-Omega
    declaration: OmegaConst
    status: partial
    divergence: the same `Finset.fold max 0` spelling of the maximum as `GammaConst`. **CORRECTED
      2026-08-05 at the P08 audit:** this row previously claimed `|alpha-beta|` "is spelled with
      truncated natural subtraction, which agrees with the source on the summation range
      `beta <= alpha`". It is not truncated subtraction -- elaborated, the term is
      `sum_j ((alpha j : R) - (beta j : R))`, real subtraction of casts, which matches `|alpha-beta|`
      unconditionally and needs no appeal to the summation range. The row erred toward
      over-disclosure, but a row that misdescribes the Lean cannot be checked against it.
  - label: eq:P08-M
    declaration: M1
    status: proved
  - label: eq:P08-M
    declaration: M2
    status: proved
  - label: eq:P08-M
    declaration: Pconst
    status: proved
  - label: eq:P08-Csharp
    declaration: Csharp
    status: partial
    divergence: transcribed verbatim, and the dependence audit of A2/Step 6 is realized in its
      argument list `(d m : N) (s sigma C_W : R)`, so that `eps`, `T`, `t`, `alpha`, `lambda`,
      `f_eps` and `rho_eps` are type-level absent. **`partial` on ONE inherited narrowing rather than
      on the transcription** -- `N_m` is the cardinality of the multi-index set and its closed form
      `binom(m+d,d)` is unproved (`MATH-P08-Nmchoose`). Nothing else is open here. This row
      previously also cited a second narrowing -- that `Gamma_m` and `Sigma^{(n)}` rest on
      `hermiteSupConst`, the supremum of the *closed product form*, unproved equal to the source's
      `H_beta`. **That was true when written and is now stale:** the identification is
      `Hermite.euclidCoordDerivFamily_gaussian` on
      `landaudamping_base_fieldtrace_fibersobolev_symbolderiv_gaussianderiv.md`, and
      `MATH-P08-sigmaderiv-open` closed
      on it. No landed declaration consumes `Csharp`, so nothing rests on it yet.
  - label: eq:P08-Csharp
    declaration: Cflat
    status: partial
    divergence: same signature audit as `Csharp`, and the same single inherited narrowing --
      `N_m`'s closed form (`MATH-P08-Nmchoose`). The Hermite identification this row used to cite is
      proved; see `Csharp` above.
tags:
  - landau-damping
  - gevrey
  - explicit-constants
  - multi-index
  - asymptotics
---

# P08 slice 2 -- every constant of `eq:P08-Csharp` and `eq:P08-M`, in closed form

`thm:P08-main`'s constants `C_sharp` and `C_flat` are explicit: no existential, no absorbed factor,
and no dependence on `eps`, `T`, `t`, `alpha`, `lambda`, `f_eps` or `rho_eps`. Each is a named `def`
with its own positivity or lower-bound lemma.

**`eq:P08-Sigma` is no longer here.** `mu_n` and `Sigma^{(n)}` were defined in this module until
2026-08-10 and are now `GaussianSymbol.muConst` and `GaussianSymbol.SigmaConst` on
`landaudamping_base_fieldtrace_fibersobolev_symbolderiv_symbolconstants.md`, with `kappa_0 = 1`
(`Hermite.hermiteSupConst_zero`) beside `kappa_beta` -- they are statements about
`FieldTrace.sepsSymbol`'s derivatives rather than about the commutator (`PROM-P08-sigmaderiv`, and
the P08 source's own flag F4). `Gamma_m` and `Omega_m` below import `SigmaConst` from there.

## Main definitions

- `qOrder` -- `eq:P08-q`'s order `q = floor(d/2) + 1`.
- `Sq` -- `eq:P08-q`'s `S_q`, the `l^2` lattice constant.
- `Nm` -- `eq:P08-Nm`, the number of multi-indices of degree at most `m`.
- `multiChoose` -- the multi-index binomial coefficient `prod_j C(gamma_j, beta_j)`.
- `GammaConst` -- `eq:P08-Gamma`'s `Gamma_m`.
- `OmegaConst` -- `eq:P08-Omega`'s `Omega_m`.
- `M1`, `M2`, `Pconst` -- the three constants of `eq:P08-M`.
- `Csharp`, `Cflat` -- `eq:P08-Csharp`.

## Main theorems

- `qOrder_gt_half` -- `(d:R)/2 < qOrder d`, the spelling every `AnalysisBase` trilinear hypothesis takes.
- `Sq_pos`, `Nm_pos` -- the basic data.
- `multiChoose_self_zero` -- `C(gamma, 0) = 1`.
- `one_le_GammaConst`, `GammaConst_pos` -- `1 <= Gamma_m`, from the `beta = 0` term at `gamma = 0`.
- `OmegaConst_nonneg`, `OmegaConst_zero` -- `Omega_0 = 0`, which is what makes `C_sharp = M_1` at `m = 0`.
- `M1_pos`, `M2_pos`, `Pconst_pos`, `Pconst_nonneg`, `Csharp_pos`, `Cflat_pos` -- the positivity battery.

## Mathematical role

`Csharp`'s signature is the mechanical realization of `rem:P08-quantifiers`: the forbidden
dependencies are not merely absent from the proof, they cannot be written. In particular no
`LDParameters` appears anywhere in the P08 layer, which is what keeps `m > d/2` -- the one
hypothesis of `thm:P08-main` the source shows is unused (`rem:P08-unused`) -- out of the statement.

`GaussianSymbol.SigmaConst_zero` (`Sigma^{(0)} = 1`), `Gamma_0 = 1` and `Omega_0 = 0` together give `C_sharp = M_1` and
`C_flat = M_2` at `m = 0`, which is the normalization `prop:P08-t0-failure` assumes when it shows
the first-pass statement `prop:P08-verbatim` is false at `t = 0`. That counterexample is
deliberately not formalized (`MATH-P08-t0`).

## Downstream users

`Gevrey/Nonlinear/Estimates.lean` consumes `Pconst`, `Sq` and `qOrder` in the four trilinear
estimates. `Gevrey/Nonlinear/VelocityNorm.lean` consumes `GammaConst` in `lem:P08-vSeps-norm`, and
`Gevrey/Nonlinear/VelocityExpansion.lean` consumes `multiChoose` in `eq:P08-vSeps` -- where the
base-layer combinatorics is stated as `prod_j Nat.choose (gamma j) (beta j)`, `multiChoose`'s
definitional body, so the gap closes by `rfl` and `multiChoose` did not have to move.
`Gevrey/Nonlinear/Commutator.lean` consumes `M1`, `M2`, `M1_pos` and `M2_pos` in
`abs_inner_commutator_le` (`eq:P08-maincomm`), which is where the two constants were headed. Still
without a landed consumer: `OmegaConst` (`lem:P08-S`) and `Csharp`/`Cflat` (`thm:P08-main`).

## Compatibility notes

The blueprint spells the three index sets with `Finset.univ.filter (fun alpha : Fin d -> N => ...)`,
which does not typecheck -- `Fin d -> N` is not a `Fintype`. The repo's own
`MultiIndex.multiIndexLeDeg d m` is the same finite set and is used instead, with
`Finset.Nat.antidiagonalTuple d n` for exact degree. This is a spelling fix, not a change of
statement.

The maxima are `Finset.fold max 0` rather than `Finset.sup'`, because `sup'` demands a nonemptiness
proof the index set does not always admit (`d = 0`, `n > 0`) and `Finset.sup` demands an
`OrderBot` that `R` does not have. Recorded as a `partial` divergence on the three affected rows.

`Nm_eq_choose` is dropped per the blueprint's own item-15 fallback (risk 7): the stars-and-bars
bijection is expensive in Lean and `thm:P08-main` needs only that `N_m` counts the set.

**Split 2026-08-10.** Eight declarations left this module for
`Base/FieldTrace/FiberSobolev/SymbolDeriv/SymbolConstants.lean` and `.../SymbolDeriv/Hermite.lean`:
`muConst`, `muConst_zero`, `muConst_nonneg`, `SigmaConst`, `SigmaConst_nonneg`, `le_SigmaConst`,
`SigmaConst_zero` and `hermiteSupConst_zero` (302 lines and 33 declarations before, 251 and 25
after). No statement and no proof changed; the module docstring's `## Source` line dropped
`eq:P08-Sigma` in the same commit, and the `import` of `Gevrey/Nonlinear/Hermite.lean` became an
import of the relocated `SymbolConstants`.

`Pconst` carries an `s` slot it does not consume, because `eq:P08-M` writes it in the same parameter
list as `M_1` and `M_2`; the local `linter.unusedVariables` suppression says so.

## Deferred tasks

Open (`MATH-P08-Nmchoose`): `Nm_eq_choose`, the closed form `binom(m+d,d)` of `N_m`.

Blueprint items 26-27 (`mu_n` as a supremum, and the pointwise bound `u^n e^{-u^2/2} <= mu_n`) were
named here as open until the R1/R2 audit, are proved, and are no longer this module's at all -- see
`landaudamping_base_fieldtrace_fibersobolev_symbolderiv_symbolconstants.md`.

No `sorry`/`admit`/`axiom`.
