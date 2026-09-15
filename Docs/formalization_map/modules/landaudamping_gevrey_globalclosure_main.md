---
module_path: LandauDamping/Gevrey/GlobalClosure/Main.lean
import_path: LandauDamping.Gevrey.GlobalClosure.Main
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p14-global-bootstrap-closure
alignment:
  - label: thm:P14-closure
    declaration: global_closure
    status: partial
    divergence: stated over the `GlobalData` bundle, which carries the abstract modulus-of-continuity
      hypothesis `hmod` (register entry `DEC-P19-ener-modulus`) that `sec:P14-conv` does not state; `K_ρ`
      is pinned at `Density.KRho d P C_R gamma`, the constant P13 produces, rather than
      left free; and the source's sup-and-contradiction proof is replaced by the landed
      clopen argument, which `rem:P14-clopen-equiv` explicitly authorizes, so the
      trichotomy of `lem:P14-interval` is not stated.
  - label: thm:P14-closure
    declaration: global_closure_horizonSup
    status: partial
    divergence: the infinite-horizon half of the same statement, with the same divergences;
      the monotonicity that licenses reading `horizonSup` as the `T → ∞` value is supplied
      separately by `GlobalData.monotoneOn_Rho_eps` / `…_Ener_eps` and is not a hypothesis
      of the abstract engine.
  - label: cor:P09-diss
    source: p09-energy-bootstrap-improvement
    declaration: diss_bound
    status: partial
    divergence: P09's dissipation bound read at `Diss_ε(T)` rather than at the anonymous
      integral, and inheriting the `GlobalData` bundle's `hmod` (register entry `DEC-P19-ener-modulus`);
      the constant is the `4K` ceiling-substituted `Cdiss`, which is what the source's own
      display uses.
  - label: thm:P14-main
    declaration: diss_bound
    status: partial
    divergence: the dissipation clause of the headline in isolation, at one fixed horizon;
      inherits the bundle's `hmod` (register entry `DEC-P19-ener-modulus`), and `ε_A` enters only through
      `ε₀ ≤ ε_A`.
  - label: thm:P14-main
    declaration: global_bound_uniform
    status: partial
    divergence: the same three clauses as `global_bound`, with `∃ C_HL` moved outside the
      `GlobalData` binder so that one reaction constant, one threshold `ε_*` and one triple of
      headline constants serve every bundle over the same `(P, C_R, γ_W, C_W, C_W')`; the proof
      term is unchanged, and it inherits the bundle's `hmod` (register entry `DEC-P19-ener-modulus`) exactly as
      `global_bound` does.
  - label: eq:P15-uniform
    source: p15-epsilon-limit-scattering
    declaration: global_bound_family
    status: partial
    divergence: the P14 closure read along a family `ε ↦ GDfam ε` of bundles sharing the
      bracketed constants, which is what `eq:P15-uniform` asserts; it inherits every divergence
      of `global_bound_uniform`, and the indexing hypothesis `(GDfam ε).data13.eps = ε` is a
      naming convention rather than a constraint, so the statement is strictly more general than
      the source's: the source quantifies over solutions of the regularized equation, while
      `global_bound_family` quantifies over an arbitrary `GlobalData` family rather than over
      instances of a solution type. A coefficient-carrier realization of that equation has since
      landed (`Limit.RegProfileSolution`/`Limit.UnregProfileSolution`, register entry
      `MATH-P10-regprofile`), but nothing here restricts this statement's family to instances of it,
      which is what makes the reading more general.
  - label: thm:P14-main
    declaration: global_bound
    status: partial
    divergence: inherits the `GlobalData` bundle's `hmod` (register entry `DEC-P19-ener-modulus`) and
      nothing else; the four constants are transcribed from the landed signatures of
      `energy_improvement`, `absorption_of_bootstrap` and `density_improvement_toReal`
      rather than from the source's displays, and `c_λ` is pinned at `a·δ`, the value the
      landed `neg_deriv_lam_ge` supplies.
  - label: thm:P14-main
    declaration: global_bound_horizonSup
    status: partial
    divergence: the infinite-horizon form, in which `Diss_ε(∞)` is taken to be
      `Continuation.horizonSup (Diss_ε …)`; P01 leaves that value undefined (correction
      C5), so the reading is this packet's own extension of the convention. Also inherits
      the bundle's `hmod`.
  - label: cor:P14-verbatim
    declaration: global_bound_verbatim
    status: partial
    divergence: the source writes `≤ C K ε₀` with `C := 5` a separate symbol; the `5` is
      inlined here. Every other weakening is inherited from `global_bound_horizonSup`.
  - label: thm:P14-verbatim
    declaration: global_bound_verbatim
    status: partial
    divergence: same declaration as the `cor:P14-verbatim` row and the same divergences;
      the source states the corollary and the theorem in the same single-constant shape.
tags:
  - bootstrap
  - closure
  - headline
  - landau-damping
---

# `thm:P14-closure`, `thm:P14-main`, `cor:P14-verbatim`

The point of P14. The abstract two-constant bootstrap closure is run at the two bootstrap
quantities with **both** improvement steps supplied as theorems rather than hypotheses, and the
result is read off in the three forms the source states: per horizon, at the infinite horizon,
and in the single-constant "verbatim" shape.

## Main definitions

- `KEnerAt` — `KEner` at the packet's own arguments: `N_m` the multi-index cardinality and
  `K_ρ = KRho d P C_R gamma`.
- `epsStarAt` — `epsStar` at the packet's own arguments, with `c_λ` pinned at `a·δ`.

## Main theorems

- `one_le_KEnerAt` — `1 ≤ K_E`, from `one_le_Nm_cast` and `one_le_KRho`.
- `epsStarAt_pos` — `0 < ε_*`; only `C_♯`, `C_{b,2}`, `C_♭`, `C_T` stay hypothesised.
- `global_closure` — `thm:P14-closure`: `ρ_ε(T) ≤ 2K_ρε₀` and `Ener_ε(T) ≤ 2K_Eε₀` for `T ≥ 0`.
- `global_closure_horizonSup` — the same at `Continuation.horizonSup`.
- `diss_bound` — the dissipation clause, `Diss_ε(T) ≤ C_diss·ε₀`.
- `global_bound_uniform` — `thm:P14-main` with `∃ C_HL` hoisted outside the `GlobalData` binder
  (P15 gate G-1, branch (a)); same proof term.
- `global_bound_family` — **`eq:P15-uniform`**: the three clauses along a family of
  regularization parameters, with one set of constants for every `ε ∈ (0, ε₁]`.
- `global_bound` — `thm:P14-main`, the three clauses together.
- `global_bound_horizonSup` — `thm:P14-main`, infinite-horizon form.
- `global_bound_verbatim` — `cor:P14-verbatim` / `thm:P14-verbatim`, single-constant form.

Every closure theorem is radius-polymorphic: its smallness input is `SmallDataAt P mu`, with
`lam P 0 ≤ mu` for the initial energy comparison and `GD.data13.lamin ≤ mu ≤ P.lam1` for the density
comparison. Thus `mu = P.lam1` recovers the former full-radius scope, while the completion path
uses `mu = Limit.datumRadius P` without changing any output constant.

## Mathematical role

### The chain, and what is assumed at each link

    GlobalData                                     assumed (sec:P14-conv, plus `hmod`)
      ⇒ hH2 = energy_improvement_of_globalData     proved  (P09)
      ⇒ hH3 = density_improvement_of_globalData    proved  (P13)
      ⇒ global_closure                             proved  (bootstrap_closure_two)
      ⇒ diss_bound                                 proved  (EnergyScalars.dissipation_le)
      ⇒ global_bound / …_horizonSup / …_verbatim   proved

Nothing on that chain is a free assumption. The only inputs are `GlobalData`'s standing
regularity and P13's six parameter conditions (`hq`, `has`, `hathr`, `hg`, `hCR0`, `hCW0`). In
particular the packet's gate G-A, ruled to branch (b), is executed rather than approximated: an
"abstracted" P14 would have taken `hH2`/`hH3` as hypotheses and proved only that the closure
follows from them.

### The quantifier ledger, in the type

`rem:P14-quantifiers` reads `fixed data ⇝ C_HL ⇝ K_ρ ⇝ K_E ⇝ ε_* ⇝ ε₀ ⇝ T`, and that is exactly
the binder order of `global_bound`: `C_HL` is produced by the `∃` at the head, before any `ε₀` is
named; `K_ρ` is a closed `def` of `(d, P, C_R, gamma)` alone; `K_E` binds after it; `ε_*`
mentions `C_HL` and so comes after; `T` last. Expressing that order at all is what the packet's
repair R1 bought — before it, `assembly_flat_of_P12` bound `ε₀` *before* its `∃ C_HL` and the
ledger could not be stated in Lean (register entry `HYG-P12-eps0-before-CHL`).

### Why the dissipation clause assumes nothing extra

`diss_eps_sq_eq_setIntegral` turns `Diss_ε(T)²` into the scalar Bochner integral that
`EnergyBootstrap.dissipation_bound` bounds. That is a theorem, not a hypothesis, because
`GlobalData` pins `dotlam` and `D`; its integrability side condition is the bundle's own `intD`.
An earlier revision of the packet's blueprint carried an `hDiss` hypothesis here and it was a
planning error, recorded and closed as register entry `MATH-P14-diss-carrier`.

### `K_ρ` pinned, `K_E` free

The closure is stated with `K_ρ = Density.KRho d P C_R gamma` rather than a free constant with a
comparison hypothesis: `hH3`'s conclusion is at that constant, so a free `K_ρ` would need
`KRho ≤ K_ρ` and buy nothing. `K_E` stays free in `global_closure`, subject only to
`eq:P09-KE`'s choice inequality, and is instantiated at `KEnerAt` in `global_bound`.

## Regime

Per-horizon results for every `0 ≤ T`; infinite-horizon results at `Continuation.horizonSup`, the
supremum over `[0,∞)`. `c_λ` is pinned at `P.a * P.delta`, the constant the landed
`neg_deriv_lam_ge` provides after the `DEC-10` Slice B redefinition of the Gevrey radius; under
P01's earlier closed-form radius no positive `c_λ` worked at `t = 0` and the whole chain would
have been vacuous (the packet's gate G-E). The enclosing small-data radius `mu` may be chosen
anywhere between the bundle's analytic datum radius and `P.lam1`.

## Downstream users

P15 (the `ε → 0` limit and scattering), which is out of scope for this packet.

## Deferred tasks

- No `sorry`/`admit`/`axiom`; all eight declarations are in `Meta/AxiomsAudit.lean`.
- The page is `partial` because every statement is conditioned on a `GlobalData`, whose `hmod`
  field is register entry `DEC-P19-ener-modulus` and which nothing in this repository constructs
  (register entry `MATH-P14-improvement-plumbing`). No mathematics is owed anywhere on the chain.
- **P19 Layer A, 2026-08-22:** `GlobalData`'s parameter list lost `Mx`, `rstar`, `sstar`, so every
  signature on this page is three parameters shorter. No statement's mathematical content changed;
  what changed is that the bundle no longer names a `RegularizedVP` object anywhere.
- The pointwise-decay corollary (packet flag F5) is out of scope by the source's own text,
  deferred to P15.
