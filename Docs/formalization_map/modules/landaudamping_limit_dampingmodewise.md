---
module_path: LandauDamping/Limit/DampingModewise.lean
import_path: LandauDamping.Limit.DampingModewise
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: thm:P15-damping
    declaration: damping_modewise
    status: partial
    divergence: "the Gevrey radius is frozen at its limiting value `lamInf` rather than carried as
      `lam P t`, because the weight must be nondecreasing in `t` for the tail-decay argument and
      `lam P t` is strictly decreasing; and the residual `<k>^{2q/3}` factor on the right is the
      cost of stating the estimate at the `H^q`-weighted mode rather than at the bare one.
      Everything else is exact: the rate is the honest cube root of the weight that
      `Ener_eps`/`Rho_eps` actually propagate. As with every P15 Layer-G statement it is asserted
      for an arbitrary `Limit.ScatteringData` bundle rather than under `thm:P15-limit`'s hypotheses
      (gate G-2 branch (b)), and it bounds each mode separately rather than the summed `H^q` norm,
      so it neither implies nor is implied by `Limit.damping`."
tags:
  - landau-damping
  - p15
  - p17
  - damping
  - gevrey
---

# `LandauDamping/Limit/DampingModewise.lean`

`thm:P15-damping` mode-wise: the Gevrey-class decay rate at each fixed nonzero mode, of which the
landed `<t>^{-2b/3}` is the `k`-uniform shadow.

## Main definitions

- `streamModeInf` -- `<k,tau k>^sigma exp(lamInf <k,tau k>^s)`, the streaming symbol on the
  characteristic line with the Gevrey radius **frozen at its limit** `lamInf`. The freezing is what
  makes it nondecreasing in `tau >= 0`, which the genuine symbol (carrying the antitone `lam P tau`)
  is not.
- `modeWeight` -- `<tau>^{2b} (streamModeInf P k tau / <k>^q)^2`, the weight the mode-wise
  tail-decay argument is run against: exactly the three factors `rhoTail` propagates, with the
  radius frozen, divided by the `tau`-independent `<k>^{2q}` so that it multiplies the
  `H^q`-weighted mode rather than the bare one.
- `modeDampConst` -- `(64 C_1 K_E K_rho^2)^{1/3}`, i.e. `dampConst`'s second factor; the field's
  `1 + C_W 2^{gamma_W/2}` is absent because the mode-wise statement is about the density alone.

## Main theorems

- `streamModeInf_pos`, `streamModeInf_nonneg` -- positivity of the frozen symbol.
- `streamModeInf_le_sobolevGevreyWeight` -- the frozen symbol is below the genuine one at every real
  time. This is where `lamInf_lt_lam` earns its keep, and it is why the mode-wise statement needs no
  new fact about `lam`.
- `monotoneOn_mixedBracket_onLine` -- `tau |-> <k, tau k>` is nondecreasing on `[0,infinity)`, from
  `CylinderFourier.mixedBracket_onLine_sq`. Necessarily gated: the function is even in `tau`.
- `monotoneOn_streamModeInf` -- the frozen symbol inherits that monotonicity (`sigma >= 0`,
  `lamInf > 0`, `s > 0`).
- `latticeBracket_rpow_pos` -- `0 < <k>^q` for every real `q`, the positivity fact the `<k>^{+-q}`
  cancellations need; a companion to `latticeBracket_nonneg` / `one_le_latticeBracket` in
  `Limit/FieldUniform.lean`.
- `modeWeight_pos`, `monotoneOn_modeWeight` -- the two weight hypotheses of
  `FunctionSpaces.lipschitz_tail_decay_weighted`.
- `modeWeight_rpow_neg_third` -- the factored `-1/3` power of the weight, `sympy`-verified
  (residual `0`): `modeWeight^{-1/3} = <t>^{-2b/3} <k,tk>^{-2sigma/3} exp(-(2/3) lamInf <k,tk>^s)
  <k>^{2q/3}`.
- `modeWeight_mul_sq_le` -- **one term of a convergent nonnegative sum is below the sum**: the whole
  mathematical content of the refinement.
- `modeWeight_tail_le` -- the mode-wise reading of `eq:P15-limit-bounds`' density half; this is
  where the junk-freeness of the bundle's `rhoTail` (stated in `[0,infinity]`, not at the
  real-valued `Rho_eps`) is spent, since at the real-valued form the lemma would be vacuous.
- `modeDampConst_nonneg` -- positivity of the constant.
- `damping_modewise` -- **`thm:P15-damping`, strong form.** The mode-wise Gevrey rate, for every
  `k /= 0` and `t >= 0`, with **no summability hypothesis at all**.
- `damping_modewise_uniform_le` -- the same bound with the two Gevrey factors (both `<= 1`) dropped,
  leaving exactly `<t>^{-2b/3} <k>^{2q/3}`.

## Mathematical role

`Limit.damping`'s rate is uniform in `k`, and that is the only reason it keeps no `k`-dependent
decay: the quantity the bootstrap propagates is the *streaming* density norm, whose weight at a
fixed nonzero `k` grows like `<k,tk>^sigma e^{lam(t)<k,tk>^s}`, and
`Limit.bareDensityHNorm_le_streamDensityNorm` throws all of that away in one step (`<k>^q <= A(t;k)`)
because a `k`-uniform statement can keep no more. That step is untouched and still valid; this
module adds an independent, strictly stronger mode-wise statement rather than repairing it.

**The exponential factor is genuine decay, not decoration.** `lamInf` is a positive constant of the
parameter hierarchy (`lamInf_pos`), fixed once and for all; `<k,tk> >= 1` and `s > 0`. A reader who
does not know `lamInf > 0` cannot distinguish `damping_modewise` from a vacuous statement, which is
why the file's docstring says so explicitly.

**Why the radius is frozen.** `FunctionSpaces.lipschitz_tail_decay_weighted` places a bump of width
proportional to `h(t)` to the *right* of `t` and needs the weight there to be at least the weight at
`t`; its weight must therefore be nondecreasing. The genuine radius `lam P t` is antitone
(`antitone_lam`), so it cannot be used. Freezing at `lamInf < lam P t` (`lamInf_lt_lam`) restores
monotonicity; it is a real, disclosed loss, and it costs nothing asymptotically because
`lam P t -> lamInf` (`tendsto_lam_atTop`). That is the packet's one substantive divergence and it is
the `divergence:` of the row above.

**`damping_modewise_uniform_le` is a companion, not a replacement.** It exists to make the
strong/weak relation a theorem rather than prose. `Limit.damping` and
`Limit.damping_of_scatteringData` bound the *summed* `||rho(t)||_{H^q} + ||E(t)||_{H^{q+1}}`; this
bounds each mode separately. Neither implies the other, and a later reader should not try to
"reconcile" them.

**No overclaim.** Nothing here makes `thm:P15-damping` unconditional. Every statement is for an
arbitrary `Limit.ScatteringData` bundle, whose only inhabitant today is `scatteringData_zero`.

## Downstream users

None inside this repository: this is a leaf, alongside `Limit.damping`.

## Compatibility notes

**Page status is `partial`, matching `Limit/Damping.lean`.** Every theorem here takes a
`Limit.ScatteringData` bundle as an argument, and the only inhabitant of that bundle in this
repository is the degenerate `Limit.scatteringData_zero`, so the module's content is conditional in
`check_page_status.py`'s sense. Strengthening the rate in the `k`-direction does not touch that.

Four hypotheses the blueprint listed are absent because they are not needed, which makes the
statements strictly more general and affects no label: `modeWeight_mul_sq_le` and `modeWeight_tail_le`
are stated without `0 <= q`, `k /= 0` and `0 <= tau` (all three hold at every real time and every
`k`, since `lamInf_lt_lam` and the bundle's `hstream` are ungated and the `tsum` runs over the full
lattice); `monotoneOn_modeWeight` without `0 <= q` (the `<k>^{-2q}` factor is `tau`-independent); and
`damping_modewise` / `damping_modewise_uniform_le` without the fixed-time `ell^2_k` summability
`hsum` -- a single-mode statement involves no `ell^2_k` sum of the density, so `hsum` never arises.
`k /= 0` **is** needed in `damping_modewise`, in exactly one place and not in any estimate:
`Limit.lipschitz_partialDensityHNorm` is indexed by finite subsets of the punctured lattice, matching
`bareDensityHNorm`'s index set.

At `k = 0` every definition here is still well behaved (`mixedBracket 0 0 = 1`), and nothing
degenerates at `d = 1` or `d = 0`; the two headline theorems are simply not asserted at `k = 0`,
matching `bareDensityHNorm`'s punctured index set.

## Deferred tasks

None created. `MATH-P17-modewise-rate` is **closed** by `damping_modewise` (its trigger is now
`expect: present` and guards the closure). `MATH-P15-rate-sharp` remains **open and is not repaired
here**: it is about the `t`-exponent of the uniform rate, and `damping_modewise`'s `t`-exponent is
the same `-2b/3` for the same reason -- `Limit.current_bound` is still a bounded, not decaying, bound
on the time derivative, so the cube root in the tail-decay lemma is unchanged.
`damping_modewise_uniform_le` makes that visible as a theorem.

## R11 note (2026-09-11)

`Limit.damping_modewise` and `Limit.damping_modewise_uniform_le` carry two GATE S-i consequences:
the budget is stated against the bundle's retained pointwise range `mrange`, and the one-sided
endpoint derivative `hdt0` is an explicit hypothesis (`MATH-R11-dttrace-endpoint`). Both
conclusions are unchanged.
