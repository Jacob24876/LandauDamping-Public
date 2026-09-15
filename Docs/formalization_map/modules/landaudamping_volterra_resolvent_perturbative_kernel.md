---
module_path: LandauDamping/Volterra/Resolvent/Perturbative/Kernel.lean
import_path: LandauDamping.Volterra.Resolvent.Perturbative.Kernel
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: p10a-resolvent-perturbative
alignment:
  - label: def:P10a-Kern
    declaration: kernP10
    status: proved
    divergence: the velocity frequency `eta = kt` is spelled in the landed idiom
      `t . latticeToEuclidean k`, the same one `FieldTrace.densityTrace` uses; `|k|^2` is a natural
      power while the potential bound carries a real power, and the two meet exactly once, in
      `norm_kernP10_le_split`.
  - label: ass:P10a-resolvent
    declaration: measurable_kernP10
    status: partial
    divergence: adds measurability of `f0hat`, a hypothesis the source leaves implicit -- both in
      writing its convolution integrals and in the preamble clause of `ass:P10a-resolvent` that
      asks the resolvent to be measurable in time at each mode.
  - label: lem:P10a-majorant
    declaration: norm_kernP10_le_split
    status: proved
    divergence: stated at the **general** split `lambda_0 = mu + nu` of `rem:P10a-sharp-remark`
      rather than only at the source's `mu = nu = lambda_0/2`, and with no sign hypothesis on `nu`
      (the inequality never uses one); both are strengthenings. The source's own false
      justification line `|k|^{1-gamma_W} <= |k|^{-1}` at `gamma_W >= 1` (finding M2) is **not**
      transcribed -- the honest chain bounds `|k|^{1-gamma_W} <= 1` instead.
  - label: eq:P10a-majorant
    declaration: norm_kernP10_le
    status: proved
  - label: rem:P10a-sharp-remark
    declaration: split_le_quarter
    status: partial
    divergence: only the bare scalar inequality `mu(lambda_0 - mu) <= lambda_0^2/4` (the completed
      square) is formalized, with its equality case at `mu = lambda_0/2` omitted from the
      declaration itself (present only in its docstring, not as a `Lean` conjunct). The remark's
      actual quantitative content -- `eq:P10a-general-threshold`, `C_W C_f0 < e mu nu` as the
      condition a *general*-split existence theorem would need -- is **not stated anywhere**:
      `norm_kernP10_le_split` is an unconditional inequality carrying no threshold, and the only
      `ResDecay` theorem, `resDecay_perturbativeRes`, is proved at `mu = nu = lambda_0/2` only, not
      at a general split. So this row is the scalar AM-GM fact alone; the claim that `mu =
      lambda_0/2` is the split-optimizing choice *for a general-split existence theorem* is
      mathematically true but not a Lean statement (found at the P10a audit).
  - label: it:P10a-Rident
    declaration: resIdent_perturbativeRes
    status: proved
  - label: eq:P10a-CRgamma
    declaration: gammaRes
    status: proved
  - label: eq:P10a-star
    declaration: gammaRes_pos
    status: proved
  - label: it:P10a-Rdecay
    declaration: resDecay_perturbativeRes
    status: proved
  - label: thm:P10a-existence
    declaration: thm_P10a_existence
    status: partial
    divergence: adds the measurability hypothesis `Measurable f0hat`, which the source leaves
      implicit in writing its convolution integrals. The constants are bound before the mode
      quantifier inside `ResDecay`, exactly as `ass:P10a-resolvent` requires.
  - label: cor:P10a-closes-entry
    declaration: volterra_solve_perturbative
    status: partial
    divergence: only `prop:P10-volterra` is restated unconditionally here; every other landed
      P10-P15 theorem that takes the resolvent clauses as hypotheses still carries them, so the
      corollary's claim that all of them "now hold unconditionally" is true as mathematics but is
      not what the Lean says (`_formalization/deferrals.yaml#MATH-P10a-downstream-unconditional`).
tags:
  - landau-damping
  - volterra
  - resolvent
  - perturbative
  - majorant
---

# The P10 kernel, its exponential majorant, and `ass:P10a-resolvent` discharged (P10a Layers 2-3)

## Main definitions
- `kernP10` -- **`def:P10a-Kern`** / `eq:P10-Kern`: `K(t,k) = -t |k|^2 W(k) f0hat(kt)`.
- `kappaSplit` -- the majorant constant at a general split, `kappa(mu) = C_W C_f0/(e mu)`.
- `kappa0` -- **`eq:P10a-majorant`**'s constant `kappa_0 = 2 C_W C_f0/(e lambda_0)`, i.e. `kappaSplit` at `mu = lambda_0/2`.
- `perturbativeRes` -- **`eq:P10a-neumann`** at the P10 kernel: the Neumann series, mode by mode.
- `gammaRes` -- **`eq:P10a-CRgamma`**: the resolvent decay rate `gamma = lambda_0/2 - kappa_0`.

## Main theorems
- `kernP10_def`, `kappaSplit_def`, `kappa0_def`, `perturbativeRes_def`, `gammaRes_def`, `gammaRes_eq_sub` -- the unfolding lemmas.
- `norm_kernP10` -- the kernel's modulus at nonnegative time, `t |k|^2 norm of W(k) times norm of f0hat(kt)`.
- `kernP10_zero_mode` -- the kernel vanishes identically at the zero mode, which is what lets the measurability clause be stated without a side condition.
- `measurable_kernP10` -- every mode slice of the kernel is measurable, given measurability of `f0hat`.
- `kappaSplit_nonneg`, `kappa0_nonneg` -- the positivity lemmas of the two named constants.
- `norm_kernP10_le_split` -- **`lem:P10a-majorant`** at the general split `lambda_0 = mu + nu` of `rem:P10a-sharp-remark`.
- `kappaSplit_half` -- `kappa(lambda_0/2) = kappa_0`: the general split specializes to the source's constant.
- `norm_kernP10_le` -- **`eq:P10a-majorant`**, the source's own statement at the equal split.
- `split_le_quarter` -- **`rem:P10a-sharp-remark`**, the optimality half: `mu(lambda_0-mu) <= lambda_0^2/4`.
- `measurable_perturbativeRes` -- the measurability clause of `ass:P10a-resolvent`, at every mode including the zero mode.
- `resIdent_perturbativeRes` -- **`it:P10a-Rident`** = `ass:P10a-resolvent`(ii); uses **no** smallness hypothesis.
- `gammaRes_pos` -- **`eq:P10a-star`** implies `gamma > 0`, via the identity `4 e lambda_0 gamma = 2(e lambda_0^2 - 4 C_W C_f0)`.
- `resDecay_perturbativeRes` -- **`it:P10a-Rdecay`** = `ass:P10a-resolvent`(i), uniformly in the mode.
- `thm_P10a_existence` -- **`thm:P10a-existence`** in `ass:P10a-resolvent`'s own shape, with the explicit constants.
- `volterra_solve_perturbative` -- **`cor:P10a-closes-entry`**: `prop:P10-volterra` with its three resolvent hypotheses discharged.

## Mathematical role
This is where `ass:P10-resolvent` stops being a hypothesis. The two clauses are proved at the
kernel `def:P10a-Kern` by instantiating the abstract Neumann layer at
`beta = kappa_0 |k|^{-1}`, `alpha = (lambda_0/2)|k|`, and the decay rate comes out of
`alpha - beta >= (lambda_0/2 - kappa_0)|k| = gamma |k|`, using `|k|^{-1} <= |k|` for `|k| >= 1`.

Where each hypothesis is spent is worth keeping straight, because the source's prose does not:
`ass:P00-potential` and `ass:P10a-analytic` give the majorant; **smallness `eq:P10a-star` is spent
only on the sign of `gamma`** (`gammaRes_pos`), never on convergence -- the majorizing series is
the Taylor series of `beta e^{beta t}`, an entire function (`rem:P10a-where-small`).

## Downstream users
`Perturbative/Uniqueness.lean` (which needs `norm_kernP10_le` and `gammaRes_pos` for its
contraction hypothesis) and `Perturbative/Witness.lean` (nondegeneracy of the kernel).
`volterra_solve_perturbative` is the consumer-facing statement.

## Compatibility notes
**The source's one false justification line is not transcribed.** `lem:P10a-majorant`'s proof
writes "`gamma_W >= 1` implies `|k|^{1-gamma_W} <= |k|^{-1}`". That implication needs
`gamma_W >= 2`; at `gamma_W` in `[1,2)` it is false. The lemma's displayed conclusion is
nevertheless correct, because the next step of the source throws away a factor `|k|^{-1} <= 1`
anyway; the chain here bounds `|k|^{1-gamma_W} <= 1` from `1 <= |k|` and `1 - gamma_W <= 0`, with
the single surviving `|k|^{-1}` coming from the supremum bound `t e^{-mu|k|t} <= (e mu |k|)^{-1}`
and never from the potential.

**Parameter hygiene.** `lambda_0` and `C_f0` are properties of the fixed background `f^0` and are
unrelated to the bootstrap's time-dependent Gevrey radius `lam P` of `ass:P01-params`
(`rem:P10a-not-new`). No declaration in this file takes an `LDParameters d` argument, and that is
the mechanical guarantee against the conflation.

**No bridge to the Gaussian tree**: nothing here *uses* `Volterra.ModelKernelBound`,
`Volterra.eps0`, `rhoNeumann` or `volterraSolution_unique` (`rem:P10a-no-bridge`), and nothing
imports `Volterra/GaussianKernel.lean`, `Volterra/GaussianMain.lean` or
`Volterra/Uniqueness.lean`, even transitively. The guarantee is stated at the **use site** rather
than as an import-graph claim, because the latter would be false: `ModelKernelBound` and `eps0`
live in `Volterra/DensityDecayTransfer/Basic.lean`, which `Resolvent/Weights.lean` imports and
which this file therefore reaches through `Resolvent/Reduction` -- the import
`volterra_solve_perturbative` cannot do without. What rules out a quiet bridge is that the two
kernel hypotheses are provably incompatible: `ModelKernelBound` forces the kernel to vanish at
time zero, which the resolvent must not.

## Deferred tasks
The general Penrose-stable, `O(1)`-size equilibrium case is **not** covered -- only `eq:P10a-star`
is (`rem:P10a-scope-disclosed`,
`_formalization/deferrals.yaml#MATH-P10a-penrose-general`). Rewiring the remaining P10-P15
consumers to consume `thm_P10a_existence` directly is
`_formalization/deferrals.yaml#MATH-P10a-downstream-unconditional`.
