---
module_path: LandauDamping/Limit/Existence/Barrier/Energy.lean
import_path: LandauDamping.Limit.Existence.Barrier.Energy
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: lem:P00-L2
    declaration: re_coeffPairing_regQuad_eq_zero
    status: partial
    divergence: "The source's `lem:P00-L2` assumes only `f_eps(t) in X_*`, whereas the Lean form
      additionally assumes that `W-hat` is conjugate-symmetric (`W (-k) = conj (W k)`) and that the
      datum is conjugate-symmetric. Those two are the realness of the field, which the source
      asserts in passing (`F` real-valued, since `W` and `rho_eps` give a real field) and which
      `ass:P00-potential` as landed in this repository does not supply -- register entry
      `MATH-P08-Wreal`, of which this is the third live consumer. The blueprint's printed divergence
      for this item additionally listed EIGHT ANALYTIC LICENCES (summability and integrability of
      the shear pairing and of the commutator) that the source discharges by an integration by parts
      this carrier does not have; those are DISCHARGED here (`cancelLicense_reg`) rather than
      assumed, from `0 < eps`, a pointwise bound on the datum and fibre continuity of the datum, and
      are therefore not part of this declaration's divergence. The licence-carrying shape the
      blueprint approved is landed alongside as
      `re_coeffPairing_regQuad_eq_zero_of_license`. One further point is disclosed here, and it is
      not a weakening. The identity is stated on the coefficient carrier for `Limit.coeffPairing`
      (a `tsum` of Bochner integrals) rather than as an `L^2(T^d x R^d)` inner product, exactly as
      items 5-6 are; and the two `0 < eps`-only structures the discharge uses -- `Pi_eps`'s finite
      mode support and the Gaussian symbol `sigma_eps` -- are properties of the REGULARIZED
      equation `eq:reg-profile`, which is the only equation `lem:P00-L2` is about."
  - label: lem:P00-L2
    declaration: re_coeffPairing_regQuad_eq_zero_of_license
    status: partial
    divergence: "The source's `lem:P00-L2` assumes only `f_eps(t) in X_*`, whereas the Lean form
      additionally assumes that `W-hat` is conjugate-symmetric (`W (-k) = conj (W k)`), that the
      datum is conjugate-symmetric, and eight analytic licences (summability and integrability of
      the shear pairing and of the commutator) that the source discharges by an integration by parts
      this carrier does not have. This is the blueprint's printed divergence for item 7, verbatim;
      the licences are bundled as `Limit.CancelLicense 0 t (fieldCoeff eps W c t) (Seps eps c)`.
      `re_coeffPairing_regQuad_eq_zero` is the same identity with the licence clause removed."
tags:
  - landau-damping
  - p20
  - barrier
  - energy-identity
  - cancellation
  - conjugate-symmetry
  - gaussian-regularizer
---

# `LandauDamping/Limit/Existence/Barrier/Energy.lean`

P20 barrier, item 7: **the exact skew-cancellation, `eq:P00-L2-identity`'s quadratic half.**

`lem:P00-L2` says that the quadratic term of `eq:reg-profile` contributes **exactly nothing** to
`d/dt ||f_eps||^2_{L^2}`:

    Re < f_eps , S_eps(F_eps[f_eps] . D_t S_eps f_eps) > = 0 .

This is the classical skew-cancellation of a quadratic Vlasov-type nonlinearity, and it is the
identity that makes the whole barrier argument close. It is the packet's flagged risk **R1**.

## Main definitions

- `sepsGain` — the constant of the Gaussian gain at order `2n`, `mu(n)/eps^{2n}` with
  `mu(n) = n^n e^{-n}` the maximum of `w |-> w^n e^{-w}`. Never evaluated.
- `fieldRowMass` — the `l`-row mass of the regularized field, `sum_j ||F_eps[c](t,l)_j||`. Supported
  on `Limit.regModes`, hence summable with **no** hypothesis on the datum, the potential or the
  time.
- `quadPairConst` — the constant of the pairing majorant, `S^2 (1+|t|) sepsGain eps (d+2)`: one
  factor per copy of the datum, one for the streaming symbol's `t`-dependence, one for the Gaussian.

## Main theorems

- `re_coeffPairing_regQuad_eq_zero` — **item 7 / `lem:P00-L2`**, with the licences discharged:
  `Re <c, S_eps(F_eps[c] . D_t S_eps c)> = 0` for every `0 < eps`, every real `t`, and every
  coefficient field that is conjugate-symmetric, pointwise bounded and fibrewise continuous.
- `re_coeffPairing_regQuad_eq_zero_of_license` — the same identity in the shape the blueprint
  approved, under `Limit.CancelLicense 0 t (fieldCoeff eps W c t) (Seps eps c)`.
- `cancelLicense_reg` — **the module's main technical output**: the eight analytic licences hold at
  the regularized field, for every `0 < eps` and every pointwise-bounded datum with continuous
  fibres.
- `bracket_pow_mul_sepsSymbol_le` — the Gaussian symbol beats every **even** power of the mixed
  bracket, `<k,eta>^{2n} sigma_eps(k,eta) <= mu(n)/eps^{2n}`.
- `bracket_mul_sepsSymbol_le_rpow_neg` — the form the licences consume:
  `<k,eta> sigma_eps(k,eta) <= C(d,eps) <k,eta>^{-2(d+1)}`. The bracket `D_t` spends is paid, and
  `2(d+1)` orders of decay are left over.
- `sepsGain_nonneg`, `quadPairConst_nonneg`, `fieldRowMass_nonneg` — the positivity lemmas of the
  three named constants.
- `commCoeff_order_zero` — at order `0` the commutator field vanishes identically, because every
  term carries `<k,eta>^0 - <k-l,eta-tl>^0 = 0`. **This is why `eq:P15a-exact-cancel` degenerates
  to `eq:P00-L2-identity`.**
- `sobolevMulCoeff_zero` — at order `0` the Sobolev rescaling is the identity.
- `continuous_sepsSymbol_fibre`, `continuous_Seps_fibre` — `S_eps` preserves fibre continuity.
- `fieldRowMass_eq_zero_of_not_mem_regModes`, `summable_fieldRowMass` — the row mass vanishes off
  `Pi_eps`'s finite support and is therefore summable unconditionally.
- `norm_shearPairingIntegrand_le` — **the pointwise majorant the whole module runs on**:
  `||integrand(k,l,eta)|| <= Lambda(l) . C(d,eps,t,S) . <k,eta>^{-2(d+1)}`.
- `shearPairingIntegrand_eq_zero_of_not_mem_regModes` — the `l`-side of every licence.
- `measurable_shearPairingIntegrand_reg` — `hmeas`, from fibre continuity plus the landed
  `Limit.measurable_dtSymbol_fibre`.
- `integrable_shearPairingIntegrand_reg` — fibre integrability of one `(k,l)`-integrand.
- `norm_shearPairing_reg_le` — the `(k,l)`-term of the pairing, majorized in a product-separated
  form, which is what `habs`'s product lattice needs.

## Mathematical role

The source proves `lem:P00-L2` by integrating `F_eps[f] . D_t |S_eps f|^2` by parts against the
divergence-free identity `D_t . F_eps[f] = 0` (`eq:P00-divfree`), with no boundary term by
periodicity in `z` and decay in `v`.

**On this carrier the identity was already proved, and it was proved for a different packet.** The
blueprint's §7.1 prediction — that `Limit.re_inner_sobolev_shear_eq_re_inner_comm` (P15a Layer B,
`eq:P15a-exact-cancel`) specializes to `lem:P00-L2` at `q = 0`, and that nobody had noticed —
**is confirmed, verbatim and in every particular.** That theorem says

    Re <grad^q g , grad^q (Phi . D_t g)> = Re <grad^q g , C[g]> ,

with `C[g] = Limit.commCoeff q t E g` carrying the factor `<k,eta>^q - <k-l, eta-tl>^q`; at `q = 0`
that factor is `1 - 1 = 0`, so `commCoeff 0 = 0` unconditionally and the right-hand side is `Re 0`.
The only algebra between the two statements is item 5's `Limit.coeffPairing_Seps_symm`, which moves
`Limit.regQuad`'s **outer** `S_eps` across the pairing so that the object paired with its own
streaming shear is `S_eps c` on both sides. The instantiation is at `E := F_eps[c](t)`,
`g := S_eps c`, `q := 0`, exactly as the blueprint printed.

Underneath, the cancellation is *not* the source's integration by parts — this carrier has none
(`Limit/CauchyRepair/Cancellation.lean:13-18`) — but the equivalent Fourier-side symmetrization
along the involution `Theta(k,l) = (k-l, -l)`, whose three ingredients are the shear invariance of
the streaming symbol (`Nonlinear.dtSymbol_shift`, which **is** `eq:P00-divfree` in Fourier
variables), the anti-selfadjointness `conj(p_j) = -p_j` (`Limit.conj_dtSymbol`), and the realness of
the field (`Limit.fieldCoeff_conj`, item 6).

## The eight licences: what came free, and what needed real work

A Fourier-side symmetrization rearranges a `tsum` of Bochner integrals, and Mathlib's `tsum` is `0`
on the divergent branch, so each rearrangement needs an explicit licence. Those are
`Limit.CancelLicense`'s fields, and `MATH-P15a-uniqueness-assembly` residual (a) prices deriving
them from *unregularized* size data at 400–600 lines and refuses to do it there.

- `h1` (top-order `tsum` split) — `Pi_eps`'s finite mode support. **Predicted, and correct.**
- `h2` (commutator `tsum` split) — **free at `q = 0`**: every term carries the vanishing factor.
  Not predicted; cheaper than predicted.
- `hmeas` — fibre continuity of the datum and of `sigma_eps`, plus the landed
  `Limit.measurable_dtSymbol_fibre`. Not predicted; genuinely new (about twenty lines), and the one
  licence that is about the datum rather than about the regularizer.
- `hint` (`l`-summed row in `L^1`) — finite support in `l`, then the Gaussian majorant per fibre.
  **Predicted, and correct.**
- `habs` (absolute convergence over the product lattice) — finite support in `l` **and** the
  Gaussian's decay in `k`. **Predicted from item 1's bridge at `q0 > d`; that route does not close
  — see below.**
- `hIA` — finite support in `l`, then integrability per fibre. Not predicted; cheap.
- `hIC`, `hSC` — **free at `q = 0`**. Not predicted; free.
- `hcommmeas`, a ninth field the cancellation does not consume — **free at `q = 0`**.

**The one prediction that did not hold, and what replaced it.** The blueprint expected the
`k`-summability and `eta`-integrability to come from item 1's envelope-to-`L^2` bridge
(`Limit.envBound_mixedCoeffL2`) at `q0 > d`. That route does **not** close: the streaming symbol
contributes a factor `||eta - t.k||`, so the integrand carries one power of the bracket **more**
than the envelope's order pays for, and spending the envelope on it would need `q0 > 2d + 1`.
What closes instead is the **Gaussian regularizer itself**. The landed
`Limit.bracket_mul_sepsSymbol_le` already knows that `sigma_eps(k,eta) = e^{-eps^2 <k,eta>^2}` pays
for **one** power of the bracket at the price `eps^{-1}`; `bracket_pow_mul_sepsSymbol_le` extends
that to every even power, and `bracket_mul_sepsSymbol_le_rpow_neg` is the consequence

    <k,eta> . sigma_eps(k,eta) <= C(d,eps) . <k,eta>^{-2(d+1)} ,

whose left-over decay is consumed by `Limit.integrable_mixedBracket_rpow_neg` and
`Limit.summable_integral_mixedBracket_rpow_neg` — item 1's own convergence machinery, at the
**fixed** order `d + 1`, which clears their threshold `d < q0` with no hypothesis at all.

**Consequence, and it is a real one for the packet's shape: item 7 carries no `q0` threshold.**
`MATH-P20-barrier-q0-threshold`'s `q0 > d` binds items 1 and 8; it does **not** bind the `L^2`
identity, which needs only that the datum be pointwise bounded.

## Downstream users

Blueprint items 8–11 — the energy derivative, the two Grönwalls (`eq:P00-L2-growth`,
`eq:P00-Y-ode`), the continuous induction (`eq:P00-continuation`) and the barrier headline. Nothing
else yet. Those consume `re_coeffPairing_regQuad_eq_zero`, not the licence-carrying variant: a
barrier argument has no independent handle on a `tsum`'s convergence, which is precisely why the
licences had to be discharged rather than threaded.

## Compatibility notes

- **`hbdd` is deliberately weaker than an envelope.** The pointwise bound is stated as
  `forall k eta, ||c k eta|| <= S`, not as `Limit.EnvBound q0 S c`, because that is what the proof
  uses; `Limit.EnvBound.norm_le` supplies it in one step at any `0 <= q0`, with **no** relation
  between `q0` and `d`. Stating it at `EnvBound` would have silently imported item 1's threshold
  into an identity that does not need it.
- **`hcont` is GATE C(C-i)'s first added slot** on the barrier's quantified `w`
  (`Limit/Existence/Continuation.lean`), so it is free at every downstream call site. The blueprint's
  §5 argued for (C-i) on the grounds that both call sites supply it; this module is the first
  consumer that actually needs it.
- **`0 < eps` is essential and is not bookkeeping.** Both discharge mechanisms die at `eps = 0`:
  `Pi_eps`'s support is no longer finite and the Gaussian gain no longer exists. That is exactly the
  difference between this setting and the one `MATH-P15a-uniqueness-assembly` refused, and the
  unregularized side of that entry is untouched by this module.
- **No decay hypothesis on `W-hat`.** The mode sum is finite because of the regularizer's `Pi_eps`
  cut-off, not because of the potential's decay, so `ass:P00-potential`'s
  `||W k|| <= C_W |k|^{-(1+gamma)}` appears nowhere here. The only hypothesis on `W` is the
  conjugate symmetry.
- **Two-sided in time, and unrestricted.** Every statement holds for every real `t` with no sign
  condition and no horizon; the identity is exact, so nothing degenerates at large `|t|`. The
  `t`-dependence enters only the majorant constant, through the factor `1 + |t|` that
  `Limit.norm_dtSymbol_le` carries (that lemma's own disclosed departure from the source, harmless
  here because item 7 is an identity rather than a bound).
- **`Limit.CancelLicense` has nine fields, and the cancellation consumes eight.** `hcommmeas` is not
  an argument of `Limit.re_inner_sobolev_shear_eq_re_inner_comm`; it is carried by the bundle for
  other consumers. It is discharged here too (it is free at order `0`), so nothing is left
  implicit, but the blueprint's "eight licences" count is the right one for this identity.
- Line count: 717, of which roughly half is documentation. Above the ~300-line target and below the
  ~800 hard cap; the natural seam would put the Gaussian-gain layer
  (`sepsGain` … `bracket_mul_sepsSymbol_le_rpow_neg`) in its own module, and the packet's scope for
  this invocation fixed a single new file.

## Deferred tasks

- **The Gaussian-gain layer is a clean seam that was not split — `HYG-P20-energy-file-split`.**
  This module is 717 lines against a ~300-line house target, and its first four declarations
  (`sepsGain` … `bracket_mul_sepsSymbol_le_rpow_neg`) are about the symbol `sigma_eps` and nothing
  else; they are the natural companion of `Limit.bracket_mul_sepsSymbol_le` in
  `Existence/Envelope.lean`, which is their `n = 1` case. The split was not made because this
  invocation's writable surface was fixed at one new module, its page and `All.lean`'s import
  block, and because the same declarations are a promotion candidate — splitting them into a
  LandauDamping-local module first would create a file the promotion then empties. The register
  entry records both, and asks that the split ride along with whichever of the two happens first.
- **`bracket_pow_mul_sepsSymbol_le` is a promotion candidate.** "A Gaussian symbol beats every even
  power of the bracket" carries no Landau-damping content; it belongs with
  `PROM-P20-barrier-atoms`'s other atoms, and its only dependency,
  `GaussianSymbol.pow_mul_exp_neg_le`, is already a `Base/` scalar lemma. Not moved here, because
  the entry's batch is not being executed in this invocation.
- **The background half of `eq:P00-L2-identity` is not in this module.** `lem:P00-L2` is a statement
  about the whole right-hand side of `eq:reg-profile`; what is formalized here is the quadratic
  term's contribution. The background term `-F_eps[c] . grad_v f^0` contributes
  `Re <c, -regBg ...>`, which is *not* zero and is bounded rather than cancelled — that is blueprint
  item 9's business (`eq:P00-L2-growth`), and the two `alignment:` rows above are both `partial`
  partly for that reason.
