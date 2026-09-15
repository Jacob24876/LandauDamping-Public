---
module_path: LandauDamping/Gevrey/Nonlinear/Decomposition/FieldSum.lean
import_path: LandauDamping.Gevrey.Nonlinear.Decomposition.FieldSum
namespace: LandauDamping.Nonlinear
dependency_layer: Kinetic
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-Xi
    declaration: summable_symbolBOnLine_mul_norm_field
    status: partial
    divergence: the conclusion is `eq:P08-Xi` -- absolute summability of
      `l |-> B(t; l, tl) ||E_eps(t,l)||` with `B = sobolevGevreyWeight (sigma+1) lam s`, which is
      `Xi_eps(t) < infinity` -- over the FULL lattice rather than the source's punctured `l != 0`; more
      terms, so a strengthening on that axis. The narrowings are three. **First**, the source's two
      inputs are hypotheses rather than derived: `hE` is `ass:P08-W` in the shape Step 1 uses it
      (`||E(l)|| <= C_W ||rho(l)||`, which is the conclusion of
      `LandauDamping.Background.norm_fieldSymbol_le_mul_norm`) and `hrho` is the conclusion of
      `eq:P08-P04trace` written out; the row for the same label on
      `summable_symbolBOnLine_mul_norm_densityTrace` is the version with the second discharged.
      **Second**, `lam` is a single free real, so the source's step `lambda(t) <= lambda(0)` does not
      appear -- P08 is `LDParameters`-free by design (blueprint section 0.3), and the statement holds
      at whatever nonnegative `lam` is supplied. **Third and most important**, the tex asserts more
      than convergence: "its sum is bounded by `C(eps,T,W,lambda(0),sigma,s) E(t)`". **That
      quantitative half is NOT stated here.** Only `Summable` is, which is the display `eq:P08-Xi`
      itself; nothing in this repository bounds `Xi_eps(t)` by a `T`-uniform constant times `E(t)`.
      That is not a gap in `lem:P08-L2` -- the four memberships spend only the finiteness -- but the
      row must not be read as covering the bound.
  - label: eq:P08-Xi
    declaration: summable_symbolBOnLine_mul_norm_densityTrace
    status: partial
    divergence: the same conclusion as the row above, with `eq:P08-P04trace` **discharged** rather
      than assumed: the polynomial-times-Gaussian density bound is obtained from
      `FieldTrace.densityTrace_bound` at the packet's own `densityTrace eps a t`, so the blueprint's
      citation of that lemma is resolved here rather than asserted. `q : N` and `d < 2q` are
      `densityTrace_bound`'s own hypotheses and the Gaussian rate `c > 0` and constant `C_{eps,q,T}`
      are the ones it produces; none of the three appears in the conclusion. NARROWER THAN THE SOURCE
      in the same three ways as the row above, and in one more: the tex continues
      `||f_eps(t)||_{L^2} <= ||B f_eps(t)||_{L^2} <= E(t)`, and **that chain is not taken** -- the
      profile norm stands as `FieldTrace.mixedL2Norm a` with its finiteness carried as the hypothesis
      `FieldTrace.MixedCoeffL2 a`, which is the only part of it Step 1 spends. `ass:P08-W` is still
      the hypothesis `hE` and is not discharged.
tags:
  - landau-damping
  - gevrey
  - lattice-summability
  - gaussian
  - density-trace
  - field-weight
  - eps-dependent-constant
  - promotion-candidate
  - kinetic
---

# P08 slice 10, item 68 Step 1 -- `eq:P08-Xi`, the field weight is absolutely summable

Step 1 of the proof of `lem:P08-L2` (tex 1876-1907):

```
Xi_eps(t) := sum_{l != 0} e^{lambda(t) <Z>^s} <Z>^{sigma+1} |E_eps(t,l)|  <  infinity ,
Z = (l, tl) .
```

`eq:P08-Xi` is the only quantitative input the rest of `lem:P08-L2` needs, and it is where the
`eps`-dependence that `rem:P08-eps-dep` licenses is created: the series converges because the
**Gaussian** `e^{-c eps^2 |l|^2}` of `eq:P08-P04trace` beats `e^{lambda(0) <t>^s <l>^s}` times any
power of `<l>`, and that rate degenerates as `eps -> 0`.

## Main theorems

- `summable_gevrey_gaussian_lattice` -- `sum_{l in Z^d} e^{a <l>^s} <l>^p e^{-b |l|^2} < infinity`
  for `a >= 0`, `s <= 1`, any real `p`, `b > 0`. The analytic content of "since `s < 1 < 2` the
  Gaussian dominates the Gevrey factor times any power".
- `summable_symbolBOnLine_mul_norm_field` -- **`eq:P08-Xi`**, from `ass:P08-W` and the
  `eq:P08-P04trace` bound as hypotheses.
- `summable_symbolBOnLine_mul_norm_densityTrace` -- **`eq:P08-Xi`** with `eq:P08-P04trace`
  discharged from `FieldTrace.densityTrace_bound`.

## Mathematical role

Three inequalities, all the tex's:

1. `<Z> <= <l><t>`, already in `AnalysisBase` as
   `CylinderFourier.mixedBracket_onLine_le_latticeBracket_mul`, so the tex's
   `<Z>^2 = 1 + |l|^2 <t>^2 <= <l>^2 <t>^2` is not re-derived.
2. `ass:P08-W` as `|E_eps(t,l)| <= C_W |rho_eps(t,l)|`.
3. `eq:P08-P04trace`, i.e. `FieldTrace.densityTrace_bound`, whose Gaussian rate is `c eps^2`.

Only `s <= 1` is used, not `s < 1`: the Gaussian exponent is `2`, so any subquadratic Gevrey
exponent is beaten and the borderline `s = 1` is already fine. The polynomial factor
`(1+|l|)^{-q}` of `eq:P08-P04trace` is **discarded**, which is why no lower bound on `sigma` and
no `l != 0` appears.

### Why `lem:P07-field-l1` is not used

The blueprint's dependency list for item 68 names `field_l1_le`. It is neither needed nor imported.
`field_l1_le` proves `sum_l ||E(l)|| < infinity` through the weighted `l^1 subset l^2` embedding at
exponent `sigma`, which costs `d/2 < sigma`. Step 1 needs the `<Z>^{sigma+1}`-weighted sum, and the
Gaussian alone suffices for it. This is a deviation from the blueprint's `deps:` list, not from any
statement.

## Downstream users

`Gevrey/Nonlinear/Decomposition/L2.lean` -- `Xi_eps(t) < infinity` is the hypothesis `hXi` of
`BLw_memL2` and `B_field_mul_memL2`. There is no other consumer.

## Compatibility notes

The `l`-sums run over all of `Z^d`, matching `Nonlinear/Interface.lean` and
`Nonlinear/Trilinear.lean` (`LBL-P07-F4`). At the packet's own field the two sums agree because
`eq:P08-rhoE` sets `E_eps(t,0) = 0`.

`Real.sqrt (1 + t^2)` is written out rather than spelled `LandauDamping.jbr t`, to avoid the
`||t|| = |t|` conversion inside every `rpow` step; the two are equal by `sq_abs`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
  `#print axioms LandauDamping.Nonlinear.summable_symbolBOnLine_mul_norm_densityTrace` is in
  `Meta/AxiomsAudit.lean` and transitively covers `summable_gevrey_gaussian_lattice` and
  `summable_symbolBOnLine_mul_norm_field`.
- <a id="MATH-P08-Xi-quantitative"></a>**`MATH-P08-Xi-quantitative` -- the quantitative half of
  Step 1 is not formalized.** The tex says `Xi_eps(t)` is bounded by
  `C(eps,T,W,lambda(0),sigma,s) E(t)`; only `Summable` is proved. No consumer needs the bound
  (`lem:P08-L2` spends the finiteness alone -- both `BLw_memL2` and `B_field_mul_memL2` carry
  `sum' l, B(t;l,tl) ||E l||` literally on their right-hand sides, so finiteness is all they use),
  and stating it would require the `T`-uniform monotonicity `<t> <= <T>` threaded through the Gevrey
  constant `a = lam * <T>^s`.
- **`summable_gevrey_gaussian_lattice` is general-purpose and belongs beside
  `FieldTrace.poly_gaussian_lattice_summable`** (`Base/FieldTrace/FieldBound/LatticeSummability.lean`),
  whose completed-square proof it copies with the single extra step `<l>^s <= <l> <= 1 + |l|`. It
  mentions no Landau-damping object. It is here because item 68 is its only consumer and that
  `Base/` file is written to a promotion standard; it travels with that file's promotion batch.
  Register entry owed: an `evidence` line on the promotion batch that carries
  `poly_gaussian_lattice_summable`.
- `ass:P08-W` is a hypothesis on both declarations and is discharged nowhere in this module.
