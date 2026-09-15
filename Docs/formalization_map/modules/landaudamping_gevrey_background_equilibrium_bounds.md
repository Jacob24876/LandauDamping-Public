---
module_path: LandauDamping/Gevrey/Background/Equilibrium/Bounds.lean
import_path: LandauDamping.Gevrey.Background.Equilibrium.Bounds
namespace: LandauDamping.Background
dependency_layer: Asymptotics
status: production
source: p07-energy-linear-background
alignment:
  - label: eq:P07-Theta-alpha
    declaration: thetaAlphaSq_le
    status: proved
    divergence: stated on the measure-theoretic layer, i.e. as a bound on the square, because the
      real quantity is zero when the integral diverges and a real-valued statement alone would be
      satisfied vacuously by a divergent profile; the finiteness the source asserts is carried as
      the hypothesis on the equilibrium quantity, which is `ass:P07-f0`(F0b) itself.
  - label: eq:P07-Theta-alpha
    declaration: ThetaAlpha_le
    status: proved
    divergence: the real-valued corollary of the previous row, which is the source's display on the
      nose, including the chain through the intermediate bound by the multi-index degree.
  - label: eq:P07-theta-unif
    declaration: thetaAlphaSq_le
    status: proved
    divergence: the same declaration also carries Step 3's uniformity display, since the passage
      from the running Gevrey radius to its ceiling is the only place the radius is used.
  - label: lem:P07-sufficient
    declaration: thetaZeroSq_le_of_pointwise_gevrey
    status: proved
    divergence: the per-multi-index engine of the lemma, on the measure-theoretic layer, from which
      both of the source's conclusions are read off; no sign hypothesis on the amplitude constant is
      needed, since only its square enters.
  - label: lem:P07-sufficient
    declaration: thetaZeroSq_ne_top_of_pointwise_gevrey
    status: proved
    divergence: the source's **first** conclusion, "then (F0b) holds", in the form that is usable --
      the weighted integral is not infinite, for every admissible multi-index -- which is literally
      the finiteness hypothesis of `thetaAlphaSq_le` and `ThetaAlpha_le` and is passed to them
      verbatim.
  - label: lem:P07-sufficient
    declaration: ThetaZero_le_of_pointwise_gevrey
    status: partial
    divergence: only the source's **second** conclusion, the quantitative bound
      `eq:P07-Theta0-bound`, which on its own does **not** express (F0b): `ThetaZero` is a square
      root of a `toReal`, hence `0` when every integral diverges, so the displayed inequality would
      then read `0 <= nonnegative` and be empty. The finiteness is the separate row above, and the
      two must be taken together to get the lemma. Within that scope the statement and the constant
      are the source's verbatim, except that integrability of the exponential decay is proved by
      comparison with an inverse-power weight rather than by the source's polar-coordinate
      computation -- which also covers dimension zero, where the polar route does not apply.
tags:
  - landau-damping
  - gevrey
  - equilibrium
  - minkowski
  - exp-beats-poly
  - non-vacuity
  - asymptotics
---

# P07 slice 4, second half -- the two Gevrey bounds on the equilibrium

`lem:P07-Phi`'s closing bound (`eq:P07-Theta-alpha`), Step 3's uniformity (`eq:P07-theta-unif`), and
the checkable sufficient condition `lem:P07-sufficient`.

## Main theorems

- `continuous_jbr_euclidean`, `continuous_gevreySobolevFactor`, `aestronglyMeasurable_gevreySobolevAmp`, `gevreySobolevAmp_nonneg` -- measurability and sign bookkeeping for the weighted amplitude.
- `lintegral_ofReal_sq_eq_eLpNorm_two_sq` -- the bridge between the measure-theoretic squares and the second `L` seminorm, which is what makes the triangle inequality available with constant one.
- `thetaZeroSq_eq_eLpNorm_sq`, `thetaAlphaSq_eq_eLpNorm_sq` -- the two Gevrey quantities as seminorms.
- `eLpNorm_gevreySobolevAmp_le_ThetaZero` -- each admissible multi-index contributes at most the equilibrium quantity.
- `sub_single_mem_multiIndexLeDeg` -- lowering a multi-index by a coordinate keeps it admissible.
- `gevreySobolevAmp_phi_le` -- the pointwise bound of `eq:P07-Phi-bound`, with the running Gevrey radius replaced by its ceiling.
- `thetaAlphaSq_le` -- **`eq:P07-Theta-alpha`** and **`eq:P07-theta-unif`**, on the measure-theoretic layer.
- `ThetaAlpha_le` -- the real-valued corollary, the source's display on the nose.
- `exists_const_exp_neg_mul_jbr_le_jbr_rpow`, `integrable_exp_neg_mul_jbr` -- integrability of the pointwise Gevrey decay, by comparison with an inverse-power weight.
- `thetaZeroSq_le_of_pointwise_gevrey` -- the per-multi-index engine of `lem:P07-sufficient`, on the measure-theoretic layer.
- `thetaZeroSq_ne_top_of_pointwise_gevrey` -- **`lem:P07-sufficient`, first conclusion**: `eq:P07-pointwise` implies `ass:P07-f0`(F0b). Stated in exactly the shape `thetaAlphaSq_le`'s finiteness hypothesis wants, so it discharges it verbatim.
- `ThetaZero_le_of_pointwise_gevrey` -- **`lem:P07-sufficient`, second conclusion**: the quantitative bound `eq:P07-Theta0-bound`.

## Mathematical role

`thetaAlphaSq_le` is **where the factor in the constant that depends on the dimension and the moment
order is created**, and the chain through the intermediate bound by the multi-index degree is
preserved, so the bound is uniform in the multi-index -- which is what `cor:P07-P09` needs to pull
the constant out of the sum.

`ThetaZero_le_of_pointwise_gevrey` is **the non-vacuity witness for `ass:P07-f0`(F0b)**: a checkable
pointwise hypothesis on the equilibrium yields a finite Gevrey quantity, so nothing downstream is
vacuous. Register entry `MATH-P07-F2` records why the assumption cannot instead be derived from
P00's.

## Downstream users

Callers of `Gevrey/Background/Estimate.lean` and `Estimate/Pairing.lean`, which take the
measure-theoretic bound as their hypothesis on the equilibrium.

## Compatibility notes

The triangle inequality is taken in the second `L` seminorm with respect to Lebesgue measure rather
than in a weighted space: the weight is folded into the amplitude, so the constant is one and no
weighted-measure construction is needed. Measurability is required only on the *dominating* side --
the seminorm is defined by a lower Lebesgue integral, so no hypothesis on the profile itself is
needed.

Integrability of the exponential decay is proved rather than assumed. The route is comparison with
an inverse-power weight, using the same exponential-beats-polynomial lemma the module already needs,
followed by Mathlib's integrability of that weight above the dimension. This holds in every
dimension including zero, which is why the source's polar-coordinate computation is not used.

## Deferred tasks

- Promotion (register entries `M-batch`, `PROM-P07-base`): five of the helpers mention no
  Landau-damping object and are promotion candidates on the same footing as
  `Gevrey/Background/Scalar.lean`; `sub_single_mem_multiIndexLeDeg` in particular belongs with the
  `MultiIndex` module when that batch is scheduled.
- **`MATH-P07-maxwellian`**: `ex:P07-maxwellian`, the concrete equilibrium witness, is not
  formalized -- so `eq:P07-pointwise` itself has no exhibited instance, and non-vacuity is
  *conditional on checkable data* rather than demonstrated on a named equilibrium.
- No `sorry`/`admit`/`axiom`.
