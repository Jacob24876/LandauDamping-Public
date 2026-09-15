---
module_path: LandauDamping/Limit/RegLicence/Cancel.lean
import_path: LandauDamping.Limit.RegLicence.Cancel
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - cancellation
  - regularized-field
  - finite-support
---

# Arbitrary-order regularized cancellation licence

## Main definitions
- `orderShiftConst` — a Peetre shift constant for the arbitrary Sobolev order.
- `orderPairConst` — a finite-support pairing majorant constant.

## Main theorems
- `cancelLicense_reg_order_of_bound` — a mixed field/data cancellation licence at arbitrary nonnegative order, from finite regularized field support and a pointwise datum bound.
- `cancelLicense_reg_order` — the commissioned same-datum corollary.

## Mathematical role
Upgrades the landed order-zero regularized cancellation licence to arbitrary nonnegative Sobolev order.

## Downstream users
The regularized pair licence and the top-order linear cancellation.

## Compatibility notes
The stronger mixed theorem separates the coefficient datum generating the finite-support field from the datum entering the cancellation pairing.

## Deferred tasks
None.

## Main order-shift declarations

- `orderShiftConst_pos`, `shifted_mixedBracket_rpow_le`, `mixedBracket_rpow_mul_sepsSymbol_le_decay`, `orderPairConst_nonneg`, `norm_order_shearPairingIntegrand_le`, `measurable_order_shearPairingIntegrand`, `integrable_order_shearPairingIntegrand`, `norm_order_shearPairing_le`, `orderCommTerm`, `norm_orderCommTerm_le`, `measurable_orderCommTerm`, `integrable_orderCommTerm`, `norm_integral_orderCommTerm_le`, `reverseShiftConst`, `mixedBracket_le_reverseShiftConst_mul`, `cancelLicense_reg_order_of_l2` — order-shift and integrability machinery constructing the regularized cancellation licence.
