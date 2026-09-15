---
module_path: LandauDamping/Book/PublicAssembly/LiteralEquilibrium.lean
import_path: LandauDamping.Book.PublicAssembly.LiteralEquilibrium
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - public-assembly
  - physical-datum
  - equilibrium
---

# Literal equilibrium public capstone

## Main definitions

None.

## Main theorems

- `thm_MV_public_global_physical_literalEquilibrium` — the physical-datum capstone specialized to the source-normalized dilated equilibrium, with the initial equilibrium summand written as the literal Schwartz function.

## Mathematical role

This is the remaining literal-equilibrium companion required by completion item 52. The other
three named physical wrappers already expose their Schwartz equilibrium literally. This theorem
uses the established dilation reconstruction identity and leaves every other clause unchanged.

## Downstream users

The final independent-statement extraction.

## Deferred tasks

None.
