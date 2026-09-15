---
module_path: LandauDamping/Limit/SourceApproximation/PhysicalEnvelopes.lean
import_path: LandauDamping.Limit.SourceApproximation.PhysicalEnvelopes
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
tags:
  - source-approximation
  - physical-data
  - polynomial-envelope
---

# Polynomial envelopes for physical source data

## Main theorem

- `exists_monotone_envBound_physCompetitorFamily` — a physical Schwartz datum that is periodic in space admits one monotone sequence of constants controlling every coefficient moment at polynomial order `d + 2`, indexed by the moment degree.

## Mathematical role

The theorem packages qualitative Schwartz regularity into the `EnvBound` interface used by source
approximation. It constructs a cumulative Sobolev-energy sequence at order `2d + 3`, proves its
monotonicity, installs it as a `PhysicalInitialDatum`, and applies the datum's moment-shift estimate.
The extra Sobolev order yields the public envelope exponent `d + 2` without adding a quantitative
hypothesis to the physical source class.
