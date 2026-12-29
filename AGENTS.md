# AGENTS.md

Guidance for coding agents (and people) working on LeanBayesianStatistics.

## Scope

Bayesian inference, statistical decision theory, Bayesian computation and Bayesian
experimental design. Known mathematics only.

Spatial models belong to LeanSpatialStatistics and naming games to LeanSymbolEmergence.
This library depends on Mathlib only; do not add a dependency on them.

## Rules

- Use Mathlib's `posterior`, `bayesRisk`, `condDistrib`, `Kernel` and
  `multivariateGaussian`. Do not redefine what Mathlib has. `Finite.posterior` is the
  deliberate exception: it computes over any ordered field and is connected with
  Mathlib's by `Finite/ToKernel.lean`.
- A new result about the same object at two levels needs a theorem joining them.
- State the hypotheses: positive evidence, measurability, integrability, invertibility.
  Prefer an arbitrary gain to an inverse covariance.
- Keep apart: correctness of the posterior, convergence of a sampler, and correctness of
  the model. Counterexamples are first-class results.
- No `sorry`, `admit`, project `axiom` or `native_decide`.
- `lake build` must pass without errors or warnings, and `scripts/audit.sh` must pass.
- Import every new module in `LeanBayesianStatistics.lean`, and update the README and
  `docs/`. The implementation is the truth: documents follow it.
- Record the source of ported code in the file header and in `docs/PROVENANCE.md`.
