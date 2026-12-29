# LeanBayesianStatistics

Bayesian statistics in Lean 4, on top of Mathlib only.

The library treats Bayesian inference at three levels and proves that they agree
where they overlap:

- **Finite** state spaces over any ordered field, with explicit formulas. Over `ℚ`
  they can be computed exactly.
- **General** measurable spaces, with Mathlib's `ProbabilityTheory.posterior`.
- **Gaussian** vectors, with closed forms that need no invertible covariance.

| Folder | Namespace | Content |
| --- | --- | --- |
| `Finite/` | `BayesianStatistics.Finite` | posterior and evidence, sequential and batch updating, conditional independence, provenance and fusion of evidence, Brier score, hidden Markov filtering and smoothing |
| `Computation/` | `BayesianStatistics.Finite` | finite Markov chains, convergence in total variation, Metropolis–Hastings, Gibbs sampling, perturbation bounds, hard constraints |
| `General/` | `BayesianStatistics.General` | statistical experiments and identifiability, Bayes' formula at atoms, filtering with kernels, Bayes estimation under squared error, conditional laws of `g(Y) + R` |
| `Gaussian/` | `BayesianStatistics.Gaussian` | covariance matrices, conditioning, zeros of the precision matrix, the linear Gaussian model |
| `Counterexamples/` | `BayesianStatistics.Counterexamples` | counting evidence twice, shared sources, wrong models, chains that do not converge |

## Main theorems

- `Finite.updateAll_eq_posterior_prod`, `Finite.updateAll_perm`: updating one
  observation at a time equals updating on all of them, in any order.
- `Finite.fusion_div_common`: how to combine two posteriors that share evidence.
- `Finite.bayesPredictor_optimal`: the Bayesian predictor minimizes the expected Brier
  score.
- `Finite.smoothing`: forward–backward smoothing is marginalization over trajectories.
- `Finite.tendsto_tvDist_mhKernel_posterior`: Metropolis–Hastings converges to the
  posterior without knowing the evidence.
- `General.bayesRisk_eq_of_mutual_postprocess`: experiments that simulate each other
  have the same Bayes risk.
- `General.filterStep_ae_posterior`: the jointly measurable filter update is Bayesian
  inversion for every history.
- `General.squaredRisk_decomposition`, `General.information_gain_identity`: exact excess
  risk, and the exact value of additional information, under squared error.
- `Gaussian.IsGain.condDistrib_eq`: the conditional law of a Gaussian vector given
  another, also with singular covariances.
- `Gaussian.condIndepFun_iff_precision_eq_zero`: conditional independence is a zero
  block of the precision matrix.

Theorems that join the levels:

- `Finite.posterior_real_singleton`, `Finite.filterStep_real_singleton`: the finite
  posterior and filter step are the general ones on a finite state space.
- `Gaussian.posterior_linearObservation`: for the prior `N(m, S)` and the observation
  `N(A θ, R)`, Mathlib's `posterior` is `N(m + G (y − A m), S − G A S)`. This is Bayesian
  linear regression and the Kalman update.

## Use

The library needs Lean and Mathlib v4.35.0.

```toml
[[require]]
name = "lean-bayesian-statistics"
git = "https://github.com/yuiseki/LeanBayesianStatistics"
rev = "main"
```

```lean
import LeanBayesianStatistics
```

A single part can be imported alone, for example
`import LeanBayesianStatistics.Finite.Posterior`. See
`LeanBayesianStatistics/Examples.lean` for short uses of each part.

## Checks

```sh
lake exe cache get
lake build
scripts/audit.sh
```

`lake build` also checks that every declaration of the library depends only on Lean's
three standard axioms (`LeanBayesianStatistics/Axioms.lean`).

## Documents

- [docs/PROVENANCE.md](docs/PROVENANCE.md): where each file comes from and what changed.
- [docs/LIMITATIONS.md](docs/LIMITATIONS.md): what is not covered.
- [docs/ROADMAP.md](docs/ROADMAP.md): what may come next.

The mathematics is classical; the contribution is the formalization and its organization.

## License

Apache License 2.0
