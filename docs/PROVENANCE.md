# Provenance

The first version collects the Bayesian parts of three libraries by the same author, all
under Apache 2.0. The files were copied and adapted; the originals are unchanged and are
not dependencies. Later changes in the originals are not followed automatically.

| Source | Commit |
| --- | --- |
| [LeanSymbolEmergence](https://github.com/yuiseki/LeanSymbolEmergence) | `45ff887` |
| [LeanStateEstimation](https://github.com/yuiseki/LeanStateEstimation) | `bd28e58` |
| [LeanSpatialStatistics](https://github.com/yuiseki/LeanSpatialStatistics) | `7ea75e8` |

## Files

| File | Source |
| --- | --- |
| `Computation/Aperiodic.lean` | LeanSymbolEmergence/Markov/Aperiodic.lean |
| `Computation/Convergence.lean` | LeanSymbolEmergence/Markov/Convergence.lean |
| `Computation/Gibbs.lean` | LeanSymbolEmergence/Markov/Fiber.lean |
| `Computation/MarkovChain.lean` | LeanSymbolEmergence/Markov/Basic.lean |
| `Computation/MetropolisHastings.lean` | LeanSymbolEmergence/Markov/MetropolisHastings.lean |
| `Computation/Perturbation.lean` | LeanSymbolEmergence/Markov/Perturbation.lean |
| `Computation/Posterior.lean` | new |
| `Computation/ProposeAccept.lean` | LeanSymbolEmergence/Markov/ProposeAccept.lean |
| `Computation/Support.lean` | LeanSymbolEmergence/Markov/Support.lean |
| `Counterexamples/DoubleCounting.lean` | LeanSymbolEmergence/Counterexamples/DoubleCounting.lean |
| `Counterexamples/Limits.lean` | LeanSymbolEmergence/Counterexamples/Limits.lean |
| `Counterexamples/Provenance.lean` | LeanSymbolEmergence/Counterexamples/Provenance.lean |
| `Finite/ConditionalIndependence.lean` | LeanSymbolEmergence/Bayesian/ConditionalIndependence.lean |
| `Finite/Evidence.lean` | LeanSymbolEmergence/Bayesian/Evidence.lean |
| `Finite/Filter.lean` | LeanSymbolEmergence/Temporal/Filter.lean |
| `Finite/Normalize.lean` | LeanSymbolEmergence/Foundations/Normalize.lean |
| `Finite/Posterior.lean` | LeanSymbolEmergence/Bayesian/Posterior.lean and Markov/Support.lean |
| `Finite/Predictive.lean` | LeanSymbolEmergence/Bayesian/Predictive.lean |
| `Finite/Provenance.lean` | LeanSymbolEmergence/Bayesian/Provenance.lean |
| `Finite/ToKernel.lean` | new |
| `Finite/Trajectory.lean` | LeanSymbolEmergence/Temporal/Trajectory.lean |
| `Gaussian/Conditioning.lean` | LeanSpatialStatistics/RandomField/Conditional.lean and ConditionalLaw.lean |
| `Gaussian/Covariance.lean` | LeanSpatialStatistics/RandomField/Conditional.lean, ConditionalLaw.lean and Kriging/Projection.lean |
| `Gaussian/LinearModel.lean` | new |
| `Gaussian/Precision.lean` | LeanSpatialStatistics/RandomField/Markov.lean |
| `General/Experiment.lean` | LeanStateEstimation/Identifiability.lean and its Goal.lean |
| `General/Filtering.lean` | LeanStateEstimation/Filtering.lean and its Goal.lean |
| `General/Posterior.lean` | LeanStateEstimation/Bayesian.lean and its Goal.lean |
| `General/SquaredError.lean` | LeanStateEstimation/Optimality.lean and its Goal.lean |
| `General/Translation.lean` | LeanSpatialStatistics/RandomField/ConditionalLaw.lean and Markov.lean |

## New in this library

`Bandit/`, `Design/`, `Counterexamples/Design.lean`, `Counterexamples/Thompson.lean`,
`Counterexamples/Greedy.lean`, `Counterexamples/Batch.lean`,
`Finite/Belief.lean`, `Finite/Pinsker.lean`, `General/Conjugate.lean`, `General/Gibbs.lean`,
`General/Ergodic.lean`, `Gaussian/Shrinkage.lean` and `Gaussian/GibbsSampler.lean` were
written here. The results are classical: Shannon's
inequalities, Lindley's information of an experiment (1956), the greedy bounds of Nemhauser,
Wolsey and Fisher (1978), the value of information of Raiffa and Schlaifer (1961), the
regret bound of Russo and Van Roy (2016), UCB1 of Auer, Cesa-Bianchi and Fischer (2002),
the additive cost of delay (Joulani, György and Szepesvári, 2013), restarts for changing bandits
(Besbes, Gur and Zeevi, 2014), the
bandit lower bound of Auer, Cesa-Bianchi, Freund and Schapire (2002), and Harris' theorem in the proof of Hairer and
Mattingly (2011).

## Changes

From LeanSymbolEmergence (written for Mathlib v4.34.0, built here with v4.35.0):

- The namespace is `BayesianStatistics.Finite`. Statements and proofs are unchanged
  unless listed here.
- `Finite/Filter.lean` and `Computation/ProposeAccept.lean` no longer depend on the
  two-agent naming game. `exchangeKernel_eq_proposeAccept` and
  `tendsto_tvDist_filter_exchange` stay in the original.
- `filterStep_two_agents` is called `filterStep_two_observations`.
- The lemmas on zero evidence moved from the Markov chain file on supports to
  `Finite/Posterior.lean`.
- `Counterexamples.wrong_model_tendsto` is about Metropolis–Hastings instead of the
  naming game.

From LeanStateEstimation:

- The original keeps frozen statements and proofs in separate files. Here each theorem
  is stated in full next to its proof, in the namespace `BayesianStatistics.General`.

From LeanSpatialStatistics:

- The original treats an invertible covariance and the general case separately. Here
  every theorem is stated once, for an arbitrary gain `G Σyy = Σxy`; `isGain_gain` gives
  the invertible case. The conditional expectation formula (`IsGain.condExp_eq`) is
  therefore more general than the original `condExp_eq_linear`.
- `covX`, `covY` and `covXY` became `covMat` and `crossCov`.
- The existence of a gain is proved from `exists_normalEquations`, without random fields
  or kriging.
- CAR models, kriging and the existence of Gaussian processes stay in the original.
