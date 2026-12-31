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
| `Finite/` | `BayesianStatistics.Finite` | posterior and evidence, sequential and batch updating, conditional independence, provenance and fusion of evidence, Brier score, hidden Markov filtering and smoothing, beliefs in hypotheses, guarantees for every stopping rule, logarithmic score |
| `Design/` | `BayesianStatistics.Design` | Thompson sampling, entropy and mutual information, expected information of experiments, submodularity and greedy selection, constrained design, batches in several stages, value of information |
| `Bandit/` | `BayesianStatistics.Bandit` | multi-armed bandits: regret decomposition, UCB1, the minimax lower bound, rules on beliefs as policies, delayed and batched feedback, bandits that change over time |
| `Computation/` | `BayesianStatistics.Finite` | finite Markov chains, convergence in total variation, Metropolis–Hastings, Gibbs sampling, perturbation bounds, hard constraints |
| `General/` | `BayesianStatistics.General` | statistical experiments and identifiability, Bayes' formula at atoms, filtering with kernels, Bayes estimation under squared error, conditional laws of `g(Y) + R`, beta–binomial and gamma–Poisson updating, Gibbs sampling and data augmentation, convergence of samplers, the error of beliefs computed from draws |
| `Gaussian/` | `BayesianStatistics.Gaussian` | covariance matrices, conditioning, zeros of the precision matrix, the linear Gaussian model, shrinkage, a Gibbs sampler on an unbounded space |
| `Counterexamples/` | `BayesianStatistics.Counterexamples` | counting evidence twice, shared sources, wrong models, chains that do not converge, hypotheses without diminishing returns, always playing the favourite arm, greedy play, batches filled with copies, claims whose meaning changes |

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

Bayesian experimental design:

- `Design.expectedInfo_isSubmodular`, `Design.expectedInfo_greedy_bound`: the expected
  information of a set of experiments has diminishing returns, so choosing them one at a
  time reaches at least `1 − 1/e` of the optimum.
- `Design.constrained_greedy_bound`: greedy selection for information plus a weight on the
  chance of at least one success, under limits per kind, reaches at least half.
- `Design.informationValue_nonneg`, `Design.informationValue_eq_zero_of_plan`: information
  is never harmful, and worth nothing if it cannot change the choice.
- `Finite.sum_evidence_mul_belief`: the expected belief after an experiment is the belief
  before it.
- `Counterexamples.info_not_isSubmodular`: for the truth of a hypothesis, instead of the
  parameter, the diminishing returns can fail.

Looking at beliefs again and again:

- `Finite.stopped_adopt_error`, `Finite.stopped_discard_error`: under the model, adopting at a
  belief of `1 − ε` is wrong with probability at most `ε` for every stopping rule, also when
  each experiment is chosen from earlier results.
- `Finite.ever_convinced_le`, `Finite.ever_adopt_false_le`: a belief that starts at `b` ever
  reaches `c` with probability at most `b / c`, however often one looks.
- `Counterexamples.belief_jumps`, `Counterexamples.original_claim_false`: if the meaning of the
  hypothesis changes on the way, the belief can jump from `1/20` to `19/20` with nothing learned.
- `General.any_share_error_le_of_card`, `General.correlated_mean_error_le`: how many posterior
  draws a belief needs, for independent and for correlated draws.
  `Finite.approx_adopt_error`: an error of `δ` in the belief adds at most `δ` to the error of
  adopting.

Batches of experiments:

- `Design.gain_union`: two batches together teach what the first teaches plus what the second
  is expected to teach with the updated belief.
- `Design.gain_union_le_two_stage`: splitting a batch in two stages never hurts.
- `Design.gain_greedy_bound`: greedy selection inside a batch reaches at least `1 − 1/e` of
  the best batch for the belief of that stage.
- `Counterexamples.ranking_info`, `Counterexamples.adaptive_info`: ranking experiments one by
  one can fill a batch with copies, and a batch can teach less than the same number of
  experiments chosen one after the other.

Thompson sampling:

- `Design.thompson_regret_le`: in `n` rounds with `|A|` arms the expected loss is at most
  `√(|A| n H / 2)`, where `H` is the entropy of the best arm (Russo and Van Roy).
- `Design.batch_thompson_regret_le`: in batches of `B` the bound grows by a factor `√B`.
- `Design.regret_sq_le_information`: a round that loses much also teaches much.
- `Counterexamples.favourite_regret`: always playing the arm that is most probably the best
  can lose the same amount in every round.

Multi-armed bandits, for policies that may use the whole history:

- `Bandit.regret_eq_sum_gap`: the regret is the sum over the arms of the gap times the
  expected number of plays.
- `Bandit.ucb_regret_le`, `Bandit.ucb_regret_le_sqrt`: the regret of UCB1 grows like
  `log n` for fixed gaps, and is at most `√(8 |A| n log n) + 7/2 |A|` for all gaps.
- `Bandit.exists_regret_ge`: for `2 ≤ |A| ≤ n`, every policy has a bandit on which it
  loses at least `√(|A| n) / 24`.
- `Bandit.cumRegret_eq_sum_regret`, `Bandit.cumRegret_ge`: rules on beliefs are policies, and
  Thompson sampling is optimal up to a factor of order `√(log |A|)`.
- `Bandit.delayed_ucb_regret_le_sqrt`, `Bandit.batched_ucb_regret_le_sqrt`: if the last `d`
  rounds are unknown, the bound for UCB1 grows only by the additive term `7/2 d |A|`.
  `Bandit.delay_regret_ge`: a loss of `d / 8` is unavoidable.
- `Bandit.restart_regret_le`: forgetting everything every `W` rounds copes with changes at
  unknown times, at a cost of `W` for each change. `Bandit.change_regret_ge`: without a limit
  on the changes, every policy loses a constant amount per round.
- `Counterexamples.greedy_regret_ge`: playing the arm with the best average so far can lose a
  constant amount in every round.

Gibbs sampling on general spaces:

- `General.gibbs_isReversible`, `General.blockGibbs_invariant`, `General.scan_invariant`:
  data augmentation, block updates and scans keep the target law.
- `General.doeblin_convergence`, `General.harris_convergence`: geometric convergence, also on
  unbounded spaces when a drift condition holds.
- `Gaussian.bivariateGibbs_tendsto`: the Gibbs sampler for a correlated normal pair converges
  from every start.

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

- [docs/DESIGN.md](docs/DESIGN.md): formulas used in programs for experimental design, and
  the theorems behind them.
- [docs/PROVENANCE.md](docs/PROVENANCE.md): where each file comes from and what changed.
- [docs/LIMITATIONS.md](docs/LIMITATIONS.md): what is not covered.
- [docs/ROADMAP.md](docs/ROADMAP.md): what may come next.

The mathematics is classical; the contribution is the formalization and its organization.

## License

Apache License 2.0
