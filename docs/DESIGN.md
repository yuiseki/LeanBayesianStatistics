# From formulas in programs to theorems

Programs that choose experiments with Bayesian models use a small set of formulas. This
page says which theorem stands behind each formula, and where there is none.

Notation: `θ` is the parameter (or one posterior draw), `p` the current belief, `y` the
result of an experiment, `S` a set of experiments.

## Choosing experiments

| In a program | Theorem |
| --- | --- |
| `H(Σ p(θ) L(θ,·)) − Σ p(θ) H(L(θ,·))` as the information of one experiment | `Design.mutualInfo_eq_entropy_sub` |
| The information is never negative | `Design.mutualInfo_nonneg` |
| A yes-or-no hypothesis is worth at most one bit | `Design.mutualInfo_bool_le` |
| Putting results into a few ranks loses information, never adds any | `Design.mutualInfo_comp_right_le` |
| Information about a hypothesis is at most the information about the parameter | `Design.mutualInfo_comp_left_le` |
| Adding up the bits of successive experiments, each given the earlier results | `Design.mutualInfo_prod` |
| Choosing the experiments one at a time | `Design.expectedInfo_greedy_bound`: at least `1 − 1/e` of the best set of that size |

The last row needs the information about the *parameter*. For the truth of a *hypothesis*
it fails: `Counterexamples.info_not_isSubmodular` gives two experiments that teach nothing
alone and settle the hypothesis together. A greedy program that ranks by information about
hypotheses can miss such pairs. The information about the parameter does not.

## Batches in several stages

| In a program | Theorem |
| --- | --- |
| A batch as one experiment with a list of results | `Design.batchLik`; its information is the expected fall of the entropy of the belief by `Design.gain_batchLik` |
| Choose a batch greedily, wait for the results, update, choose the next batch | in each stage at least `1 − 1/e` of the best batch for the current belief: `Design.gain_greedy_bound` |
| Adding up the information of the stages | `Design.gain_union`; never more than the entropy of the prior by `Design.stagedInfo_le` |
| Splitting a batch in two and choosing the second part later | never worse: `Design.gain_union_le_two_stage` |
| Scoring each experiment alone and taking the top of the list | no guarantee: `Counterexamples.ranking_info` gets one bit instead of two |

The guarantee is per stage. How far a sequence of greedy batches is from the best adaptive plan
is not covered; `Counterexamples.batch_info` and `Counterexamples.adaptive_info` show that a
single batch can teach less than an adaptive plan of the same size.

## Constraints

| In a program | Theorem |
| --- | --- |
| `1 − E[∏ (1 − s_i)]` as the chance of at least one success | `Design.atLeastOne`, with diminishing returns by `Design.atLeastOne_isSubmodular` |
| Limits per kind, for example a number per theme | `Design.capMatroid` |
| Greedy choice for information plus `w` times the chance of success, under such limits | `Design.constrained_greedy_bound`: at least half of the best |
| Using a weight instead of the constraint `chance ≥ c` | `Design.isMaxOn_constrained_of_penalty`: an exact maximizer is optimal among the sets that reach its own chance of success |
| Raising the weight until the constraint holds | `Design.penalty_constraint_mono`: the chance never falls and the information never rises, for exact maximizers |

The last two rows are about exact maximizers. For greedy choices, a larger weight is not
guaranteed to give a larger chance of success, so a program should check the constraint for
each weight it tries.

## Acting on what was learned

| In a program | Theorem |
| --- | --- |
| `E[F(E[r \| y])] − F(E[r])` as the value of information | `Design.informationValue_nonneg` for convex `F` |
| The best plan out of finitely many as `F` | `Design.planValue_convexOn` |
| An upper limit for what an experiment can be worth | `Design.informationValue_le_perfect` |
| No value if the later choice stays the same | `Design.informationValue_eq_zero_of_plan` |

## Playing arms (multi-armed bandits)

| In a program | Theorem |
| --- | --- |
| The share of draws in which an arm is the best, ties shared equally | `Design.shareTies`, `Design.drawProb`; they add up to one by `Design.isPMF_drawProb` |
| Draw one parameter from the belief, play its best arm, update, repeat | `Design.thompson_regret_le`, `Design.thompson_regret_le_log_card` |
| Rank the arms by the probability of being the best and always play the first | no guarantee: `Counterexamples.favourite_regret` loses `4/25` in every round |

| Average so far plus `√(2 log k / s)` as the index of an arm (UCB1) | `Bandit.ucb_regret_le`, `Bandit.ucb_regret_le_sqrt`; the interval fails rarely by `Bandit.play_miss_le` |
| Always play the arm with the best average so far | no guarantee: `Counterexamples.greedy_regret_ge` loses at least `(n − 2) / 16` in `n` rounds |
| Play while the results of the last `d` rounds are missing | `Bandit.delayed_ucb_regret_le_sqrt`: `7/2 d \|A\|` more; at least `d / 8` is unavoidable by `Bandit.delay_regret_ge` |
| Choose `B` plays at once | `Bandit.batched_ucb_regret_le_sqrt` for UCB1, `Design.batch_thompson_regret_le` for Thompson sampling |
| Forget old results every `W` rounds because the chances change | `Bandit.restart_regret_le`, `Bandit.restart_ucb_regret_le`; with delay as well `Bandit.restart_delayed_ucb_regret_le` |
| Any other rule | `Bandit.exists_regret_ge`: some bandit costs it at least `√(\|A\| n) / 24` |

The bound for Thompson sampling is an average over the prior. The bounds for UCB1 hold for each
parameter and use no prior. Without the rows on delay, batches and forgetting, they assume one play at a time, with the
result seen before the next play, and chances that do not change over time.

The delay may vary, but the results arrive in the order of the plays, and the delay does not depend
on them. The constants are far from tight, so the bounds show how the loss grows and are not
forecasts for small `n`.

## Updating beliefs

| In a program | Theorem |
| --- | --- |
| Updating one result at a time, or on all at once | `Finite.updateAll_eq_posterior_prod`, `Finite.updateAll_perm` |
| The belief in a hypothesis as the share of draws for which it holds | `Finite.belief`; it stays the same on average by `Finite.sum_evidence_mul_belief` |
| Discarding at a belief of at most `ε`, adopting at `1 − ε` or more | `Finite.discard_error`, `Finite.adopt_error` |
| Looking after every result and stopping when a threshold is passed | the same error bounds for every stopping rule: `Finite.stopped_adopt_error`, `Finite.stopped_discard_error` |
| How often a false hypothesis is ever adopted, over the whole study | at most `ε / (1 − ε)` times its prior odds: `Finite.ever_adopt_false_le` |
| Comparing the belief with that of the last look | the change is learning only if the hypothesis is the same set of parameters: `Finite.stopped_belief`; otherwise `Counterexamples.belief_jumps` |
| Evaluating a claim on imagined items first and on the real items later | the belief at one time is sound, but comparisons over time and the first wording are not: `Counterexamples.original_claim_false` |
| The share of `n` independent draws instead of the belief, for `m` hypotheses | off by `δ` with probability at most `2 m exp(−2 n δ²)`: `General.any_share_error_le` |
| Draws of a Markov chain with correlations falling like `ρ^k` | `(1 + ρ) / (1 − ρ)` times as many draws: `General.correlated_mean_error_le` |
| Acting on a computed belief that is off by at most `δ` | the error grows from `ε` to at most `ε + δ`: `Finite.approx_adopt_error`, `Finite.approx_discard_error` |
| Comparing forecasts by the logarithmic score | `Finite.expected_logScore_le` |
| Success counts with a beta prior, event counts with a gamma prior | `General.posterior_binomial_beta`, `General.posterior_poisson_gamma` |
| Cumulative counts instead of daily increments | `General.posterior_binomial_beta_two`, `General.posterior_poisson_gamma_two` |
| Pulling groups with little data towards the overall mean | `Gaussian.posterior_shrinkage`, `Gaussian.shrink_eq` |

## Gibbs sampling

| In a program | Theorem |
| --- | --- |
| Drawing latent values for censored observations, then the parameters | `General.gibbs_isReversible`, `General.gibbs_invariant` |
| Updating one block and leaving the rest | `General.blockGibbs_invariant`, `General.blockGibbs_keeps` |
| Running through all blocks in turn | `General.scan_invariant` |
| The coefficient step for linear regression | `Gaussian.posterior_linearObservation` |
| Forgetting the starting point | `General.gibbs_doeblin_convergence`, `General.harris_convergence` under their conditions |

Invariance holds without further conditions. Convergence needs a drift and a common part of the
transitions. They are verified here for normal chains (`Gaussian.autoregression_tendsto`), not
for regression with censored values and learned variances.

## Not covered

- Sampling error in the choice of experiments. It is covered for beliefs only, and for Markov
  chains under an assumed decay of the covariances and draws with the right mean.
- The closed forms of the steps for learned variances and censored observations, and the
  convergence conditions for a sampler that uses them.
- Orders and time windows, which are not matroid constraints.
- Thompson sampling with infinitely many parameters or results, or results that arrive out of order.
- Whether the model is right.
