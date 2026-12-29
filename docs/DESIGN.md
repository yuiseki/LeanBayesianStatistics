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

## Updating beliefs

| In a program | Theorem |
| --- | --- |
| Updating one result at a time, or on all at once | `Finite.updateAll_eq_posterior_prod`, `Finite.updateAll_perm` |
| The belief in a hypothesis as the share of draws for which it holds | `Finite.belief`; it stays the same on average by `Finite.sum_evidence_mul_belief` |
| Discarding at a belief of at most `ε`, adopting at `1 − ε` or more | `Finite.discard_error`, `Finite.adopt_error` |
| Comparing forecasts by the logarithmic score | `Finite.expected_logScore_le` |
| Success counts with a beta prior, event counts with a gamma prior | `General.posterior_binomial_beta`, `General.posterior_poisson_gamma` |
| Cumulative counts instead of daily increments | `General.posterior_binomial_beta_two`, `General.posterior_poisson_gamma_two` |
| Pulling groups with little data towards the overall mean | `Gaussian.posterior_shrinkage`, `Gaussian.shrink_eq` |
| The coefficient step of a Gibbs sampler for linear regression | `Gaussian.posterior_linearObservation` |

## Not covered

- Sampling error. Programs replace the belief by posterior draws; the theorems are about the
  belief itself.
- Learned variances, censored observations, and the convergence of Gibbs samplers on
  continuous spaces.
- Orders and time windows, which are not matroid constraints.
- Thompson sampling and regret.
- Whether the model is right.
