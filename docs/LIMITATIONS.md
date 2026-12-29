# Limitations

- `Finite` and `Computation` treat finite state spaces only. On general spaces,
  `General/Ergodic.lean` proves convergence under Doeblin's or Harris' condition; the
  conditions must be verified for each sampler.
- `Design/Thompson.lean` treats finitely many parameters, arms and results, with rewards in
  `[0, 1]`. The regret is an average over the prior, not a bound for each parameter.
- `Bandit/` treats finitely many arms and results, with rewards in `[0, 1]` that are
  independent over time. `n` is a fixed number of rounds. The constants
  are not the best known, and the lower bound is the minimax one, not the one of Lai and Robbins
  for a fixed bandit.
- `Bandit/Delay.lean`: results arrive in the order of the plays, after a delay that depends only on
  the round. The policy does not use which plays are still open.
- `Bandit/Nonstationary.lean` counts abrupt changes. Slow drift changes the bandit in every round
  and is not covered by a useful bound. The block length `W` must be chosen in advance.
- `Design/BatchThompson.lean`: the factor `√B` is what this proof gives, not a lower bound.
- `Design/Batch.lean` compares stages for the current belief. It has no guarantee for greedy batches
  against the best adaptive plan.
- `x / 0 = 0` in Lean, so `Finite.posterior` is the zero function when the evidence is
  zero. Theorems that need a positive evidence say so, and
  `not_isPMF_posterior_of_evidence_eq_zero` states what happens otherwise.
- The convergence theorems of `Computation` do not give practical bounds on the number of
  steps for a given model.
- Mathlib's `posterior` is defined up to null sets of the law of the observations, so
  `General` and `Gaussian` statements hold for almost every observation, except at
  observations of positive probability.
- `General.bayesRisk_eq_of_mutual_postprocess` is one direction of Blackwell's theorem.
  The converse is not proved.
- `General/SquaredError.lean` covers squared error only, for square integrable states.
- `Gaussian/LinearModel.lean` assumes known prior and noise covariances. Unknown
  variances and hierarchical models are not covered.
- `Design` treats finitely many parameters, results and experiments. The guarantees for
  greedy selection concern the information about the parameter, not about a hypothesis; see
  `Counterexamples/Design.lean` and [DESIGN.md](DESIGN.md).
- `Finite.discard_error` and `Finite.adopt_error` are probabilities under the prior and the
  model, not error rates for a fixed parameter.
- A correct posterior says nothing about whether the model is right; see
  `Counterexamples/Limits.lean`.
