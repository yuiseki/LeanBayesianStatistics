# Roadmap

Known mathematics only. Nothing here is proved yet.

1. **Linear Gaussian design**: the information gain as a log-determinant (D-optimality),
   and its monotonicity and submodularity.
2. **Conjugate families**: normal with unknown variance (inverse chi-square).
3. **Bandits**: Thompson sampling as probability matching; regret bounds.
4. **Decision theory**: Bayes estimators for absolute and zero–one loss; admissibility.
5. **Kalman filter**: iterate `Gaussian.posterior_linearObservation` along
   `General.filterStep`.
6. **Asymptotics**: posterior consistency for finite parameter spaces.
7. **Information on general spaces**: connect `Design.mutualInfo` with Mathlib's `klDiv`.
