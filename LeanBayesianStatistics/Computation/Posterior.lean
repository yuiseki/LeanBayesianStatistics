/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Finite.Posterior
import LeanBayesianStatistics.Computation.MetropolisHastings

/-!
# Sampling from a posterior without its normalizing constant

Metropolis–Hastings run on the unnormalized weight `prior * lik` targets the posterior.
The evidence, which is what makes Bayesian computation hard, is never used by the kernel.

* `posterior_isStationary_mhKernel`: the posterior is stationary.
* `tendsto_tvDist_mhKernel_posterior`: for a positive prior, likelihood and proposal the
  chain converges to the posterior in total variation from every initial law.
-/

namespace BayesianStatistics.Finite

open Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The posterior is stationary** for Metropolis–Hastings on `prior * lik`. -/
theorem posterior_isStationary_mhKernel {prior lik : α → K} (hp : ∀ a, 0 ≤ prior a)
    (hl : ∀ a, 0 ≤ lik a) {Q : Matrix α α K} (hQ : Q ∈ rowStochastic K α) :
    IsStationary (posterior prior lik) (mhKernel (prior * lik) Q) :=
  (mhKernel_isStationary (fun a => mul_nonneg (hp a) (hl a)) hQ).normalize

/-- **Metropolis–Hastings converges to the posterior.** -/
theorem tendsto_tvDist_mhKernel_posterior {prior lik : α → ℝ} (hp : ∀ a, 0 < prior a)
    (hl : ∀ a, 0 < lik a) {Q : Matrix α α ℝ} (hQ : Q ∈ rowStochastic ℝ α)
    (hQpos : ∀ x y, 0 < Q x y) {μ : α → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist (μ ᵥ* mhKernel (prior * lik) Q ^ n) (posterior prior lik))
      atTop (𝓝 0) :=
  tendsto_tvDist_mhKernel (fun a => mul_pos (hp a) (hl a)) hQ hQpos hμ

end BayesianStatistics.Finite
