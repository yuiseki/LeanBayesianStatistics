/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics

/-!
# Examples of use

Short uses of each part of the library, as a starting point and as a check that the
statements can be applied from outside.
-/

namespace BayesianStatistics.Examples

open MeasureTheory ProbabilityTheory Matrix

/-- A test for a rare condition: prevalence `1/100`, sensitivity `9/10`, false positive
rate `1/10`. -/
def prevalence : Bool → ℚ := fun ill => if ill then 1 / 100 else 99 / 100

/-- The likelihood of a positive result. -/
def positive : Bool → ℚ := fun ill => if ill then 9 / 10 else 1 / 10

/-- After one positive result the condition is still improbable. Computed exactly. -/
example : Finite.posterior prevalence positive true = 1 / 12 := by decide +kernel

/-- Two independent positive results, in one step or in two. -/
example : Finite.posterior (Finite.posterior prevalence positive) positive =
    Finite.posterior prevalence (positive * positive) :=
  Finite.posterior_posterior (by decide +kernel) positive

/-- Mathlib's posterior kernel on a finite state space, computed by the finite formula. -/
example {X Y : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (O : Kernel X Y) [IsMarkovKernel O] {y : Y} (hy : (O ∘ₘ μ) {y} ≠ 0) (x : X) :
    (posterior O μ y).real {x} =
      Finite.posterior (fun x => μ.real {x}) (fun x => (O x).real {y}) x :=
  Finite.posterior_real_singleton μ O hy x

/-- Bayesian linear regression with prior `N(0, 1)` and unit noise. -/
example {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι ℝ) :
    posterior (Gaussian.linearObservation A 1) (multivariateGaussian 0 1)
      =ᵐ[Gaussian.linearObservation A 1 ∘ₘ multivariateGaussian 0 1]
      fun y => multivariateGaussian (Gaussian.linMap (Aᵀ * (A * Aᵀ + 1)⁻¹) y)
        (1 - Aᵀ * (A * Aᵀ + 1)⁻¹ * A) := by
  simpa using Gaussian.posterior_linearObservation_of_posDef 0 A PosSemidef.one PosDef.one

/-- Three successes in ten trials turn a uniform prior into `Beta(4, 8)`. -/
example : haveI := isProbabilityMeasureBeta one_pos one_pos
    posterior (General.binomialKernel 10) (betaMeasure 1 1) 3 = betaMeasure 4 8 := by
  have h := General.posterior_binomial_beta one_pos one_pos (show 3 ≤ 10 by norm_num)
  norm_num at h
  exact h

/-- Choosing three experiments one at a time gives at least `1 − 1/e` of the information of
any three. -/
example {Θ ι β : Type*} [Fintype Θ] [Fintype ι] [DecidableEq ι] [Fintype β] {p : Θ → ℝ}
    {L : ι → Θ → β → ℝ} (hp : Finite.IsPMF p) (hL : ∀ i θ, Finite.IsPMF (L i θ)) {G O : Finset ι}
    (hG : Design.Greedy (Design.expectedInfo p L) (fun _ => True) G) (h : G.card = 3)
    (hO : O.card = 3) :
    (1 - Real.exp (-1)) * Design.expectedInfo p L O ≤ Design.expectedInfo p L G :=
  Design.expectedInfo_greedy_bound hp hL hG (by omega) (by omega)

/-- UCB1 on three coins with unknown chances: after a million rounds at most this much is lost,
whatever the chances. -/
example {l : Fin 3 → Bool → ℝ} (hl : ∀ a, Finite.IsPMF (l a)) :
    Bandit.regret (Bandit.ucb Bandit.coinReward) l Bandit.coinReward 1000000 ≤
      √(8 * 3 * 1000000 * Real.log 1000000) + 7 / 2 * 3 := by
  have h := Bandit.ucb_regret_le_sqrt Bandit.isPolicy_ucb Bandit.isUCB_ucb hl
    (r := Bandit.coinReward) (fun y => by cases y <;> simp [Bandit.coinReward]) 1000000
  simpa using h

end BayesianStatistics.Examples
