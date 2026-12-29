/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Finite.Posterior

/-!
# Beliefs in hypotheses, and rules that act on them

A hypothesis is a set `A` of parameter values and the belief in it is its posterior
probability.  `L θ y` is the probability of the data `y`; `y` may be a whole history of a study,
including the time at which it was stopped.

* `sum_evidence_mul_belief`: **conservation of expected evidence**.  Averaged over the data to
  come, the belief after the data is the belief before it.
* `discard_error`: if a hypothesis is discarded only when its belief is at most `ε`, then the
  probability that it is discarded and true is at most `ε` times the probability that it is
  discarded.
* `adopt_error`: the same for adopting a hypothesis when its belief is at least `1 − ε`.

These are statements under the prior and the model.  They hold for any stopping rule, but not
for a wrong model.
-/

namespace BayesianStatistics.Finite

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Θ Y : Type*} [Fintype Θ] {p : Θ → K} {L : Θ → Y → K}

/-- The posterior probability of the hypothesis `A`. -/
def belief (prior lik : Θ → K) (A : Finset Θ) : K := ∑ θ ∈ A, posterior prior lik θ

/-- Evidence times belief is the joint probability of the hypothesis and the data. -/
theorem evidence_mul_belief (hp : ∀ θ, 0 ≤ p θ) (hL : ∀ θ y, 0 ≤ L θ y) (A : Finset Θ) (y : Y) :
    evidence p (fun θ => L θ y) * belief p (fun θ => L θ y) A = ∑ θ ∈ A, p θ * L θ y := by
  rw [belief, mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  rw [posterior_apply]
  by_cases h : evidence p (fun θ => L θ y) = 0
  · rw [h, zero_mul]
    exact ((sum_eq_zero_iff_of_nonneg fun θ _ => mul_nonneg (hp θ) (hL θ y)).mp h θ
      (mem_univ θ)).symm
  · exact mul_div_cancel₀ _ h

/-- **Conservation of expected evidence**: nobody can plan to be convinced. -/
theorem sum_evidence_mul_belief [Fintype Y] (hp : ∀ θ, 0 ≤ p θ) (hL : ∀ θ, IsPMF (L θ))
    (A : Finset Θ) :
    ∑ y, evidence p (fun θ => L θ y) * belief p (fun θ => L θ y) A = ∑ θ ∈ A, p θ := by
  simp only [evidence_mul_belief hp fun θ => (hL θ).1]
  rw [sum_comm]
  exact sum_congr rfl fun θ _ => by rw [← mul_sum, (hL θ).2, mul_one]

/-- **The error of discarding.**  `D` is the set of data for which the hypothesis is
discarded. -/
theorem discard_error (hp : ∀ θ, 0 ≤ p θ) (hL : ∀ θ y, 0 ≤ L θ y) {A : Finset Θ} {D : Finset Y}
    {ε : K} (hD : ∀ y ∈ D, belief p (fun θ => L θ y) A ≤ ε) :
    ∑ y ∈ D, ∑ θ ∈ A, p θ * L θ y ≤ ε * ∑ y ∈ D, evidence p fun θ => L θ y := by
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [← evidence_mul_belief hp hL, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (hD y hy) (sum_nonneg fun θ _ => mul_nonneg (hp θ) (hL θ y))

/-- **The error of adopting.**  `D` is the set of data for which the hypothesis is adopted. -/
theorem adopt_error [DecidableEq Θ] (hp : ∀ θ, 0 ≤ p θ) (hL : ∀ θ y, 0 ≤ L θ y) {A : Finset Θ}
    {D : Finset Y} {ε : K} (hD : ∀ y ∈ D, 1 - ε ≤ belief p (fun θ => L θ y) A) :
    ∑ y ∈ D, ∑ θ ∈ Aᶜ, p θ * L θ y ≤ ε * ∑ y ∈ D, evidence p fun θ => L θ y := by
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  have h0 : 0 ≤ evidence p fun θ => L θ y := sum_nonneg fun θ _ => mul_nonneg (hp θ) (hL θ y)
  have h1 : ∑ θ ∈ A, p θ * L θ y + ∑ θ ∈ Aᶜ, p θ * L θ y = evidence p fun θ => L θ y :=
    sum_add_sum_compl A _
  have h2 := mul_le_mul_of_nonneg_left (hD y hy) h0
  rw [evidence_mul_belief hp hL] at h2
  linarith

/-- **Honest probabilities have the best expected logarithmic score** (Gibbs' inequality): when
the truth is `q`, forecasting `q` is at least as good as forecasting any `q'`. -/
theorem expected_logScore_le {α : Type*} [Fintype α] {q q' : α → ℝ} (hq : IsPMF q)
    (hq' : IsPMF q') (h : ∀ a, 0 < q a → 0 < q' a) :
    ∑ a, q a * Real.log (q' a) ≤ ∑ a, q a * Real.log (q a) := by
  have key : ∀ a, q a * Real.log (q' a) - q a * Real.log (q a) ≤ q' a - q a := by
    intro a
    rcases (hq.1 a).eq_or_lt with h0 | h0
    · simp [← h0, hq'.1 a]
    · have hl := Real.log_le_sub_one_of_pos (div_pos (h a h0) h0)
      rw [Real.log_div (h a h0).ne' h0.ne'] at hl
      have := mul_le_mul_of_nonneg_left hl h0.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ h0.ne', mul_one] at this
      exact this
  have hs := sum_le_sum fun a (_ : a ∈ univ) => key a
  simp only [sum_sub_distrib, hq.2, hq'.2, sub_self] at hs
  linarith

end BayesianStatistics.Finite
