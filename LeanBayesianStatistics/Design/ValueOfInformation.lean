/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Finite.Posterior

/-!
# The value of information

An experiment with prior `p` and likelihood `L θ y` is run, and afterwards a decision is made.
`r θ a` is the reward of arm `a` when the parameter is `θ`, and `F m` is the value of the best
later plan when the expected rewards of the arms are `m`.  The experiment is worth what it
improves in that later choice (`informationValue`).

* `informationValue_nonneg`: for a convex `F`, information is never harmful.
* `informationValue_le_perfect`: it is worth at most knowing the parameter.
* `planValue`: the best of finitely many plans, each of which uses every arm a given number of
  times.  It is convex (`planValue_convexOn`).  Filling a number of slots with the best arms is
  of this form.
* `informationValue_eq_zero_of_plan`: **information that cannot change the choice is worth
  nothing.**
-/

namespace BayesianStatistics.Design

open Finset BayesianStatistics.Finite

variable {Θ β A : Type*} [Fintype Θ] [Fintype β] [Fintype A]
  {p : Θ → ℝ} {L : Θ → β → ℝ} {r : Θ → A → ℝ} {F : (A → ℝ) → ℝ}

/-- The expected rewards of the arms under the belief `q`. -/
noncomputable def meanReward (q : Θ → ℝ) (r : Θ → A → ℝ) (a : A) : ℝ := ∑ θ, q θ * r θ a

/-- The probability of the result `y` before the experiment. -/
noncomputable def predicted (p : Θ → ℝ) (L : Θ → β → ℝ) (y : β) : ℝ := evidence p fun θ => L θ y

/-- The belief after the result `y`. -/
noncomputable def updated (p : Θ → ℝ) (L : Θ → β → ℝ) (y : β) : Θ → ℝ := posterior p fun θ => L θ y

/-- The expected improvement of the later choice. -/
noncomputable def informationValue (p : Θ → ℝ) (L : Θ → β → ℝ) (r : Θ → A → ℝ)
    (F : (A → ℝ) → ℝ) : ℝ :=
  ∑ y, predicted p L y * F (meanReward (updated p L y) r) - F (meanReward p r)

omit [Fintype β] in
theorem predicted_nonneg (hp : IsPMF p) (hL : ∀ θ y, 0 ≤ L θ y) (y : β) : 0 ≤ predicted p L y :=
  sum_nonneg fun θ _ => mul_nonneg (hp.1 θ) (hL θ y)

omit [Fintype β] in
/-- Probability of the result times belief after it is the joint probability, also for a result
of probability zero. -/
theorem predicted_mul_updated (hp : IsPMF p) (hL : ∀ θ y, 0 ≤ L θ y) (y : β) (θ : Θ) :
    predicted p L y * updated p L y θ = p θ * L θ y := by
  unfold predicted updated
  rw [posterior_apply]
  by_cases h : evidence p (fun θ => L θ y) = 0
  · rw [h, zero_mul]
    have := (sum_eq_zero_iff_of_nonneg fun θ _ => mul_nonneg (hp.1 θ) (hL θ y)).mp h θ (mem_univ θ)
    exact this.symm
  · exact mul_div_cancel₀ _ h

theorem sum_predicted (hp : IsPMF p) (hL : ∀ θ, IsPMF (L θ)) : ∑ y, predicted p L y = 1 := by
  simp only [predicted, evidence_eq_sum]
  rw [sum_comm]
  simp only [← mul_sum, (hL _).2, mul_one, hp.2]

/-- **The mean reward does not change on average.** -/
theorem sum_predicted_mul_meanReward (hp : IsPMF p) (hL : ∀ θ, IsPMF (L θ)) (a : A) :
    ∑ y, predicted p L y * meanReward (updated p L y) r a = meanReward p r a := by
  simp only [meanReward, mul_sum, ← mul_assoc, predicted_mul_updated hp fun θ => (hL θ).1]
  rw [sum_comm]
  exact sum_congr rfl fun θ _ => by rw [← sum_mul, ← mul_sum, (hL θ).2, mul_one]

/-- **Information is never harmful** when the later choice has a convex value. -/
theorem informationValue_nonneg (hp : IsPMF p) (hL : ∀ θ, IsPMF (L θ))
    (hF : ConvexOn ℝ Set.univ F) : 0 ≤ informationValue p L r F := by
  have h := hF.map_sum_le (t := univ) (w := predicted p L)
    (p := fun y => meanReward (updated p L y) r)
    (fun y _ => predicted_nonneg hp (fun θ => (hL θ).1) y) (sum_predicted hp hL)
    fun _ _ => Set.mem_univ _
  have e : ∑ y, predicted p L y • meanReward (updated p L y) r = meanReward p r := by
    funext a
    simpa using sum_predicted_mul_meanReward (r := r) hp hL a
  rw [e] at h
  exact sub_nonneg.mpr h

/-- **Information is worth at most knowing the parameter.** -/
theorem informationValue_le_perfect (hp : IsPMF p) (hL : ∀ θ, IsPMF (L θ))
    (hF : ConvexOn ℝ Set.univ F) :
    informationValue p L r F ≤ ∑ θ, p θ * F (r θ) - F (meanReward p r) := by
  have hL0 : ∀ θ y, 0 ≤ L θ y := fun θ => (hL θ).1
  refine sub_le_sub_right ?_ _
  have key : ∀ y, predicted p L y * F (meanReward (updated p L y) r) ≤
      ∑ θ, p θ * L θ y * F (r θ) := by
    intro y
    rcases (predicted_nonneg hp hL0 y).eq_or_lt with h | h
    · rw [← h, zero_mul]
      refine le_of_eq (sum_eq_zero fun θ _ => ?_).symm
      rw [← predicted_mul_updated hp hL0, ← h, zero_mul, zero_mul]
    · have hq : IsPMF (updated p L y) := isPMF_posterior hp.1 (fun θ => hL0 θ y) h
      have h1 := hF.map_sum_le (t := univ) (w := updated p L y) (p := r) (fun θ _ => hq.1 θ) hq.2
        fun _ _ => Set.mem_univ _
      have e : ∑ θ, updated p L y θ • r θ = meanReward (updated p L y) r := by
        funext a; simp [meanReward]
      rw [e] at h1
      refine (mul_le_mul_of_nonneg_left h1 h.le).trans_eq ?_
      rw [mul_sum]
      exact sum_congr rfl fun θ _ => by
        rw [smul_eq_mul, ← mul_assoc, predicted_mul_updated hp hL0]
  refine (sum_le_sum fun y _ => key y).trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun θ _ => by rw [← sum_mul, ← mul_sum, (hL θ).2, mul_one]

/-! ## Choosing among finitely many plans -/

/-- The value of the best plan.  The plan `c` uses the arm `a` for `c a` slots. -/
noncomputable def planValue (plans : Finset (A → ℝ)) (h : plans.Nonempty) (m : A → ℝ) : ℝ :=
  plans.sup' h fun c => ∑ a, c a * m a

theorem planValue_convexOn (plans : Finset (A → ℝ)) (h : plans.Nonempty) :
    ConvexOn ℝ Set.univ (planValue plans h) := by
  refine ⟨convex_univ, fun m _ m' _ u v hu hv _ => sup'_le h _ fun c hc => ?_⟩
  have h1 : ∑ a, c a * m a ≤ planValue plans h m := le_sup' (fun c => ∑ a, c a * m a) hc
  have h2 : ∑ a, c a * m' a ≤ planValue plans h m' := le_sup' (fun c => ∑ a, c a * m' a) hc
  calc ∑ a, c a * (u • m + v • m') a = u * ∑ a, c a * m a + v * ∑ a, c a * m' a := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => by simp; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 hu) (mul_le_mul_of_nonneg_left h2 hv)

/-- **Information that cannot change the choice is worth nothing**: if one plan is best after
every possible result, the experiment has no value for the choice. -/
theorem informationValue_eq_zero_of_plan (hp : IsPMF p) (hL : ∀ θ, IsPMF (L θ))
    {plans : Finset (A → ℝ)} (h : plans.Nonempty) {c : A → ℝ} (hc : c ∈ plans)
    (hbest : ∀ y, 0 < predicted p L y → planValue plans h (meanReward (updated p L y) r) =
      ∑ a, c a * meanReward (updated p L y) r a) :
    informationValue p L r (planValue plans h) = 0 := by
  refine le_antisymm (sub_nonpos.mpr ?_)
    (informationValue_nonneg hp hL (planValue_convexOn plans h))
  have e : ∀ y, predicted p L y * planValue plans h (meanReward (updated p L y) r) =
      ∑ a, c a * (predicted p L y * meanReward (updated p L y) r a) := by
    intro y
    rcases (predicted_nonneg hp (fun θ => (hL θ).1) y).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [hbest y h0, mul_sum]
      exact sum_congr rfl fun a _ => by ring
  rw [sum_congr rfl fun y _ => e y, sum_comm]
  simp only [← mul_sum, sum_predicted_mul_meanReward hp hL]
  exact le_sup' (fun c => ∑ a, c a * meanReward p r a) hc

end BayesianStatistics.Design
