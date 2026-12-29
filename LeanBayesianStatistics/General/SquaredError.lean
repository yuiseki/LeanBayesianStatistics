/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from LeanStateEstimation/Optimality.lean and its Goal.lean.
-/
import Mathlib

/-!
# Bayes estimation under squared error

The state is an element `f` of `L²` with values in a Hilbert space, and the available
information is a sub-σ-algebra `m`.  The conditional expectation `estimate hm f` is the
Bayes estimator:

* `squaredRisk_decomposition`: exact excess risk of any other `m`-measurable estimator.
* `estimate_optimal`, `estimate_unique`: it is the unique minimizer.
* `information_gain_identity`: more information lowers the optimal risk by exactly the
  squared distance between the two estimators.
* `zero_risk_iff_measurable`: the optimal risk is zero iff the state is already known.
-/

open MeasureTheory ProbabilityTheory Filter MeasurableSpace
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace BayesianStatistics.General

noncomputable section

section L2
variable {Ω E : Type*} {m₀ m m₁ m₂ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The L² conditional expectation, viewed in the ambient L² space. -/
def estimate (hm : m ≤ m₀) (f : Lp E 2 μ) : Lp E 2 μ :=
  (condExpL2 E ℝ hm f : Lp E 2 μ)

/-- Mean squared error, as a squared distance in `L²`. -/
def squaredRisk (f g : Lp E 2 μ) : ℝ := ‖f - g‖ ^ 2

/-- The estimate is measurable for the available information, up to null sets. -/
theorem aestronglyMeasurable_estimate (hm : m ≤ m₀) (f : Lp E 2 μ) :
    AEStronglyMeasurable[m] (estimate hm f : Ω → E) μ :=
  aestronglyMeasurable_condExpL2 hm f

/-- The estimation error is orthogonal to every estimator using the information. -/
theorem inner_error_eq_zero (hm : m ≤ m₀) (f w : Lp E 2 μ)
    (hw : AEStronglyMeasurable[m] (w : Ω → E) μ) :
    inner ℝ (f - estimate hm f) w = 0 := by
  rw [inner_sub_left, sub_eq_zero]
  exact (inner_condExpL2_eq_inner_fun hm f w hw).symm

/-- Orthogonality gives an exact excess-risk identity, not just optimality. -/
theorem squaredRisk_decomposition (hm : m ≤ m₀) (f g : Lp E 2 μ)
    (hg : AEStronglyMeasurable[m] (g : Ω → E) μ) :
    squaredRisk f g = squaredRisk f (estimate hm f) + squaredRisk (estimate hm f) g := by
  have hsub : AEStronglyMeasurable[m] ((estimate hm f - g : Lp E 2 μ) : Ω → E) μ :=
    ((aestronglyMeasurable_estimate hm f).sub hg).congr (Lp.coeFn_sub _ _).symm
  have horth := inner_error_eq_zero hm f (estimate hm f - g) hsub
  have hsplit : f - g = (f - estimate hm f) + (estimate hm f - g) := by abel
  unfold squaredRisk
  rw [hsplit, norm_add_sq_real, horth]
  ring

/-- Conditional expectation minimizes squared-error loss among estimators
measurable with respect to the available information. -/
theorem estimate_optimal (hm : m ≤ m₀) (f g : Lp E 2 μ)
    (hg : AEStronglyMeasurable[m] (g : Ω → E) μ) :
    squaredRisk f (estimate hm f) ≤ squaredRisk f g := by
  rw [squaredRisk_decomposition hm f g hg]
  have : 0 ≤ squaredRisk (estimate hm f) g := sq_nonneg _
  linarith

/-- Equality of optimal risks characterizes the unique L² estimator. -/
theorem estimate_unique (hm : m ≤ m₀) (f g : Lp E 2 μ)
    (hg : AEStronglyMeasurable[m] (g : Ω → E) μ)
    (heq : squaredRisk f g = squaredRisk f (estimate hm f)) :
    g = estimate hm f := by
  have h := squaredRisk_decomposition hm f g hg
  have h0 : squaredRisk (estimate hm f) g = 0 := by linarith
  unfold squaredRisk at h0
  have h1 : estimate hm f - g = 0 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)
  exact (sub_eq_zero.mp h1).symm

/-- Additional information gives an exact nonnegative reduction of optimal risk. -/
theorem information_gain_identity (h₁ : m₁ ≤ m₀) (h₂ : m₂ ≤ m₀)
    (h₁₂ : m₁ ≤ m₂) (f : Lp E 2 μ) :
    squaredRisk f (estimate h₁ f) = squaredRisk f (estimate h₂ f) +
      squaredRisk (estimate h₂ f) (estimate h₁ f) := by
  exact squaredRisk_decomposition h₂ f (estimate h₁ f)
    ((aestronglyMeasurable_estimate h₁ f).mono h₁₂)

/-- Zero optimal loss is equivalent to the target already being measurable
with respect to the available information, modulo null sets. -/
theorem zero_risk_iff_measurable (hm : m ≤ m₀) (f : Lp E 2 μ) :
    squaredRisk f (estimate hm f) = 0 ↔ AEStronglyMeasurable[m] (f : Ω → E) μ := by
  constructor
  · intro h
    unfold squaredRisk at h
    have h1 : f - estimate hm f = 0 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
    have h2 : f = estimate hm f := sub_eq_zero.mp h1
    have h3 := aestronglyMeasurable_estimate hm f
    rw [← h2] at h3
    exact h3
  · intro h
    have h1 := estimate_optimal hm f f h
    have h2 : squaredRisk f f = 0 := by simp [squaredRisk]
    have h3 : 0 ≤ squaredRisk f (estimate hm f) := sq_nonneg _
    linarith

end L2

end

end BayesianStatistics.General
