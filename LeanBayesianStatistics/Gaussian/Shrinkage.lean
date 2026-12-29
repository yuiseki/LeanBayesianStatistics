/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Gaussian.LinearModel

/-!
# Shrinkage: partial pooling of group means

A group has an unknown mean `θ ~ N(μ, ω)` and its observed average is `N(θ, v)`; for `n`
observations with variance `τ` this is `v = τ / n`.  The posterior is a precision-weighted
average (`posterior_shrinkage`): groups with little data are pulled towards the overall mean.
All coordinates are independent with the same variances, so one statement covers one group and
several groups with equal numbers of observations.

`shrink_eq` rewrites the weights in the form with precisions, and `shrink_mem` says that the
posterior mean lies between the overall mean and the observed average.
-/

namespace BayesianStatistics.Gaussian

open MeasureTheory ProbabilityTheory Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The normal-normal model.**  For the prior variance `ω` and the observation variance `v`
the posterior is `N((v μ + ω y) / (ω + v), ω v / (ω + v))`. -/
theorem posterior_shrinkage (μ : EuclideanSpace ℝ ι) {ω v : ℝ} (hω : 0 ≤ ω) (hv : 0 < v) :
    posterior (linearObservation (1 : Matrix ι ι ℝ) (v • 1)) (multivariateGaussian μ (ω • 1))
      =ᵐ[linearObservation (1 : Matrix ι ι ℝ) (v • 1) ∘ₘ multivariateGaussian μ (ω • 1)]
      fun y => multivariateGaussian ((v / (ω + v)) • μ + (ω / (ω + v)) • y)
        ((ω * v / (ω + v)) • 1) := by
  have hs : ω + v ≠ 0 := (add_pos_of_nonneg_of_pos hω hv).ne'
  have h := posterior_linearObservation (A := (1 : Matrix ι ι ℝ)) (G := (ω / (ω + v)) • 1) μ
    (PosSemidef.one.smul hω) (PosSemidef.one.smul hv.le) (by
      simp only [Matrix.one_mul, transpose_one, Matrix.mul_one, ← add_smul, smul_mul_smul_comm]
      rw [div_mul_cancel₀ _ hs])
  filter_upwards [h] with y hy
  rw [hy]
  congr 1
  · ext i
    simp only [linMap_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.smul_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    field_simp
    ring
  · simp only [Matrix.mul_one, smul_mul_smul_comm, ← sub_smul]
    congr 1
    field_simp
    ring

/-- The same mean and variance in terms of precisions, for `n` observations of variance `τ`. -/
theorem shrink_eq {μ y ω τ n : ℝ} (hω : 0 < ω) (hτ : 0 < τ) (hn : 0 < n) :
    (τ / n) / (ω + τ / n) * μ + ω / (ω + τ / n) * y =
        (n * y / τ + μ / ω) / (n / τ + 1 / ω) ∧
      ω * (τ / n) / (ω + τ / n) = 1 / (n / τ + 1 / ω) := by
  constructor
  · field_simp
    ring
  · field_simp

/-- The posterior mean lies between the overall mean and the observed average. -/
theorem shrink_mem {μ y ω v : ℝ} (hω : 0 ≤ ω) (hv : 0 < v) (h : μ ≤ y) :
    v / (ω + v) * μ + ω / (ω + v) * y ∈ Set.Icc μ y := by
  have hs : 0 < ω + v := add_pos_of_nonneg_of_pos hω hv
  have e : v / (ω + v) + ω / (ω + v) = 1 := by field_simp; ring
  have h1 : 0 ≤ v / (ω + v) := by positivity
  have h2 : 0 ≤ ω / (ω + v) := by positivity
  have e1 : v / (ω + v) * μ + ω / (ω + v) * y = μ + ω / (ω + v) * (y - μ) := by
    linear_combination μ * e
  have e2 : v / (ω + v) * μ + ω / (ω + v) * y = y - v / (ω + v) * (y - μ) := by
    linear_combination y * e
  have h3 := sub_nonneg.mpr h
  exact ⟨e1 ▸ le_add_of_nonneg_right (mul_nonneg h2 h3), e2 ▸ sub_le_self _ (mul_nonneg h1 h3)⟩

end BayesianStatistics.Gaussian
