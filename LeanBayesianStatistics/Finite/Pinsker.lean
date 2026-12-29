/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Finite.Belief

/-!
# Pinsker's inequality for expectations

`two_mul_sq_sub_le_relEntropy`: if two forecasts `q` and `P` differ in the expectation of a
quantity with values in `[0, 1]`, their relative entropy is at least twice the square of the
difference.  This turns information into better decisions; see `Design/Thompson.lean`.
-/

namespace BayesianStatistics.Finite

open Finset MeasureTheory ProbabilityTheory

variable {Y : Type*} [Fintype Y]

/-- **Hoeffding's lemma** on a finite space. -/
theorem sum_mul_exp_le {P f : Y → ℝ} (hP : IsPMF P) (hf : ∀ y, f y ∈ Set.Icc 0 1) (t : ℝ) :
    ∑ y, P y * Real.exp (t * (f y - ∑ y, P y * f y)) ≤ Real.exp (t ^ 2 / 8) := by
  let _ : MeasurableSpace Y := ⊤
  set μ : Measure Y := ∑ y, ENNReal.ofReal (P y) • Measure.dirac y with hμ
  have hint : ∀ g : Y → ℝ, ∫ y, g y ∂μ = ∑ y, P y * g y := fun g => by
    rw [hμ, integral_finsetSum_measure fun y _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    exact sum_congr rfl fun y _ => by
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hP.1 y), smul_eq_mul]
  have : IsProbabilityMeasure μ := ⟨by
    simp only [hμ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hP.1 y, hP.2, ENNReal.ofReal_one]⟩
  set M := ∑ y, P y * f y with hM
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ)
    (X := fun y => f y - M) (a := 0 - M) (b := 1 - M) measurable_from_top.aemeasurable
    (ae_of_all _ fun y => ⟨sub_le_sub_right (hf y).1 _, sub_le_sub_right (hf y).2 _⟩)
    (by simp only [hint, mul_sub, sum_sub_distrib, ← sum_mul, hP.2, ← hM]; ring)).mgf_le t
  rw [mgf, hint] at h
  refine h.trans_eq (congrArg _ ?_)
  norm_num
  ring

/-- **Pinsker's inequality** for the expectation of a quantity in `[0, 1]`. -/
theorem two_mul_sq_sub_le_relEntropy {q P f : Y → ℝ} (hq : IsPMF q) (hP : IsPMF P)
    (hqP : ∀ y, 0 < q y → 0 < P y) (hf : ∀ y, f y ∈ Set.Icc 0 1) :
    2 * (∑ y, q y * f y - ∑ y, P y * f y) ^ 2 ≤ ∑ y, q y * Real.log (q y / P y) := by
  set M := ∑ y, P y * f y with hM
  set t := 4 * (∑ y, q y * f y - M) with ht
  set Z := ∑ y, P y * Real.exp (t * (f y - M)) with hZ
  have hZ1 : Z ≤ Real.exp (t ^ 2 / 8) := sum_mul_exp_le hP hf t
  have hZ0 : 0 < Z := by
    obtain ⟨y, hy⟩ : ∃ y, 0 < P y := by
      by_contra hcon
      push Not at hcon
      have := sum_nonpos fun y (_ : y ∈ univ) => hcon y
      linarith [hP.2]
    exact (mul_pos hy (Real.exp_pos _)).trans_le (single_le_sum
      (f := fun y => P y * Real.exp (t * (f y - M)))
      (fun y _ => mul_nonneg (hP.1 y) (Real.exp_pos _).le) (mem_univ y))
  -- compare `q` with `P` tilted towards large values of `f`
  have hg := expected_logScore_le (q := q) (q' := fun y => P y * Real.exp (t * (f y - M)) / Z) hq
    ⟨fun y => div_nonneg (mul_nonneg (hP.1 y) (Real.exp_pos _).le) hZ0.le, by
      rw [← sum_div]; exact div_self hZ0.ne'⟩
    fun y hy => div_pos (mul_pos (hqP y hy) (Real.exp_pos _)) hZ0
  have e : ∀ y, q y * Real.log (P y * Real.exp (t * (f y - M)) / Z) =
      q y * Real.log (q y) - q y * Real.log (q y / P y) + t * (q y * f y) - q y * (t * M) -
        q y * Real.log Z := by
    intro y
    rcases (hq.1 y).eq_or_lt with h0 | h0
    · simp [← h0]
    · have hPy := hqP y h0
      rw [Real.log_div (mul_pos hPy (Real.exp_pos _)).ne' hZ0.ne',
        Real.log_mul hPy.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div h0.ne' hPy.ne']
      ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hq.2, one_mul] at hg
  have hl : Real.log Z ≤ t ^ 2 / 8 := (Real.log_le_iff_le_exp hZ0).mpr hZ1
  have e2 : t * ∑ y, q y * f y - t * M - t ^ 2 / 8 = 2 * (∑ y, q y * f y - M) ^ 2 := by
    rw [ht]; ring
  linarith

end BayesianStatistics.Finite
