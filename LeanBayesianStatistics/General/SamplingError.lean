/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# The error of a belief computed from draws

Programs replace the belief in a hypothesis by the share of posterior draws for which it holds.

* `share_error_le`: with `n` independent draws the share is off by `δ` or more with probability at
  most `2 exp(−2 n δ²)`.
* `any_share_error_le`: for `m` hypotheses at once, at most `m` times that.
* `any_share_error_le_of_card`: `n ≥ log(2 m / η) / (2 δ²)` draws are enough for an error
  probability of at most `η`.
* `correlated_mean_error_le`: for draws of a Markov chain, whose covariances fall at least like
  `C ρ^|i − j|`, the probability is at most `C (1 + ρ) / ((1 − ρ) n δ²)`.  Correlation costs a
  factor `(1 + ρ) / (1 − ρ)` of draws.

The last theorem assumes that every draw has the right mean, that is, a chain that has already
forgotten its starting point.  It takes the decay of the covariances as a hypothesis.
-/

namespace BayesianStatistics.General

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] {P : Measure Ω}

/-- The share of the draws that lie in `A`. -/
noncomputable def share {n : ℕ} (X : Fin n → Ω → Θ) (A : Set Θ) (ω : Ω) : ℝ :=
  (∑ i, A.indicator (fun _ => (1 : ℝ)) (X i ω)) / n

/-- One side of Hoeffding's inequality for bounded independent variables with a common mean. -/
theorem sum_deviation_le [IsProbabilityMeasure P] {n : ℕ} {Z : Fin n → Ω → ℝ} {b : ℝ}
    (hI : iIndepFun Z P) (hZ : ∀ i, Measurable (Z i))
    {a : ℝ} (ha : ∀ i ω, Z i ω ∈ Set.Icc a (a + 1)) (hb : ∀ i, P[Z i] = b) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | n * δ ≤ ∑ i, (Z i ω - b)} ≤ Real.exp (-2 * n * δ ^ 2) := by
  have hs : ∀ i ∈ (univ : Finset (Fin n)),
      HasSubgaussianMGF (fun ω => Z i ω - b) ((‖(a + 1) - a‖₊ / 2) ^ 2) P := fun i _ => by
    have := hasSubgaussianMGF_of_mem_Icc (hZ i).aemeasurable (ae_of_all P (ha i))
    rwa [hb i] at this
  have hI' : iIndepFun (fun i ω => Z i ω - b) P :=
    hI.comp (fun _ x => x - b) fun _ => measurable_id.sub_const b
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hI' hs (by positivity)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine (congrArg Real.exp ?_).le
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp
    field_simp

/-- **The error of a share of independent draws.** -/
theorem share_error_le [IsProbabilityMeasure P] {μ : Measure Θ} {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → Θ} (hX : ∀ i, Measurable (X i)) (hI : iIndepFun X P)
    (hμ : ∀ i, P.map (X i) = μ) {A : Set Θ} (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |share X A ω - μ.real A|} ≤ 2 * Real.exp (-2 * n * δ ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have h01 : ∀ x, A.indicator (fun _ => (1 : ℝ)) x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    by_cases h : x ∈ A <;> simp [h]
  have hm : ∀ i, P[fun ω => A.indicator (fun _ => (1 : ℝ)) (X i ω)] = μ.real A := fun i => by
    rw [← integral_map (hX i).aemeasurable hf.aestronglyMeasurable, hμ i,
      integral_indicator_const _ hA]
    simp
  have hc : iIndepFun (fun i ω => A.indicator (fun _ => (1 : ℝ)) (X i ω)) P :=
    hI.comp (fun _ => A.indicator fun _ => (1 : ℝ)) fun _ => hf
  have up := sum_deviation_le hc (fun i => hf.comp (hX i)) (a := 0)
    (fun i ω => by simpa using h01 (X i ω)) hm hδ
  have down := sum_deviation_le (Z := fun i ω => -A.indicator (fun _ => (1 : ℝ)) (X i ω))
    (hc.comp (fun _ x => -x) fun _ => measurable_neg) (fun i => (hf.comp (hX i)).neg) (a := -1)
    (fun i ω => by have := h01 (X i ω); exact ⟨by linarith [this.2], by linarith [this.1]⟩)
    (fun i => by rw [integral_neg, hm i]) hδ
  have hsub : {ω | δ ≤ |share X A ω - μ.real A|} ⊆
      {ω | n * δ ≤ ∑ i, (A.indicator (fun _ => (1 : ℝ)) (X i ω) - μ.real A)} ∪
      {ω | n * δ ≤ ∑ i, (-A.indicator (fun _ => (1 : ℝ)) (X i ω) - -μ.real A)} := by
    intro ω h
    have e : ∑ i, (A.indicator (fun _ => (1 : ℝ)) (X i ω) - μ.real A) =
        n * (share X A ω - μ.real A) := by
      rw [share, sum_sub_distrib, mul_sub, mul_div_cancel₀ _ hn'.ne']; simp
    have e' : ∑ i, (-A.indicator (fun _ => (1 : ℝ)) (X i ω) - -μ.real A) =
        n * -(share X A ω - μ.real A) := by
      rw [mul_neg, ← e, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
    rcases le_abs.mp (show δ ≤ |share X A ω - μ.real A| from h) with h | h
    · exact Or.inl (by rw [Set.mem_ofPred_eq, e]; exact mul_le_mul_of_nonneg_left h hn'.le)
    · exact Or.inr (by rw [Set.mem_ofPred_eq, e']; exact mul_le_mul_of_nonneg_left h hn'.le)
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- **Many hypotheses judged from the same draws.** -/
theorem any_share_error_le [IsProbabilityMeasure P] {μ : Measure Θ} {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → Θ} (hX : ∀ i, Measurable (X i)) (hI : iIndepFun X P)
    (hμ : ∀ i, P.map (X i) = μ) {ι : Type*} [Fintype ι] {A : ι → Set Θ}
    (hA : ∀ k, MeasurableSet (A k)) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | ∃ k, δ ≤ |share X (A k) ω - μ.real (A k)|} ≤
      2 * Fintype.card ι * Real.exp (-2 * n * δ ^ 2) := by
  have e : {ω | ∃ k, δ ≤ |share X (A k) ω - μ.real (A k)|} =
      ⋃ k ∈ (univ : Finset ι), {ω | δ ≤ |share X (A k) ω - μ.real (A k)|} := by ext; simp
  rw [e]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun k _ => share_error_le hn hX hI hμ (hA k) hδ).trans_eq ?_
  simp; ring

/-- **How many independent draws are enough.** -/
theorem any_share_error_le_of_card [IsProbabilityMeasure P] {μ : Measure Θ} {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → Θ} (hX : ∀ i, Measurable (X i)) (hI : iIndepFun X P)
    (hμ : ∀ i, P.map (X i) = μ) {ι : Type*} [Fintype ι] [Nonempty ι] {A : ι → Set Θ}
    (hA : ∀ k, MeasurableSet (A k)) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (h : Real.log (2 * Fintype.card ι / η) / (2 * δ ^ 2) ≤ n) :
    P.real {ω | ∃ k, δ ≤ |share X (A k) ω - μ.real (A k)|} ≤ η := by
  refine (any_share_error_le hn hX hI hμ hA hδ.le).trans ?_
  have hm : (0 : ℝ) < 2 * Fintype.card ι := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    positivity
  rw [div_le_iff₀ (by positivity)] at h
  have h2 : Real.exp (-2 * n * δ ^ 2) ≤ Real.exp (-Real.log (2 * Fintype.card ι / η)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h2
  calc _ ≤ 2 * (Fintype.card ι : ℝ) * (η / (2 * Fintype.card ι)) :=
        mul_le_mul_of_nonneg_left h2 hm.le
    _ = η := by field_simp

/-- A row of geometrically falling covariances. -/
theorem sum_pow_dist_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) (i : ℕ) :
    ∑ j ∈ range n, ρ ^ ((i - j) + (j - i)) ≤ (1 + ρ) / (1 - ρ) := by
  have hg : ∀ m, ∑ k ∈ range m, ρ ^ k ≤ (1 - ρ)⁻¹ := fun m =>
    (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun k _ => pow_nonneg h0 k) |>.trans_eq
      (tsum_geometric_of_lt_one h0 h1)
  have hle : ∑ j ∈ range n, ρ ^ ((i - j) + (j - i)) ≤
      ∑ j ∈ range (i + 1 + n), ρ ^ ((i - j) + (j - i)) :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun _ _ _ => pow_nonneg h0 _
  have hl : ∑ j ∈ range (i + 1), ρ ^ ((i - j) + (j - i)) = ∑ k ∈ range (i + 1), ρ ^ k := by
    rw [← sum_range_reflect (fun k => ρ ^ k)]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    congr 1; omega
  have hr : ∑ j ∈ range n, ρ ^ ((i - (i + 1 + j)) + ((i + 1 + j) - i)) =
      ρ * ∑ k ∈ range n, ρ ^ k := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← pow_succ']; congr 1; omega
  rw [sum_range_add, hl, hr] at hle
  have h3 := hg (i + 1)
  have h4 := mul_le_mul_of_nonneg_left (hg n) h0
  have h5 : (1 + ρ) / (1 - ρ) = (1 - ρ)⁻¹ + ρ * (1 - ρ)⁻¹ := by rw [div_eq_mul_inv]; ring
  linarith

/-- **The error of a mean of correlated draws.** -/
theorem correlated_mean_error_le [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, MemLp (Z i) 2 P) {b C ρ : ℝ} (hb : ∀ i, P[Z i] = b) (hC : 0 ≤ C) (h0 : 0 ≤ ρ)
    (h1 : ρ < 1) (hcov : ∀ i j, cov[Z i, Z j; P] ≤ C * ρ ^ ((i - j) + (j - i))) {δ : ℝ}
    (hδ : 0 < δ) :
    P.real {ω | δ ≤ |(∑ i ∈ range n, Z i ω) / n - b|} ≤ C * (1 + ρ) / ((1 - ρ) * n * δ ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ : 0 < 1 - ρ := sub_pos.mpr h1
  have hS : MemLp (fun ω => ∑ i ∈ range n, Z i ω) 2 P := memLp_finsetSum _ fun i _ => hZ i
  have hE : P[fun ω => ∑ i ∈ range n, Z i ω] = n * b := by
    rw [integral_finsetSum _ fun i _ => (hZ i).integrable one_le_two]; simp [hb]
  have hV : Var[fun ω => ∑ i ∈ range n, Z i ω; P] ≤ n * (C * ((1 + ρ) / (1 - ρ))) := by
    rw [variance_fun_sum' fun i _ => hZ i]
    calc _ ≤ ∑ i ∈ range n, C * ((1 + ρ) / (1 - ρ)) := sum_le_sum fun i _ =>
          (sum_le_sum fun j _ => hcov i j).trans (by
            rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_pow_dist_le h0 h1 n i) hC)
      _ = _ := by simp
  have key := meas_ge_le_variance_div_sq hS (show 0 < n * δ by positivity)
  have e : {ω | δ ≤ |(∑ i ∈ range n, Z i ω) / n - b|} =
      {ω | n * δ ≤ |(∑ i ∈ range n, Z i ω) - P[fun ω => ∑ i ∈ range n, Z i ω]|} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hE,
      show (∑ i ∈ range n, Z i ω) / n - b = ((∑ i ∈ range n, Z i ω) - n * b) / n by field_simp,
      abs_div, abs_of_pos hn', le_div_iff₀' hn']
  rw [e, measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top key).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (by positivity))]
  calc _ ≤ n * (C * ((1 + ρ) / (1 - ρ))) / (n * δ) ^ 2 :=
        div_le_div_of_nonneg_right hV (by positivity)
    _ = _ := by field_simp

end BayesianStatistics.General
