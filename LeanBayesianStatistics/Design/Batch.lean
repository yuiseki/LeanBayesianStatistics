/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Design.ExpectedInformation
import LeanBayesianStatistics.Design.ValueOfInformation

/-!
# Batches of experiments, one after the other

A batch `S` is run as a whole; then the belief is updated and the next batch is chosen.

* `batchLik L S`: a batch as one experiment, whose result is the list of the results in `S`.
* `gain p l`: the expected fall of the entropy of the belief `p` by an experiment.
  `gain_batchLik` says that for a batch this is `expectedInfo`, so the guarantee for greedy
  selection holds in every stage for the belief of that stage (`gain_greedy_bound`).
* `gain_union`: the **chain rule**.  Two batches run together teach what the first teaches plus
  what the second is expected to teach afterwards.
* `gain_union_le_two_stage`: hence **splitting a batch never hurts**, if the second part is chosen
  for the updated belief.  How much can be gained is shown in `Counterexamples/Batch.lean`.
* `stagedInfo_le`: however many stages, all together teach at most the entropy of the prior.
-/

namespace BayesianStatistics.Design

open Finset BayesianStatistics.Finite

variable {Θ ι β Y : Type*} [Fintype Θ] [Fintype ι] [DecidableEq ι] [Fintype β] [Fintype Y]
  {p : Θ → ℝ} {L : ι → Θ → β → ℝ} {l : Θ → Y → ℝ}

/-! ## A batch as one experiment -/

/-- The results of a batch out of the results of all experiments. -/
def seen (S : Finset ι) (x : ι → β) (i : ι) : Option β := if i ∈ S then some (x i) else none

/-- The probability of the results `u` of the batch `S`; experiments outside give `none`. -/
def batchLik (L : ι → Θ → β → ℝ) (S : Finset ι) (θ : Θ) (u : ι → Option β) : ℝ :=
  ∏ i, if i ∈ S then (u i).elim 0 (L i θ) else (u i).elim 1 fun _ => 0

omit [Fintype Θ] [Fintype β] in
theorem batchLik_seen (S : Finset ι) (θ : Θ) (x : ι → β) :
    batchLik L S θ (seen S x) = ∏ i ∈ S, L i θ (x i) := by
  rw [batchLik, ← prod_subset (subset_univ S)]
  · exact prod_congr rfl fun i hi => by simp [seen, hi]
  · intro i _ hi; simp [seen, hi]

omit [Fintype Θ] in
/-- Averaging a function of the results of a batch. -/
theorem sum_batchLik (hL : ∀ i θ, IsPMF (L i θ)) (S : Finset ι) (θ : Θ)
    (g : (ι → Option β) → ℝ) :
    ∑ x : ι → β, (∏ i, L i θ (x i)) * g (seen S x) = ∑ u, batchLik L S θ u * g u := by
  classical
  have h1 : ∀ u, batchLik L S θ u =
      ∑ x : ι → β, if seen S x = u then ∏ i, L i θ (x i) else 0 := by
    intro u
    have h2 : ∀ x : ι → β, (if seen S x = u then ∏ i, L i θ (x i) else 0) =
        ∏ i, if (if i ∈ S then some (x i) else none) = u i then L i θ (x i) else 0 := by
      intro x
      by_cases h : seen S x = u
      · rw [ite_eq_left h]
        exact prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
      · rw [ite_eq_right h]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h
        exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
    simp only [h2]
    rw [← Fintype.prod_sum fun i b =>
      if (if i ∈ S then some b else none) = u i then L i θ b else 0, batchLik]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> cases hu : u i <;> simp [hi, (hL i θ).2]
  simp only [h1, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp

omit [Fintype Θ] in
theorem isPMF_batchLik (hL : ∀ i θ, IsPMF (L i θ)) (S : Finset ι) (θ : Θ) :
    IsPMF (batchLik L S θ) := by
  refine ⟨fun u => prod_nonneg fun i _ => ?_, ?_⟩
  · split_ifs <;> cases u i <;> simp [(hL i θ).1]
  · have h := sum_batchLik hL S θ fun _ => 1
    simp only [mul_one] at h
    rw [← h, ← Fintype.prod_sum fun i b => L i θ b]
    exact prod_eq_one fun i _ => (hL i θ).2

/-! ## The expected fall of the entropy -/

/-- The entropy of a belief. -/
noncomputable def beliefEntropy (p : Θ → ℝ) : ℝ := ∑ θ, Real.negMulLog (p θ)

/-- The expected fall of the entropy of the belief by an experiment. -/
noncomputable def gain (p : Θ → ℝ) (l : Θ → Y → ℝ) : ℝ :=
  beliefEntropy p - ∑ y, predicted p l y * beliefEntropy (updated p l y)

theorem beliefEntropy_nonneg (hp : IsPMF p) : 0 ≤ beliefEntropy p :=
  sum_nonneg fun θ _ => Real.negMulLog_nonneg (hp.1 θ) (by
    rw [← hp.2]; exact single_le_sum (f := p) (fun θ _ => hp.1 θ) (mem_univ θ))

theorem beliefEntropy_le_log_card [Nonempty Θ] (hp : IsPMF p) :
    beliefEntropy p ≤ Real.log (Fintype.card Θ) := by
  classical
  refine le_trans (le_of_eq ?_) (entropy_le_log_card (P := p) (X := id) hp)
  simp [beliefEntropy, entropy, cell, Real.negMulLog]

omit [Fintype Y] in
theorem predicted_mul_beliefEntropy (hp : IsPMF p) (hl : ∀ θ y, 0 ≤ l θ y) (y : Y) :
    predicted p l y * beliefEntropy (updated p l y) =
      ∑ θ, p θ * l θ y * (Real.log (predicted p l y) - Real.log (p θ * l θ y)) := by
  rw [beliefEntropy, mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  have h0 := predicted_mul_updated hp hl (θ := θ) (y := y)
  rcases (mul_nonneg (hp.1 θ) (hl θ y)).eq_or_lt with h | h
  · rw [← h] at h0 ⊢
    rw [Real.negMulLog, neg_mul, mul_neg, ← mul_assoc, h0]; simp
  · have h1 : predicted p l y ≠ 0 := fun h2 => by rw [h2, zero_mul] at h0; exact h.ne h0
    have h2 : updated p l y θ ≠ 0 := fun h2 => by rw [h2, mul_zero] at h0; exact h.ne h0
    rw [← h0, Real.log_mul h1 h2, Real.negMulLog]
    ring

/-- **For a batch, the expected fall of the entropy is the expected information.** -/
theorem gain_batchLik (hp : IsPMF p) (hL : ∀ i θ, IsPMF (L i θ)) (S : Finset ι) :
    gain p (batchLik L S) = expectedInfo p L S := by
  classical
  have hB := isPMF_batchLik hL S
  set P := jointLaw p L with hP
  have c1 : ∀ ω, cell P Prod.fst ω = p ω.1 := fun ω => by
    rw [cell_congr (X := Prod.fst) (X' := fun ω => (results outcome ∅ ω, ω.1))
      (fun ω' => by simp [results_eq_iff]), cell_results hL]
    simp
  have c2 : ∀ ω, cell P (fun ω => (ω.1, results outcome S ω)) ω =
      p ω.1 * batchLik L S ω.1 (seen S ω.2) := fun ω => by
    rw [cell_congr (X' := fun ω => (results outcome S ω, ω.1))
      (fun ω' => by simp only [Prod.mk.injEq]; tauto), cell_results hL, batchLik_seen]
  have push : ∀ φ : Θ → (ι → Option β) → ℝ, ∑ ω, P ω * φ ω.1 (seen S ω.2) =
      ∑ θ, ∑ u, p θ * batchLik L S θ u * φ θ u := fun φ => by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun θ _ => ?_
    simp only [hP, jointLaw, mul_assoc, ← mul_sum]
    rw [sum_batchLik hL S θ (φ θ)]
  have c3 : ∀ ω, cell P (results outcome S) ω = predicted p (batchLik L S) (seen S ω.2) := by
    intro ω
    have h1 := push fun _ u => if u = seen S ω.2 then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h1
    rw [predicted, evidence_eq_sum, ← h1, cell]
    exact sum_congr rfl fun ω' _ => by congr
  have e : expectedInfo p L S = ∑ θ, ∑ u, p θ * batchLik L S θ u * (-Real.log (p θ) -
      Real.log (predicted p (batchLik L S) u) + Real.log (p θ * batchLik L S θ u)) := by
    rw [← push fun θ u => -Real.log (p θ) - Real.log (predicted p (batchLik L S) u) +
      Real.log (p θ * batchLik L S θ u)]
    unfold expectedInfo mutualInfo entropy
    simp only [← hP, c1, c2, c3, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  have e2 : beliefEntropy p = ∑ θ, ∑ u, p θ * batchLik L S θ u * -Real.log (p θ) := by
    refine sum_congr rfl fun θ _ => ?_
    rw [← sum_mul, ← mul_sum, (hB θ).2, Real.negMulLog]; ring
  rw [e, gain, sum_congr rfl fun u _ => predicted_mul_beliefEntropy hp (fun θ => (hB θ).1) u,
    sum_comm, e2, ← sum_sub_distrib]
  refine sum_congr rfl fun θ _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun u _ => by ring

/-- **Greedy selection inside a batch**, for the belief at its beginning. -/
theorem gain_greedy_bound (hp : IsPMF p) (hL : ∀ i θ, IsPMF (L i θ)) {G O : Finset ι}
    (hG : Greedy (fun S => gain p (batchLik L S)) (fun _ => True) G) (hpos : 0 < #G)
    (hO : #O ≤ #G) :
    (1 - Real.exp (-1)) * gain p (batchLik L O) ≤ gain p (batchLik L G) := by
  rw [funext (gain_batchLik hp hL)] at hG
  rw [gain_batchLik hp hL, gain_batchLik hp hL]
  exact expectedInfo_greedy_bound hp hL hG hpos hO

/-! ## The chain rule -/

/-- A sum over the results of two disjoint batches is a sum over the results of their union. -/
theorem sum_batchLik_union {S T : Finset ι} (hST : Disjoint S T) (K : (Θ → ℝ) → ℝ)
    (hK : K 0 = 0) (p : Θ → ℝ) :
    ∑ u, ∑ v, K (fun θ => p θ * (batchLik L S θ u * batchLik L T θ v)) =
      ∑ w, K fun θ => p θ * batchLik L (S ∪ T) θ w := by
  classical
  have hz : ∀ (S : Finset ι) (u : ι → Option β), ¬ (∀ i ∉ S, u i = none) →
      ∀ θ, batchLik L S θ u = 0 := by
    intro S u h θ
    push Not at h
    obtain ⟨i, hi, hu⟩ := h
    refine prod_eq_zero (mem_univ i) ?_
    cases h : u i
    · exact absurd h hu
    · simp [hi]
  rw [← Fintype.sum_prod_type']
  rw [← sum_filter_of_ne (p := fun x : (ι → Option β) × (ι → Option β) =>
      (∀ i ∉ S, x.1 i = none) ∧ ∀ i ∉ T, x.2 i = none), ← sum_filter_of_ne (s := univ)
      (p := fun w : ι → Option β => ∀ i ∉ S ∪ T, w i = none)]
  · refine sum_nbij' (fun x i => if i ∈ S then x.1 i else x.2 i)
      (fun w => (fun i => if i ∈ S then w i else none, fun i => if i ∈ T then w i else none))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨h1, h2⟩ := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
      rw [mem_union, not_or] at hi
      simp [hi.1, h2 i hi.2]
    · intro w _
      exact mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [hi], fun i hi => by simp [hi]⟩
    · intro x hx
      obtain ⟨h1, h2⟩ := (mem_filter.mp hx).2
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · by_cases hi : i ∈ S <;> simp [hi, h1]
      · by_cases hi : i ∈ T
        · simp [hi, disjoint_right.mp hST hi]
        · simp [hi, h2 i hi]
    · intro w hw
      have h1 := (mem_filter.mp hw).2
      funext i
      by_cases hi : i ∈ S
      · simp [hi]
      · by_cases hi' : i ∈ T
        · simp [hi, hi']
        · simp [hi, hi', h1 i (by simp [hi, hi'])]
    · intro x hx
      obtain ⟨h1, h2⟩ := (mem_filter.mp hx).2
      refine congrArg K (funext fun θ => congrArg _ ?_)
      rw [batchLik, batchLik, batchLik, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · have hi' := disjoint_left.mp hST hi
        simp [hi, hi', h2 i hi']
      · by_cases hi' : i ∈ T <;> simp [hi, hi', h1 i hi]
  · intro w _ h
    by_contra hcon
    refine h ?_
    simp only [hz _ w hcon, mul_zero]
    exact hK
  · intro x _ h
    by_contra hcon
    refine h ?_
    rw [not_and_or] at hcon
    rcases hcon with hcon | hcon
    · simp only [hz _ _ hcon, zero_mul, mul_zero]; exact hK
    · simp only [hz _ _ hcon, mul_zero]; exact hK

/-- **The chain rule for batches.**  Two disjoint batches run together teach what the first
teaches plus what the second is expected to teach with the updated belief. -/
theorem gain_union (hp : IsPMF p) (hL : ∀ i θ, IsPMF (L i θ)) {S T : Finset ι}
    (hST : Disjoint S T) :
    gain p (batchLik L (S ∪ T)) = gain p (batchLik L S) +
      ∑ u, predicted p (batchLik L S) u * gain (updated p (batchLik L S) u) (batchLik L T) := by
  have hS := isPMF_batchLik hL S
  -- total weight times the entropy of the normalized weights
  set K : (Θ → ℝ) → ℝ := fun w => mass w * beliefEntropy (normalize w) with hK
  have hK0 : K 0 = 0 := by simp [hK, mass]
  have e1 : ∀ w, predicted p (batchLik L (S ∪ T)) w *
      beliefEntropy (updated p (batchLik L (S ∪ T)) w) =
      K fun θ => p θ * batchLik L (S ∪ T) θ w := fun w => rfl
  have e2 : ∀ u v, predicted p (batchLik L S) u * (predicted (updated p (batchLik L S) u)
      (batchLik L T) v * beliefEntropy (updated (updated p (batchLik L S) u) (batchLik L T) v)) =
      K fun θ => p θ * (batchLik L S θ u * batchLik L T θ v) := by
    intro u v
    by_cases h : predicted p (batchLik L S) u = 0
    · have hz : ∀ θ, p θ * batchLik L S θ u = 0 := fun θ => by
        rw [← predicted_mul_updated hp fun θ => (hS θ).1, h, zero_mul]
      have : (fun θ => p θ * (batchLik L S θ u * batchLik L T θ v)) = 0 := by
        funext θ; rw [← mul_assoc, hz, zero_mul]; rfl
      rw [h, zero_mul, this, hK0]
    · have h1 : updated (updated p (batchLik L S) u) (batchLik L T) v =
          normalize fun θ => p θ * (batchLik L S θ u * batchLik L T θ v) :=
        posterior_posterior h _
      have h2 : predicted (updated p (batchLik L S) u) (batchLik L T) v =
          mass (fun θ => p θ * (batchLik L S θ u * batchLik L T θ v)) /
            predicted p (batchLik L S) u := evidence_posterior _ _ _
      rw [h1, h2, ← mul_assoc, mul_div_cancel₀ _ h]
  simp only [gain, mul_sub, sum_sub_distrib, mul_sum, e1, e2]
  rw [sum_batchLik_union hST K hK0]
  ring

/-- **Splitting a batch never hurts.**  If the second part is replaced by a batch that is at least
as good for the updated belief, the two stages teach at least as much as the whole batch. -/
theorem gain_union_le_two_stage (hp : IsPMF p) (hL : ∀ i θ, IsPMF (L i θ)) {S T : Finset ι}
    (hST : Disjoint S T) {τ : (Θ → ℝ) → Finset ι}
    (hτ : ∀ q, IsPMF q → gain q (batchLik L T) ≤ gain q (batchLik L (τ q))) :
    gain p (batchLik L (S ∪ T)) ≤ gain p (batchLik L S) +
      ∑ u, predicted p (batchLik L S) u * gain (updated p (batchLik L S) u)
        (batchLik L (τ (updated p (batchLik L S) u))) := by
  have hS := isPMF_batchLik hL S
  rw [gain_union hp hL hST]
  refine add_le_add_right (sum_le_sum fun u _ => ?_) _
  rcases (predicted_nonneg hp (fun θ => (hS θ).1) u).eq_or_lt with h | h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left
      (hτ _ (isPMF_posterior hp.1 (fun θ => (hS θ).1 u) h)) h.le

/-! ## Many stages -/

/-- What `n` stages teach together.  In each stage the rule `τ` chooses a batch for the current
belief.  Experiments chosen again are run again. -/
noncomputable def stagedInfo (L : ι → Θ → β → ℝ) (τ : (Θ → ℝ) → Finset ι) :
    ℕ → (Θ → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, p => gain p (batchLik L (τ p)) +
      ∑ u, predicted p (batchLik L (τ p)) u * stagedInfo L τ n (updated p (batchLik L (τ p)) u)

/-- **All stages together teach at most what was unknown at the beginning.** -/
theorem stagedInfo_le (hL : ∀ i θ, IsPMF (L i θ)) (τ : (Θ → ℝ) → Finset ι) (n : ℕ) :
    ∀ p, IsPMF p → stagedInfo L τ n p ≤ beliefEntropy p := by
  induction n with
  | zero => exact fun p hp => beliefEntropy_nonneg hp
  | succ n ih =>
    intro p hp
    have hS := isPMF_batchLik hL (τ p)
    have h : ∑ u, predicted p (batchLik L (τ p)) u *
        stagedInfo L τ n (updated p (batchLik L (τ p)) u) ≤
        ∑ u, predicted p (batchLik L (τ p)) u *
          beliefEntropy (updated p (batchLik L (τ p)) u) := by
      refine sum_le_sum fun u _ => ?_
      rcases (predicted_nonneg hp (fun θ => (hS θ).1) u).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left
          (ih _ (isPMF_posterior hp.1 (fun θ => (hS θ).1 u) h)) h.le
    rw [stagedInfo, gain]
    linarith

/-- Another stage never teaches a negative amount. -/
theorem stagedInfo_nonneg (hL : ∀ i θ, IsPMF (L i θ)) (τ : (Θ → ℝ) → Finset ι) (n : ℕ) :
    ∀ p, IsPMF p → 0 ≤ stagedInfo L τ n p := by
  induction n with
  | zero => exact fun p _ => le_rfl
  | succ n ih =>
    intro p hp
    have hS := isPMF_batchLik hL (τ p)
    refine add_nonneg ?_ (sum_nonneg fun u _ => ?_)
    · rw [gain_batchLik hp hL, ← expectedInfo_empty hp hL]
      exact expectedInfo_monotone hp hL (empty_subset _)
    · rcases (predicted_nonneg hp (fun θ => (hS θ).1) u).eq_or_lt with h | h
      · simp [← h]
      · exact mul_nonneg h.le (ih _ (isPMF_posterior hp.1 (fun θ => (hS θ).1 u) h))

end BayesianStatistics.Design
