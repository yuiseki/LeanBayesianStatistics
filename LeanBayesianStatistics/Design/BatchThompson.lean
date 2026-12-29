/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Design.Thompson

/-!
# Thompson sampling in batches

All `B` arms of a batch are drawn from the belief at its beginning; the belief is updated with the
results of the batch afterwards.

* `batchRegret act o L r B m p`: the expected loss in `m` batches of size `B`, from the belief `p`.
* `batchRegret_one`: batches of size one are ordinary play.
* `batch_thompson_regret_le`: in `n = m B` rounds the loss is at most `√(|A| n B H / 2)`, where
  `H` is the entropy of the best arm.  Against `√(|A| n H / 2)` for one play at a time, batches
  cost at most a factor `√B`, and the loss per round still vanishes.
-/

namespace BayesianStatistics.Design

open Finset BayesianStatistics.Finite

variable {Θ A Y : Type*} [Fintype Θ] [Fintype A] [Fintype Y]
  {p : Θ → ℝ} {o : Θ → A → ℝ} {L : A → Θ → Y → ℝ} {r : Y → ℝ} {α : A → ℝ}

/-- `b` rounds with the same probabilities `α` of the arms, followed by `G` of the belief that
results.  The loss of each round is counted with what is then known about the parameter. -/
noncomputable def batchRounds (α : A → ℝ) (o : Θ → A → ℝ) (L : A → Θ → Y → ℝ) (r : Y → ℝ)
    (G : (Θ → ℝ) → ℝ) : ℕ → (Θ → ℝ) → ℝ
  | 0, p => G p
  | b + 1, p => regret α o L r p +
      ∑ a, α a * ∑ y, predicted p (L a) y * batchRounds α o L r G b (updated p (L a) y)

/-- The expected loss of `m` batches of size `B`.  The rule `act` sees the belief at the beginning
of each batch. -/
noncomputable def batchRegret (act : (Θ → ℝ) → A → ℝ) (o : Θ → A → ℝ) (L : A → Θ → Y → ℝ)
    (r : Y → ℝ) (B : ℕ) : ℕ → (Θ → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, p => batchRounds (act p) o L r (batchRegret act o L r B m) B p

/-- Batches of size one are ordinary play. -/
theorem batchRegret_one (act : (Θ → ℝ) → A → ℝ) (m : ℕ) :
    ∀ p, batchRegret act o L r 1 m p = cumRegret act o L r m p := by
  induction m with
  | zero => exact fun p => rfl
  | succ m ih => intro p; simp only [batchRegret, batchRounds, cumRegret, ih]

/-- What is learned during a batch does not change the expected loss of its later rounds. -/
theorem sum_predicted_mul_regret (hp : IsPMF p) (hL : ∀ a θ, IsPMF (L a θ)) (a : A) :
    ∑ y, predicted p (L a) y * regret α o L r (updated p (L a) y) = regret α o L r p := by
  have e : ∀ q : Θ → ℝ, regret α o L r q =
      ∑ θ, q θ * (∑ b, o θ b * armMean L r b θ - ∑ a, α a * armMean L r a θ) := by
    intro q
    simp only [regret, mul_sub, sum_sub_distrib]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun θ _ => sum_congr rfl fun a _ => by ring
  simp only [e, mul_sum (s := (univ : Finset Θ)), ← mul_assoc,
    predicted_mul_updated hp fun θ => (hL a θ).1]
  rw [sum_comm]
  refine sum_congr rfl fun θ _ => ?_
  rw [← sum_mul, ← mul_sum, (hL a θ).2, mul_one]

theorem armInfo_nonneg (hp : IsPMF p) (ho : ∀ θ, IsPMF (o θ)) {l : Θ → Y → ℝ}
    (hl : ∀ θ, IsPMF (l θ)) (hr : ∀ y, r y ∈ Set.Icc 0 1) : 0 ≤ armInfo p o l :=
  (sum_nonneg fun b _ => mul_nonneg (mul_nonneg zero_le_two ((isPMF_drawProb hp ho).1 b))
    (sq_nonneg _)).trans (sum_sq_le_armInfo hp ho hl hr)

/-- One round inside a batch: average a bound that is linear in the loss and in the entropy. -/
theorem batch_step (hp : IsPMF p) (hα : IsPMF α) (hL : ∀ a θ, IsPMF (L a θ))
    {V : (Θ → ℝ) → ℝ} {b c e : ℝ}
    (hV : ∀ q, IsPMF q → V q ≤ b * regret α o L r q + c * armEntropy o q + e) :
    ∑ a, α a * ∑ y, predicted p (L a) y * V (updated p (L a) y) ≤
      b * regret α o L r p + c * (armEntropy o p - ∑ a, α a * armInfo p o (L a)) + e := by
  have h1 : ∀ a, ∑ y, predicted p (L a) y * V (updated p (L a) y) ≤
      b * regret α o L r p + c * (armEntropy o p - armInfo p o (L a)) + e := by
    intro a
    calc _ ≤ ∑ y, predicted p (L a) y * (b * regret α o L r (updated p (L a) y) +
          c * armEntropy o (updated p (L a) y) + e) := by
          refine sum_le_sum fun y _ => ?_
          rcases (predicted_nonneg hp (fun θ => (hL a θ).1) y).eq_or_lt with h | h
          · simp [← h]
          · exact mul_le_mul_of_nonneg_left
              (hV _ (isPMF_posterior hp.1 (fun θ => (hL a θ).1 y) h)) h.le
      _ = _ := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, sum_predicted hp (hL a), one_mul,
            mul_left_comm _ b, mul_left_comm _ c, ← mul_sum, sum_predicted_mul_regret hp hL,
            armInfo, sub_sub_cancel]
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1 a) (hα.1 a)).trans_eq ?_
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hα.2, one_mul,
    mul_left_comm _ c, ← mul_sum]

theorem batchRounds_le (ho : ∀ θ, IsPMF (o θ)) (hα : IsPMF α) (hL : ∀ a θ, IsPMF (L a θ))
    (hr : ∀ y, r y ∈ Set.Icc 0 1) {G : (Θ → ℝ) → ℝ} {c e : ℝ} (hc : 0 ≤ c)
    (hG : ∀ q, IsPMF q → G q ≤ c * armEntropy o q + e) (b : ℕ) :
    ∀ p, IsPMF p → batchRounds α o L r G b p ≤ b * regret α o L r p + c * armEntropy o p + e := by
  induction b with
  | zero => intro p hp; simpa [batchRounds] using hG p hp
  | succ b ih =>
    intro p hp
    have h1 := batch_step hp hα hL ih
    have h2 := mul_nonneg hc (sum_nonneg fun a (_ : a ∈ univ) =>
      mul_nonneg (hα.1 a) (armInfo_nonneg hp ho (hL a) hr))
    rw [batchRounds]
    push_cast
    linarith

/-- The loss of `m` batches, for every exchange rate `η`. -/
theorem batch_thompson_regret_le_rate (ho : ∀ θ, IsPMF (o θ)) (hL : ∀ a θ, IsPMF (L a θ))
    (hr : ∀ y, r y ∈ Set.Icc 0 1) {η : ℝ} (hη : 0 < η) {B : ℕ} (hB : 0 < B) (m : ℕ) :
    ∀ p : Θ → ℝ, IsPMF p → batchRegret (fun p => drawProb p o) o L r B m p ≤
      B / η * armEntropy o p + m * B * (Fintype.card A * η / 8) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hB
  induction m with
  | zero =>
    intro p hp
    have := mul_nonneg (div_nonneg (Nat.cast_nonneg (b + 1)) hη.le) (armEntropy_nonneg hp ho)
    simpa [batchRegret] using this
  | succ m ih =>
    intro p hp
    have hα := isPMF_drawProb hp ho
    have h1 := batch_step hp hα hL
      (batchRounds_le (r := r) ho hα hL hr (by positivity) ih b)
    have h2 := regret_le_information hp ho hL hr hη
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (b + 1))
    have h4 : ((b + 1 : ℕ) : ℝ) * ((∑ a, drawProb p o a * armInfo p o (L a)) / η +
        Fintype.card A * η / 8) = ((b + 1 : ℕ) : ℝ) / η * ∑ a, drawProb p o a * armInfo p o (L a) +
          ((b + 1 : ℕ) : ℝ) * (Fintype.card A * η / 8) := by ring
    rw [h4] at h3
    rw [batchRegret, batchRounds]
    rw [mul_sub] at h1
    have h5 : ((b + 1 : ℕ) : ℝ) * regret (drawProb p o) o L r p =
        b * regret (drawProb p o) o L r p + regret (drawProb p o) o L r p := by push_cast; ring
    rw [h5] at h3
    have h6 : ((m + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) * (Fintype.card A * η / 8) =
        m * ((b + 1 : ℕ) : ℝ) * (Fintype.card A * η / 8) +
          ((b + 1 : ℕ) : ℝ) * (Fintype.card A * η / 8) := by push_cast; ring
    rw [h6]
    linarith

/-- **The regret of Thompson sampling in batches**: at most `√(|A| n B H / 2)` in `n = m B`
rounds. -/
theorem batch_thompson_regret_le [Nonempty A] (hp : IsPMF p) (ho : ∀ θ, IsPMF (o θ))
    (hL : ∀ a θ, IsPMF (L a θ)) (hr : ∀ y, r y ∈ Set.Icc 0 1) {B : ℕ} (hB : 0 < B) (m : ℕ) :
    batchRegret (fun p => drawProb p o) o L r B m p ≤
      √(Fintype.card A * (m * B) * B * armEntropy o p / 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [batchRegret]
  have hc : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hB' : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hH := armEntropy_nonneg hp ho
  have h := le_two_mul_sqrt (H := B * armEntropy o p) (by positivity)
    (c := m * B * Fintype.card A / 8) (by positivity) fun η hη =>
    (batch_thompson_regret_le_rate ho hL hr hη hB m p hp).trans_eq (by ring)
  refine h.trans_eq ?_
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [← h4, ← Real.sqrt_mul (by norm_num), h4]
  congr 1
  ring

end BayesianStatistics.Design
