/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Finite.Normalize

/-!
# Entropy and mutual information on a finite probability space

`P : Ω → ℝ` is a probability mass function on a finite sample space and random variables
are functions `X : Ω → α` into any type.  Entropy only depends on the partition of `Ω`
into the cells `{X = x}`, so it is written as a sum over sample points,

  `entropy P X = - ∑ ω, P ω * log (cell P X ω)`,

where `cell P X ω` is the probability of the cell of `ω`.  Logarithms are natural; divide by
`log 2` for bits.

* `entropy_submodular`: `H(X,Y,Z) + H(Z) ≤ H(X,Z) + H(Y,Z)`.  The other inequalities follow.
* `condMutualInfo_nonneg`, `mutualInfo_nonneg`.
* `condMutualInfo_eq_zero`: conditionally independent variables carry no conditional
  information about each other.
* `mutualInfo_comp_right_le`, `mutualInfo_comp_left_le`: **data processing**.  Coarsening the
  outcome, or asking a coarser question, never increases the information.
* `mutualInfo_prod`: the chain rule.
* `entropy_le_log_card`, `mutualInfo_le_entropy`: a question with `n` answers can be worth at
  most `log n`.
-/

namespace BayesianStatistics.Design

open Finset BayesianStatistics.Finite

variable {Ω : Type*} [Fintype Ω] {α β γ δ : Type*}

open scoped Classical in
/-- The probability of the cell `{X = X ω}`. -/
noncomputable def cell (P : Ω → ℝ) (X : Ω → α) (ω : Ω) : ℝ :=
  ∑ ω', if X ω' = X ω then P ω' else 0

/-- Shannon entropy, in nats. -/
noncomputable def entropy (P : Ω → ℝ) (X : Ω → α) : ℝ :=
  -∑ ω, P ω * Real.log (cell P X ω)

/-- Mutual information `I(X; Y)`. -/
noncomputable def mutualInfo (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ℝ :=
  entropy P X + entropy P Y - entropy P fun ω => (X ω, Y ω)

/-- Conditional mutual information `I(X; Y | Z)`. -/
noncomputable def condMutualInfo (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  entropy P (fun ω => (X ω, Z ω)) + entropy P (fun ω => (Y ω, Z ω)) -
    entropy P (fun ω => (X ω, Y ω, Z ω)) - entropy P Z

/-- `X` and `Y` are conditionally independent given `Z`, in division-free form. -/
def CondIndepOn (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ ω, 0 < P ω → cell P (fun ω => (X ω, Y ω, Z ω)) ω * cell P Z ω =
    cell P (fun ω => (X ω, Z ω)) ω * cell P (fun ω => (Y ω, Z ω)) ω

variable {P : Ω → ℝ} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}

theorem cell_congr {X' : Ω → β} {ω : Ω} (h : ∀ ω', X ω' = X ω ↔ X' ω' = X' ω) :
    cell P X ω = cell P X' ω := by
  classical
  exact sum_congr rfl fun ω' _ => by simp only [h ω']

theorem cell_eq_of_eq {ω ω' : Ω} (h : X ω = X ω') : cell P X ω = cell P X ω' := by
  classical
  exact sum_congr rfl fun a _ => by simp only [h]

theorem entropy_congr {X' : Ω → β} (h : ∀ ω ω', X ω' = X ω ↔ X' ω' = X' ω) :
    entropy P X = entropy P X' := by
  unfold entropy
  exact congrArg _ (sum_congr rfl fun ω _ => by rw [cell_congr (h ω)])

theorem cell_nonneg (hP : IsPMF P) (ω : Ω) : 0 ≤ cell P X ω := by
  classical
  exact sum_nonneg fun ω' _ => by split_ifs <;> [exact hP.1 _; exact le_rfl]

theorem le_cell (hP : IsPMF P) (ω : Ω) : P ω ≤ cell P X ω := by
  classical
  have h := single_le_sum (f := fun ω' => if X ω' = X ω then P ω' else 0)
    (fun ω' _ => by split_ifs <;> [exact hP.1 _; exact le_rfl]) (mem_univ ω)
  rw [ite_eq_left rfl] at h
  exact h

theorem cell_pos (hP : IsPMF P) {ω : Ω} (h : 0 < P ω) : 0 < cell P X ω :=
  h.trans_le (le_cell hP ω)

theorem cell_le_one (hP : IsPMF P) (ω : Ω) : cell P X ω ≤ 1 := by
  classical
  rw [← hP.2]
  exact sum_le_sum fun ω' _ => by split_ifs <;> [exact le_rfl; exact hP.1 _]

/-- Cells of a finer variable are smaller. -/
theorem cell_anti (hP : IsPMF P) {ω : Ω} (h : ∀ ω', X ω' = X ω → Y ω' = Y ω) :
    cell P X ω ≤ cell P Y ω := by
  classical
  refine sum_le_sum fun ω' _ => ?_
  by_cases h1 : X ω' = X ω
  · simp [h1, h ω' h1]
  · simp only [h1, ite_false]; split_ifs <;> [exact hP.1 _; exact le_rfl]

theorem cell_const (hP : IsPMF P) (c : α) (ω : Ω) : cell P (fun _ => c) ω = 1 := by
  simp [cell, hP.2]

theorem entropy_const (hP : IsPMF P) (c : α) : entropy P (fun _ => c) = 0 := by
  simp [entropy, cell_const hP]

theorem entropy_nonneg (hP : IsPMF P) : 0 ≤ entropy P X := by
  unfold entropy
  rw [neg_nonneg]
  exact sum_nonpos fun ω _ => mul_nonpos_of_nonneg_of_nonpos (hP.1 ω)
    (Real.log_nonpos (cell_nonneg hP ω) (cell_le_one hP ω))

/-- A finer variable has more entropy. -/
theorem entropy_mono (hP : IsPMF P) (h : ∀ ω ω', X ω' = X ω → Y ω' = Y ω) :
    entropy P Y ≤ entropy P X := by
  unfold entropy
  refine neg_le_neg (sum_le_sum fun ω _ => ?_)
  rcases (hP.1 ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log (cell_pos hP h0) (cell_anti hP (h ω))) h0.le

/-- The total of `P / cell` over one cell is at most one. -/
theorem sum_div_cell_le (ω₀ : Ω) [DecidablePred fun ω => X ω = X ω₀] :
    ∑ ω, (if X ω = X ω₀ then P ω / cell P X ω else 0) ≤ 1 := by
  classical
  have e : ∀ ω, (if X ω = X ω₀ then P ω / cell P X ω else 0) =
      (if X ω = X ω₀ then P ω else 0) / cell P X ω₀ := fun ω => by
    split_ifs with h
    · rw [cell_eq_of_eq h]
    · rw [zero_div]
  rw [sum_congr rfl fun ω _ => e ω, ← sum_div]
  have h1 : ∑ ω, (if X ω = X ω₀ then P ω else 0) = cell P X ω₀ :=
    sum_congr rfl fun ω _ => by congr
  rw [h1]
  exact div_self_le_one _

/-- The normalization behind the inequality of information theory. -/
theorem sum_mul_cell_ratio_le (hP : IsPMF P) :
    ∑ ω, P ω * (cell P (fun ω => (X ω, Z ω)) ω * cell P (fun ω => (Y ω, Z ω)) ω /
      (cell P (fun ω => (X ω, Y ω, Z ω)) ω * cell P Z ω)) ≤ 1 := by
  classical
  set W : Ω → α × β × γ := fun ω => (X ω, Y ω, Z ω) with hW
  have step : ∀ ω, P ω * (cell P (fun ω => (X ω, Z ω)) ω * cell P (fun ω => (Y ω, Z ω)) ω /
      (cell P W ω * cell P Z ω)) = ∑ a, ∑ b, P a * P b *
        (if (X a, Z a) = (X ω, Z ω) ∧ (Y b, Z b) = (Y ω, Z ω) then
          P ω / cell P W ω / cell P Z ω else 0) := fun ω => by
    have e : ∀ a b, P a * P b * (if (X a, Z a) = (X ω, Z ω) ∧ (Y b, Z b) = (Y ω, Z ω) then
        P ω / cell P W ω / cell P Z ω else 0) =
        (if (X a, Z a) = (X ω, Z ω) then P a else 0) *
          ((if (Y b, Z b) = (Y ω, Z ω) then P b else 0) * (P ω / cell P W ω / cell P Z ω)) := by
      intro a b
      by_cases h1 : (X a, Z a) = (X ω, Z ω) <;> by_cases h2 : (Y b, Z b) = (Y ω, Z ω) <;>
        simp only [h1, h2, and_self, and_true, and_false, ite_true, ite_false] <;> ring
    simp only [e, ← mul_sum, ← sum_mul]
    rw [show cell P (fun ω => (X ω, Z ω)) ω =
        ∑ a, if (X a, Z a) = (X ω, Z ω) then P a else 0 from sum_congr rfl fun _ _ => by congr,
      show cell P (fun ω => (Y ω, Z ω)) ω =
        ∑ b, if (Y b, Z b) = (Y ω, Z ω) then P b else 0 from sum_congr rfl fun _ _ => by congr]
    rw [div_div, mul_div_assoc', mul_div_assoc', mul_div_assoc']
    congr 1
    ring
  rw [sum_congr rfl fun ω _ => step ω, sum_comm]
  have inner : ∀ a, ∑ ω, ∑ b, P a * P b * (if (X a, Z a) = (X ω, Z ω) ∧ (Y b, Z b) = (Y ω, Z ω)
      then P ω / cell P W ω / cell P Z ω else 0) ≤ P a := by
    intro a
    rw [sum_comm]
    have hb : ∀ b, ∑ ω, P a * P b * (if (X a, Z a) = (X ω, Z ω) ∧ (Y b, Z b) = (Y ω, Z ω)
        then P ω / cell P W ω / cell P Z ω else 0) ≤
        P a * ((if Z b = Z a then P b else 0) / cell P Z a) := by
      intro b
      rw [← mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hP.1 a)
      by_cases hz : Z b = Z a
      · rw [ite_eq_left hz, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (hP.1 b)
        by_cases hex : ∃ ω₀, (X a, Z a) = (X ω₀, Z ω₀) ∧ (Y b, Z b) = (Y ω₀, Z ω₀)
        · obtain ⟨ω₀, h1, h2⟩ := hex
          have e : ∀ ω, (if (X a, Z a) = (X ω, Z ω) ∧ (Y b, Z b) = (Y ω, Z ω)
              then P ω / cell P W ω / cell P Z ω else 0) =
              (if W ω = W ω₀ then P ω / cell P W ω else 0) * (cell P Z a)⁻¹ := by
            intro ω
            have hiff : ((X a, Z a) = (X ω, Z ω) ∧ (Y b, Z b) = (Y ω, Z ω)) ↔ W ω = W ω₀ := by
              simp only [Prod.mk.injEq, hW] at h1 h2 ⊢
              constructor
              · rintro ⟨⟨h3, h4⟩, h5, -⟩
                exact ⟨h3.symm.trans h1.1, h5.symm.trans h2.1, h4.symm.trans h1.2⟩
              · rintro ⟨h3, h4, h5⟩
                exact ⟨⟨h1.1.trans h3.symm, h1.2.trans h5.symm⟩, h2.1.trans h4.symm,
                  h2.2.trans h5.symm⟩
            by_cases h : W ω = W ω₀
            · have hZ : Z ω = Z a := ((Prod.mk.injEq _ _ _ _).mp (hiff.mpr h).1).2.symm
              simp only [hiff, h, ite_true]
              rw [cell_eq_of_eq hZ, div_eq_mul_inv _ (cell P Z a)]
            · simp only [hiff, h, ite_false, zero_mul]
          rw [sum_congr rfl fun ω _ => e ω, ← sum_mul]
          exact mul_le_of_le_one_left (inv_nonneg.mpr (cell_nonneg hP a)) (sum_div_cell_le ω₀)
        · push Not at hex
          rw [sum_eq_zero fun ω _ => ite_eq_right fun h => hex ω h.1 h.2]
          exact inv_nonneg.mpr (cell_nonneg hP a)
      · rw [ite_eq_right hz, zero_div]
        refine le_of_eq ?_
        rw [sum_eq_zero fun ω _ => ite_eq_right fun h => hz ?_, mul_zero]
        have h1 := ((Prod.mk.injEq _ _ _ _).mp h.1).2
        have h2 := ((Prod.mk.injEq _ _ _ _).mp h.2).2
        exact h2.trans h1.symm
    refine (sum_le_sum fun b _ => hb b).trans ?_
    rw [← mul_sum, ← sum_div]
    have : ∑ b, (if Z b = Z a then P b else 0) = cell P Z a := sum_congr rfl fun _ _ => by congr
    rw [this]
    exact mul_le_of_le_one_right (hP.1 a) (div_self_le_one _)
  calc _ ≤ ∑ a, P a := sum_le_sum fun a _ => inner a
    _ = 1 := hP.2

/-- **Submodularity of entropy**: `H(X,Y,Z) + H(Z) ≤ H(X,Z) + H(Y,Z)`. -/
theorem entropy_submodular (hP : IsPMF P) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    entropy P (fun ω => (X ω, Y ω, Z ω)) + entropy P Z ≤
      entropy P (fun ω => (X ω, Z ω)) + entropy P fun ω => (Y ω, Z ω) := by
  have key : ∀ ω, P ω * Real.log (cell P (fun ω => (X ω, Z ω)) ω) +
      P ω * Real.log (cell P (fun ω => (Y ω, Z ω)) ω) -
      P ω * Real.log (cell P (fun ω => (X ω, Y ω, Z ω)) ω) - P ω * Real.log (cell P Z ω) ≤
      P ω * (cell P (fun ω => (X ω, Z ω)) ω * cell P (fun ω => (Y ω, Z ω)) ω /
        (cell P (fun ω => (X ω, Y ω, Z ω)) ω * cell P Z ω)) - P ω := by
    intro ω
    rcases (hP.1 ω).eq_or_lt with h | h
    · simp [← h]
    · have h1 := cell_pos (X := fun ω => (X ω, Z ω)) hP h
      have h2 := cell_pos (X := fun ω => (Y ω, Z ω)) hP h
      have h3 := cell_pos (X := fun ω => (X ω, Y ω, Z ω)) hP h
      have h4 := cell_pos (X := Z) hP h
      have hl := Real.log_le_sub_one_of_pos (div_pos (mul_pos h1 h2) (mul_pos h3 h4))
      rw [Real.log_div (mul_pos h1 h2).ne' (mul_pos h3 h4).ne', Real.log_mul h1.ne' h2.ne',
        Real.log_mul h3.ne' h4.ne'] at hl
      nlinarith [mul_le_mul_of_nonneg_left hl h.le]
  have hs := sum_le_sum fun ω (_ : ω ∈ univ) => key ω
  simp only [sum_sub_distrib, sum_add_distrib, hP.2] at hs
  have := sum_mul_cell_ratio_le (X := X) (Y := Y) (Z := Z) hP
  unfold entropy
  linarith

theorem condMutualInfo_nonneg (hP : IsPMF P) : 0 ≤ condMutualInfo P X Y Z := by
  have := entropy_submodular hP X Y Z
  unfold condMutualInfo
  linarith

/-- Conditional information given nothing is information. -/
theorem condMutualInfo_const (hP : IsPMF P) (c : γ) :
    condMutualInfo P X Y (fun _ => c) = mutualInfo P X Y := by
  unfold condMutualInfo mutualInfo
  rw [entropy_const hP, sub_zero, entropy_congr (X := fun ω => (X ω, c)) (X' := X) (by simp),
    entropy_congr (X := fun ω => (Y ω, c)) (X' := Y) (by simp),
    entropy_congr (X := fun ω => (X ω, Y ω, c)) (X' := fun ω => (X ω, Y ω)) (by simp)]

/-- **Information is non-negative**: an experiment never teaches less than nothing. -/
theorem mutualInfo_nonneg (hP : IsPMF P) : 0 ≤ mutualInfo P X Y := by
  rw [← condMutualInfo_const hP ()]
  exact condMutualInfo_nonneg hP

theorem condMutualInfo_eq_zero (hP : IsPMF P) (h : CondIndepOn P X Y Z) :
    condMutualInfo P X Y Z = 0 := by
  have key : ∀ ω, P ω * Real.log (cell P (fun ω => (X ω, Y ω, Z ω)) ω) +
      P ω * Real.log (cell P Z ω) = P ω * Real.log (cell P (fun ω => (X ω, Z ω)) ω) +
      P ω * Real.log (cell P (fun ω => (Y ω, Z ω)) ω) := by
    intro ω
    rcases (hP.1 ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [← mul_add, ← mul_add, ← Real.log_mul (cell_pos hP h0).ne' (cell_pos hP h0).ne',
        ← Real.log_mul (cell_pos hP h0).ne' (cell_pos hP h0).ne', h ω h0]
  have hs := sum_congr (rfl : (univ : Finset Ω) = univ) fun ω _ => key ω
  simp only [sum_add_distrib] at hs
  unfold condMutualInfo entropy
  linarith

theorem mutualInfo_comm : mutualInfo P X Y = mutualInfo P Y X := by
  unfold mutualInfo
  rw [entropy_congr (X := fun ω => (X ω, Y ω)) (X' := fun ω => (Y ω, X ω))
    (by simp [and_comm]), add_comm (entropy P X)]

/-- **Chain rule**: the information in two results is that of the first plus what the second
adds to it. -/
theorem mutualInfo_prod (T : Ω → δ) :
    mutualInfo P T (fun ω => (X ω, Y ω)) = mutualInfo P T X + condMutualInfo P T Y X := by
  unfold mutualInfo condMutualInfo
  rw [entropy_congr (X := fun ω => (X ω, Y ω)) (X' := fun ω => (Y ω, X ω)) (by simp [and_comm]),
    entropy_congr (X := fun ω => (T ω, X ω, Y ω)) (X' := fun ω => (T ω, Y ω, X ω))
      (by simp [and_comm])]
  ring

/-- **Data processing for the outcome**: reading only `f Y` teaches at most as much as `Y`. -/
theorem mutualInfo_comp_right_le (hP : IsPMF P) (f : β → δ) :
    mutualInfo P X (fun ω => f (Y ω)) ≤ mutualInfo P X Y := by
  have h := mutualInfo_prod (P := P) (X := fun ω => f (Y ω)) (Y := Y) X
  have e : mutualInfo P X (fun ω => (f (Y ω), Y ω)) = mutualInfo P X Y := by
    unfold mutualInfo
    rw [entropy_congr (X := fun ω => (f (Y ω), Y ω)) (X' := Y) (by simp +contextual),
      entropy_congr (X := fun ω => (X ω, f (Y ω), Y ω)) (X' := fun ω => (X ω, Y ω))
        (by simp +contextual)]
  have := condMutualInfo_nonneg (X := X) (Y := Y) (Z := fun ω => f (Y ω)) hP
  linarith

/-- **Data processing for the question**: an experiment teaches about a function of the
parameter at most what it teaches about the parameter. -/
theorem mutualInfo_comp_left_le (hP : IsPMF P) (f : α → δ) :
    mutualInfo P (fun ω => f (X ω)) Y ≤ mutualInfo P X Y := by
  rw [mutualInfo_comm, mutualInfo_comm (X := X)]
  exact mutualInfo_comp_right_le hP f

theorem mutualInfo_le_entropy (hP : IsPMF P) : mutualInfo P X Y ≤ entropy P X := by
  have := entropy_mono (X := fun ω => (X ω, Y ω)) (Y := Y) hP (by simp +contextual)
  unfold mutualInfo
  linarith

/-- **A question with `n` possible answers has entropy at most `log n`.** -/
theorem entropy_le_log_card [Fintype α] [Nonempty α] (hP : IsPMF P) :
    entropy P X ≤ Real.log (Fintype.card α) := by
  classical
  have hn : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : ∑ ω, P ω / cell P X ω ≤ Fintype.card α := by
    calc ∑ ω, P ω / cell P X ω = ∑ a : α, ∑ ω, if X ω = a then P ω / cell P X ω else 0 := by
          rw [sum_comm]; exact sum_congr rfl fun ω _ => by simp
      _ ≤ ∑ _a : α, 1 := sum_le_sum fun a _ => by
          by_cases h : ∃ ω₀, X ω₀ = a
          · obtain ⟨ω₀, rfl⟩ := h
            exact sum_div_cell_le ω₀
          · push Not at h
            rw [sum_eq_zero fun ω _ => ite_eq_right (h ω)]; exact zero_le_one
      _ = Fintype.card α := by simp
  have key : ∀ ω, -(P ω * Real.log (cell P X ω)) - P ω * Real.log (Fintype.card α) ≤
      P ω / cell P X ω / Fintype.card α - P ω := by
    intro ω
    rcases (hP.1 ω).eq_or_lt with h | h
    · simp [← h]
    · have hc := cell_pos (X := X) hP h
      have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hc hn))
      rw [Real.log_inv, Real.log_mul hc.ne' hn.ne'] at hl
      have h2 := mul_le_mul_of_nonneg_left hl h.le
      have e : P ω / cell P X ω / Fintype.card α = P ω * (cell P X ω * Fintype.card α)⁻¹ := by
        rw [div_div, div_eq_mul_inv]
      rw [e]
      linarith
  have hs := sum_le_sum fun ω (_ : ω ∈ univ) => key ω
  simp only [sum_sub_distrib, sum_neg_distrib, ← sum_mul, ← sum_div, hP.2, one_mul] at hs
  have h3 : (∑ ω, P ω / cell P X ω) / Fintype.card α ≤ 1 := (div_le_one hn).mpr h1
  unfold entropy
  linarith

/-- **A yes-or-no hypothesis is worth at most `log 2`**, that is one bit. -/
theorem mutualInfo_bool_le (hP : IsPMF P) (T : Ω → Bool) : mutualInfo P T Y ≤ Real.log 2 := by
  simpa using (mutualInfo_le_entropy (Y := Y) hP).trans (entropy_le_log_card (X := T) hP)

end BayesianStatistics.Design
