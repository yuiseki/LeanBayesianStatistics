/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Bandit.Play

/-!
# Playing the arm with the best average so far fails

One arm always gives `1/2`.  The other gives `1` with probability `3/4` and `0` otherwise, so it is
better.  A greedy player tries both and then plays the arm with the larger average.  With
probability `1/4` the better arm fails at its only trial; it is then never played again.

`greedy_regret_ge`: the regret is at least `(n - 2) / 16`, a constant loss in every round, whereas
the regret of UCB1 grows like `log n` (`Bandit/UCB.lean`).
-/

namespace BayesianStatistics.Counterexamples

open Finset BayesianStatistics.Finite BayesianStatistics.Bandit

/-- The results `0`, `1`, `2` are worth `0`, `1/2`, `1`. -/
noncomputable def halfReward (y : Fin 3) : ℝ := y / 2

/-- Arm `true` is good but uncertain, arm `false` always gives `1/2`. -/
noncomputable def sureOrRisky (a : Bool) : Fin 3 → ℝ := if a then ![1 / 4, 0, 3 / 4] else ![0, 1, 0]

/-- A greedy policy chooses arms not played yet or, when there are none, arms with the largest
average. -/
def IsGreedy (π : List (Bool × Fin 3) → Bool → ℝ) : Prop :=
  ∀ h a, 0 < π h a → pulls a h = 0 ∨ ∀ b, 0 < pulls b h ∧
    earned halfReward b h / pulls b h ≤ earned halfReward a h / pulls a h

theorem isPMF_sureOrRisky (a : Bool) : IsPMF (sureOrRisky a) := by
  cases a
  · exact ⟨fun y => by fin_cases y <;> simp [sureOrRisky], by simp [sureOrRisky, Fin.sum_univ_three]⟩
  · exact ⟨fun y => by fin_cases y <;> norm_num [sureOrRisky],
      by norm_num [sureOrRisky, Fin.sum_univ_three]⟩

theorem mean_sureOrRisky (a : Bool) : mean sureOrRisky halfReward a = if a then 3 / 4 else 1 / 2 := by
  cases a <;> norm_num [mean, sureOrRisky, halfReward, Fin.sum_univ_three]

theorem best_sureOrRisky : best sureOrRisky halfReward = 3 / 4 := by
  refine le_antisymm (ciSup_le fun a => ?_) ?_
  · rw [mean_sureOrRisky]; split_ifs <;> norm_num
  · refine le_trans (le_of_eq ?_) (mean_le_best _ _ true)
    simp [mean_sureOrRisky]

/-- The better arm has failed whenever it was tried, and the other arm was tried too. -/
def Stuck (h : List (Bool × Fin 3)) : Prop :=
  0 < pulls true h ∧ earned halfReward true h = 0 ∧ 0 < pulls false h ∧
    earned halfReward false h = pulls false h / 2

variable {π : List (Bool × Fin 3) → Bool → ℝ}

/-- An arm that a greedy policy never chooses leaves all the probability to the other one. -/
theorem prob_eq_one (hπ : IsPolicy π) {h : List (Bool × Fin 3)} {a : Bool} (ha : ¬ 0 < π h (!a)) :
    π h a = 1 := by
  have h1 := (hπ h).2
  have h2 := le_antisymm (not_lt.mp ha) ((hπ h).1 _)
  rw [Fintype.sum_bool] at h1
  cases a <;> simp_all

/-- Once stuck, a greedy policy never plays the better arm again. -/
theorem play_of_stuck (hπ : IsPolicy π) (hg : IsGreedy π) (n : ℕ) : ∀ h, Stuck h →
    play π sureOrRisky (fun h => (pulls false h : ℝ)) n h = pulls false h + n := by
  induction n with
  | zero => intro h _; simp [play]
  | succ n ih =>
    intro h hs
    obtain ⟨h1, h2, h3, h4⟩ := hs
    have hp : (0 : ℝ) < pulls false h := by exact_mod_cast h3
    have hf : π h false = 1 := prob_eq_one hπ fun ht => by
      have h5 := (((hg h true ht).resolve_left h1.ne') false).2
      rw [h2, h4, zero_div, div_div, mul_comm, ← div_div, div_self hp.ne'] at h5
      norm_num at h5
    have ht : π h true = 0 := by
      have := (hπ h).2
      rw [Fintype.sum_bool, hf] at this
      linarith
    have hs' : Stuck ((false, 1) :: h) := by
      refine ⟨by simpa [pulls] using h1, by simpa [earned] using h2, by simp [pulls], ?_⟩
      simp only [earned, pulls, h4, halfReward, ite_true]
      push_cast
      norm_num
      ring
    rw [play, Fintype.sum_bool, ht, hf, zero_mul, zero_add, one_mul,
      Fin.sum_univ_three, ih _ hs']
    simp [sureOrRisky, pulls]
    ring

/-- With probability at least `1/4` a greedy policy is stuck after two rounds. -/
theorem play_pulls_ge (hπ : IsPolicy π) (hg : IsGreedy π) (n : ℕ) :
    (n : ℝ) / 4 ≤ play π sureOrRisky (fun h => (pulls false h : ℝ)) (n + 2) [] := by
  set V := play π sureOrRisky (fun h => (pulls false h : ℝ)) with hV
  have h0 : ∀ m h, 0 ≤ V m h := fun m h =>
    play_nonneg hπ isPMF_sureOrRisky (fun h => Nat.cast_nonneg _) m h
  have hstuck : ∀ h, Stuck h → (n : ℝ) ≤ V n h := fun h hs => by
    rw [hV, play_of_stuck hπ hg n h hs]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  -- the second round tries the arm that was not tried in the first
  have hsecond : ∀ a y, π [(a, y)] (!a) = 1 := fun a y => prob_eq_one hπ fun hp => by
    rw [Bool.not_not] at hp
    rcases hg _ _ hp with h1 | h1
    · simp [pulls] at h1
    · have := (h1 (!a)).1
      cases a <;> simp [pulls] at this
  have hV2 : ∀ a y, V (n + 1) [(a, y)] = ∑ z, sureOrRisky (!a) z * V n [(!a, z), (a, y)] := by
    intro a y
    have h1 := hsecond a y
    have h2 := (hπ [(a, y)]).2
    rw [Fintype.sum_bool] at h2
    rw [hV, play, Fintype.sum_bool]
    cases a
    · rw [Bool.not_false] at h1 ⊢
      rw [h1, show π [(false, y)] false = 0 by linarith]; simp
    · rw [Bool.not_true] at h1 ⊢
      rw [h1, show π [(true, y)] true = 0 by linarith]; simp
  have s1 := hstuck [(false, 1), (true, 0)] (by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pulls, earned, halfReward])
  have s2 := hstuck [(true, 0), (false, 1)] (by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pulls, earned, halfReward])
  have b1 : (n : ℝ) / 4 ≤ ∑ y, sureOrRisky true y * V (n + 1) [(true, y)] := by
    have := h0 (n + 1) [(true, 2)]
    rw [Fin.sum_univ_three, hV2 true 0, Fin.sum_univ_three]
    simp [sureOrRisky]
    linarith
  have b2 : (n : ℝ) / 4 ≤ ∑ y, sureOrRisky false y * V (n + 1) [(false, y)] := by
    have := h0 n [(true, 2), (false, 1)]
    rw [Fin.sum_univ_three, hV2 false 1, Fin.sum_univ_three (f := fun z => _ * V n _)]
    simp [sureOrRisky]
    linarith
  have hsum := (hπ []).2
  rw [Fintype.sum_bool] at hsum
  have e : V (n + 2) [] = π [] true * ∑ y, sureOrRisky true y * V (n + 1) [(true, y)] +
      π [] false * ∑ y, sureOrRisky false y * V (n + 1) [(false, y)] := by
    rw [hV, play, Fintype.sum_bool]
  rw [e]
  calc (n : ℝ) / 4 = π [] true * (n / 4) + π [] false * (n / 4) := by rw [← add_mul, hsum, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left b1 ((hπ []).1 _))
      (mul_le_mul_of_nonneg_left b2 ((hπ []).1 _))

/-- **A greedy policy loses a constant amount in every round**, however long it plays. -/
theorem greedy_regret_ge (hπ : IsPolicy π) (hg : IsGreedy π) (n : ℕ) :
    ((n : ℝ) - 2) / 16 ≤ regret π sureOrRisky halfReward n := by
  rcases lt_or_ge n 2 with hn | hn
  · have h1 : (n : ℝ) ≤ 2 := by exact_mod_cast hn.le
    linarith [regret_nonneg (r := halfReward) hπ isPMF_sureOrRisky n]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := play_pulls_ge hπ hg m
  rw [regret_eq_sum_gap hπ isPMF_sureOrRisky, Fintype.sum_bool]
  simp only [gap, best_sureOrRisky, mean_sureOrRisky, ite_true, Bool.false_eq_true, ite_false]
  push_cast
  linarith

end BayesianStatistics.Counterexamples
