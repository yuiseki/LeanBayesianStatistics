/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Bandit.Delay

/-!
# Bandits that change over time

The result of arm `a` in round `k` has the law `l k a`.  The **dynamic regret** compares with the
best arm of each round.

* `restart W σ` forgets everything every `W` rounds and starts `σ` again.
* `restart_regret_le`: if `σ` loses at most `U` in `W` rounds on every bandit that does not
  change, then the restarted policy loses at most `M U + C W` in `M W` rounds, where `C` is the
  number of changes.  The times of the changes need not be known.
* `restart_ucb_regret_le`, `restart_delayed_ucb_regret_le`: this for UCB1, without and with
  delayed results.
* `change_regret_ge`: if the bandit may change in every round, **every policy loses a constant
  amount per round**.  So a limit on the changes is necessary.
-/

namespace BayesianStatistics.Bandit

open Finset BayesianStatistics.Finite

variable {A Y : Type*} [Fintype A] [Fintype Y]
  {π σ : List (A × Y) → A → ℝ} {l : ℕ → A → Y → ℝ} {r : Y → ℝ} {F G : List (A × Y) → ℝ}

/-- The expected value of `F` after `n` rounds from `h`, when round `k` has the law `l k`. -/
def playT (π : List (A × Y) → A → ℝ) (l : ℕ → A → Y → ℝ) (F : List (A × Y) → ℝ) :
    ℕ → List (A × Y) → ℝ
  | 0, h => F h
  | n + 1, h => ∑ a, π h a * ∑ y, l h.length a y * playT π l F n ((a, y) :: h)

/-- Without changes this is `play`. -/
theorem playT_const (l₀ : A → Y → ℝ) (F : List (A × Y) → ℝ) (n : ℕ) :
    ∀ h, playT π (fun _ => l₀) F n h = play π l₀ F n h := by
  induction n with
  | zero => exact fun h => rfl
  | succ n ih => intro h; simp only [playT, play, ih]

theorem playT_mono (hπ : IsPolicy π) (hl : ∀ k a, IsPMF (l k a)) (n : ℕ) :
    ∀ h, (∀ h', h'.length = n + h.length → F h' ≤ G h') → playT π l F n h ≤ playT π l G n h := by
  induction n with
  | zero => exact fun h hFG => hFG h (by simp)
  | succ n ih =>
    exact fun h hFG => round_mono hπ (hl _) h fun a y => ih _ fun h' hh' => hFG h' (by
      rw [hh', List.length_cons]; ring)

theorem playT_add_const (hπ : IsPolicy π) (hl : ∀ k a, IsPMF (l k a)) (c : ℝ) (n : ℕ) :
    ∀ h, playT π l (fun h => F h + c) n h = playT π l F n h + c := by
  induction n with
  | zero => exact fun h => rfl
  | succ n ih =>
    intro h; simp only [playT, ih, mul_add, sum_add_distrib, round_const hπ (hl _)]

theorem playT_const_fun (hπ : IsPolicy π) (hl : ∀ k a, IsPMF (l k a)) (c : ℝ) (n : ℕ) :
    ∀ h, playT π l (fun _ => c) n h = c := by
  induction n with
  | zero => exact fun h => rfl
  | succ n ih => intro h; simp only [playT, ih, round_const hπ (hl _)]

theorem playT_add (n : ℕ) :
    ∀ h, playT π l (fun h => F h + G h) n h = playT π l F n h + playT π l G n h := by
  induction n with
  | zero => exact fun h => rfl
  | succ n ih => intro h; simp only [playT, ih, mul_add, sum_add_distrib]

theorem playT_const_mul (c : ℝ) (n : ℕ) :
    ∀ h, playT π l (fun h => c * F h) n h = c * playT π l F n h := by
  induction n with
  | zero => exact fun h => rfl
  | succ n ih =>
    intro h
    simp only [playT, ih, mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun y _ => by ring

theorem playT_sum {ι : Type*} (s : Finset ι) (f : ι → List (A × Y) → ℝ) (n : ℕ)
    (h : List (A × Y)) : playT π l (fun h => ∑ i ∈ s, f i h) n h = ∑ i ∈ s, playT π l (f i) n h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := playT_const_mul (π := π) (l := l) (F := fun _ => 0) 0 n h
    simpa using this
  | insert i s hi ih => simp only [sum_insert hi, playT_add, ih]

theorem playT_append (m n : ℕ) :
    ∀ h, playT π l F (n + m) h = playT π l (playT π l F m) n h := by
  induction n with
  | zero => intro h; simp [playT]
  | succ n ih => intro h; rw [Nat.succ_add_eq_add_succ, Nat.add_succ]; simp only [playT, ih]

/-- The laws after the last round do not matter. -/
theorem playT_congr {l' : ℕ → A → Y → ℝ} (n : ℕ) :
    ∀ h, (∀ k < n + h.length, l k = l' k) → playT π l F n h = playT π l' F n h := by
  induction n with
  | zero => exact fun h _ => rfl
  | succ n ih =>
    intro h hk
    simp only [playT]
    rw [hk h.length (by omega)]
    exact sum_congr rfl fun a _ => congrArg _ (sum_congr rfl fun y _ => by
      rw [ih _ fun k h' => hk k (by simp at h'; omega)])

/-! ## Dynamic regret -/

/-- What `n` rounds are expected to earn less than playing the best arm of each round. -/
noncomputable def dynRegret (π : List (A × Y) → A → ℝ) (l : ℕ → A → Y → ℝ) (r : Y → ℝ) (n : ℕ) :
    ℝ :=
  ∑ k ∈ range n, best (l k) r - playT π l (total r) n []

/-- Without changes, dynamic regret is regret. -/
theorem dynRegret_const (l₀ : A → Y → ℝ) (n : ℕ) :
    dynRegret π (fun _ => l₀) r n = regret π l₀ r n := by
  simp [dynRegret, regret, playT_const]

/-- The loss of the choices in a history, each against the best arm of its round. -/
noncomputable def lossT (l : ℕ → A → Y → ℝ) (r : Y → ℝ) : List (A × Y) → ℝ
  | [] => 0
  | x :: h => lossT l r h + gap (l h.length) r x.1

theorem dynRegret_eq (hπ : IsPolicy π) (hl : ∀ k a, IsPMF (l k a)) (n : ℕ) :
    dynRegret π l r n = playT π l (lossT l r) n [] := by
  have key : ∀ n h, playT π l (lossT l r) n h + playT π l (total r) n h =
      lossT l r h + total r h + ∑ k ∈ range n, best (l (h.length + k)) r := by
    intro n
    induction n with
    | zero => intro h; simp [playT]
    | succ n ih =>
      intro h
      have e : playT π l (lossT l r) (n + 1) h + playT π l (total r) (n + 1) h =
          ∑ a, π h a * ∑ y, l h.length a y * (lossT l r ((a, y) :: h) + total r ((a, y) :: h) +
            ∑ k ∈ range n, best (l (((a, y) :: h).length + k)) r) := by
        simp only [← ih, mul_add, sum_add_distrib, playT]
      have e2 : ∀ a, ∑ y, l h.length a y * (lossT l r ((a, y) :: h) + total r ((a, y) :: h) +
            ∑ k ∈ range n, best (l (((a, y) :: h).length + k)) r) =
          lossT l r h + total r h + best (l h.length) r +
            ∑ k ∈ range n, best (l (h.length + 1 + k)) r := by
        intro a
        have e3 : ∀ y, l h.length a y * (lossT l r ((a, y) :: h) + total r ((a, y) :: h) +
            ∑ k ∈ range n, best (l (((a, y) :: h).length + k)) r) =
            l h.length a y * (lossT l r h + total r h + gap (l h.length) r a +
              ∑ k ∈ range n, best (l (h.length + 1 + k)) r) + l h.length a y * r y := fun y => by
          simp only [lossT, total, List.map_cons, List.sum_cons, List.length_cons]
          ring
        simp only [e3, sum_add_distrib, ← sum_mul, (hl _ a).2, one_mul]
        rw [show ∑ y, l h.length a y * r y = mean (l h.length) r a from rfl, gap]
        ring
      rw [e]
      simp only [e2, ← sum_mul, (hπ h).2, one_mul]
      rw [sum_range_succ']
      simp only [add_zero, add_assoc, add_comm 1]
      ring
  have := key n []
  simp only [lossT, total, List.map_nil, List.sum_nil, List.length_nil, zero_add] at this
  rw [dynRegret, ← this, show total r = fun h : List (A × Y) => (h.map fun x => r x.2).sum from rfl]
  ring

/-! ## Forgetting and starting again -/

/-- Every `W` rounds, forget everything and start `σ` again. -/
def restart (W : ℕ) (σ : List (A × Y) → A → ℝ) (h : List (A × Y)) : A → ℝ :=
  σ (h.take (h.length % W))

omit [Fintype Y] in
theorem isPolicy_restart (hσ : IsPolicy σ) (W : ℕ) : IsPolicy (restart W σ) := fun _ => hσ _

/-- The bandit does not change during block `m`. -/
def Steady (l : ℕ → A → Y → ℝ) (W m : ℕ) : Prop := ∀ k < W, l (m * W + k) = l (m * W)

/-- During a steady block, the restarted policy is `σ` on a bandit that does not change. -/
theorem playT_restart_steady (hσ : IsPolicy σ) (hl : ∀ k a, IsPMF (l k a)) {W m : ℕ} (hs : Steady l W m) {h : List (A × Y)}
    (hh : h.length = m * W) (j : ℕ) : ∀ h₁ : List (A × Y), h₁.length + j = W →
    playT (restart W σ) l (lossT l r) j (h₁ ++ h) =
      play σ (l (m * W)) (loss (l (m * W)) r) j h₁ +
        lossT l r h := by
  have hloss : ∀ h₁ : List (A × Y), h₁.length ≤ W → lossT l r (h₁ ++ h) =
      loss (l (m * W)) r h₁ + lossT l r h := by
    intro h₁
    induction h₁ with
    | nil => intro _; simp [loss]
    | cons x h₁ ih =>
      intro hW
      simp only [List.length_cons] at hW
      simp only [loss] at ih ⊢
      simp only [List.cons_append, lossT, List.map_cons, List.sum_cons, ih (by omega)]
      rw [List.length_append, hh, add_comm h₁.length, hs _ (by omega)]
      ring
  induction j with
  | zero => intro h₁ h1; simpa [playT, play] using hloss h₁ (by omega)
  | succ j ih =>
    intro h₁ h1
    have e1 : restart W σ (h₁ ++ h) = σ h₁ := by
      rw [restart, List.length_append, hh, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
        List.take_left]
    have e2 : l (h₁ ++ h).length = l (m * W) := by
      rw [List.length_append, hh, add_comm, hs _ (by omega)]
    have e3 : ∀ a y, playT (restart W σ) l (lossT l r) j ((a, y) :: (h₁ ++ h)) =
        play σ (l (m * W)) (loss (l (m * W)) r) j ((a, y) :: h₁) + lossT l r h := fun a y =>
      ih ((a, y) :: h₁) (by simp only [List.length_cons]; omega)
    simp only [playT, play, e1, e2, e3, mul_add, sum_add_distrib, round_const hσ (hl _)]

/-- No block loses more than its length. -/
theorem playT_lossT_le [Nonempty A] (hπ : IsPolicy π) (hl : ∀ k a, IsPMF (l k a))
    (hr : ∀ y, r y ∈ Set.Icc 0 1) (n : ℕ) :
    ∀ h, playT π l (lossT l r) n h ≤ lossT l r h + n := by
  induction n with
  | zero => intro h; simp [playT]
  | succ n ih =>
    intro h
    refine (round_mono hπ (hl _) h fun a y => (ih _).trans
      (?_ : _ ≤ lossT l r h + (n + 1 : ℕ))).trans_eq (round_const hπ (hl _) h _)
    have := gap_le_one (hl h.length) hr a
    simp only [lossT]
    push_cast
    linarith

open scoped Classical in
/-- A steady block costs what `σ` loses on a bandit that does not change, any other block at most
its length. -/
theorem restart_regret_le_blocks [Nonempty A] (hσ : IsPolicy σ) (hl : ∀ k a, IsPMF (l k a))
    (hr : ∀ y, r y ∈ Set.Icc 0 1) {W : ℕ} {U : ℝ}
    (hU : ∀ l₀ : A → Y → ℝ, (∀ a, IsPMF (l₀ a)) → regret σ l₀ r W ≤ U) (M : ℕ) :
    dynRegret (restart W σ) l r (M * W) ≤
      ∑ m ∈ range M, if Steady l W m then U else (W : ℝ) := by
  have hπ := isPolicy_restart hσ W
  rw [dynRegret_eq hπ hl]
  induction M with
  | zero => simp [playT, lossT]
  | succ M ih =>
    rw [Nat.succ_mul, playT_append, sum_range_succ]
    refine le_trans ?_ (add_le_add_left ih _)
    rw [← playT_add_const hπ hl]
    refine playT_mono hπ hl _ [] fun h hh => ?_
    have hh' : h.length = M * W := by simpa using hh
    split_ifs with hs
    · have h1 := playT_restart_steady (r := r) hσ hl hs hh' W [] (by simp)
      rw [List.nil_append] at h1
      rw [h1, ← regret_eq_play_loss hσ (hl _), add_comm]
      exact add_le_add_right (hU _ (hl _)) _
    · exact playT_lossT_le hπ hl hr W h

open scoped Classical in
/-- How often the bandit changes in the first `n` rounds. -/
noncomputable def changes (l : ℕ → A → Y → ℝ) (n : ℕ) : ℕ := #{k ∈ range n | l (k + 1) ≠ l k}

open scoped Classical in
/-- Every block that is not steady contains a change. -/
theorem card_not_steady_le (l : ℕ → A → Y → ℝ) (W M : ℕ) :
    #{m ∈ range M | ¬ Steady l W m} ≤ changes l (M * W) := by
  refine (card_le_card fun m hm => ?_).trans (card_image_le (f := fun k => k / W))
  obtain ⟨hm, hs⟩ := mem_filter.mp hm
  by_contra hcon
  refine hs fun k => ?_
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [← ih (by omega)]
    by_contra hne
    refine hcon (mem_image.mpr ⟨m * W + k, mem_filter.mpr ⟨mem_range.mpr ?_, hne⟩, ?_⟩)
    · calc m * W + k < m * W + W := by omega
        _ = (m + 1) * W := by ring
        _ ≤ M * W := Nat.mul_le_mul_right _ (mem_range.mp hm)
    · rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

/-- **Restarting copes with changes at unknown times.**  If `σ` loses at most `U` in `W` rounds on
every bandit that does not change, then in `M` blocks of `W` rounds the restarted policy loses at
most `M U` plus `W` for each change. -/
theorem restart_regret_le [Nonempty A] (hσ : IsPolicy σ) (hl : ∀ k a, IsPMF (l k a))
    (hr : ∀ y, r y ∈ Set.Icc 0 1) {W : ℕ} {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ l₀ : A → Y → ℝ, (∀ a, IsPMF (l₀ a)) → regret σ l₀ r W ≤ U) (M : ℕ) :
    dynRegret (restart W σ) l r (M * W) ≤ M * U + changes l (M * W) * W := by
  classical
  refine (restart_regret_le_blocks hσ hl hr hU M).trans ?_
  calc _ ≤ ∑ m ∈ range M, (U + if ¬ Steady l W m then (W : ℝ) else 0) := by
        refine sum_le_sum fun m _ => ?_
        by_cases hs : Steady l W m <;> simp [hs, hU0]
    _ = M * U + #{m ∈ range M | ¬ Steady l W m} * W := by
        rw [sum_add_distrib, ← sum_filter]; simp
    _ ≤ _ := by
        have : (#{m ∈ range M | ¬ Steady l W m} : ℝ) ≤ changes l (M * W) := by
          exact_mod_cast card_not_steady_le l W M
        gcongr

variable [DecidableEq A]

/-- **UCB1 with restarts on a bandit that changes.** -/
theorem restart_ucb_regret_le [Nonempty A] (hσ : IsPolicy σ) (hu : IsUCB r σ)
    (hl : ∀ k a, IsPMF (l k a)) (hr : ∀ y, r y ∈ Set.Icc 0 1) (W M : ℕ) :
    dynRegret (restart W σ) l r (M * W) ≤
      M * (√(8 * Fintype.card A * W * Real.log W) + 7 / 2 * Fintype.card A) +
        changes l (M * W) * W :=
  restart_regret_le hσ hl hr (by positivity) (fun _ hl₀ => ucb_regret_le_sqrt hσ hu hl₀ hr W) M

/-- **UCB1 with restarts, when the bandit changes and the results arrive late.** -/
theorem restart_delayed_ucb_regret_le [Nonempty A] (hσ : IsPolicy σ) (hu : IsUCB r σ)
    (hl : ∀ k a, IsPMF (l k a)) (hr : ∀ y, r y ∈ Set.Icc 0 1) {lag : ℕ → ℕ} {d : ℕ}
    (hd : ∀ k, lag k ≤ d) (W M : ℕ) :
    dynRegret (restart W (delay lag σ)) l r (M * W) ≤
      M * (√(8 * Fintype.card A * W * Real.log W) + 7 / 2 * (d + 1) * Fintype.card A) +
        changes l (M * W) * W :=
  restart_regret_le (isPolicy_delay hσ lag) hl hr (by positivity)
    (fun _ hl₀ => delayed_ucb_regret_le_sqrt hσ hu hl₀ hr hd W) M

/-! ## Without a limit on the changes -/

omit [DecidableEq A] in
theorem lossT_congr {l' : ℕ → A → Y → ℝ} : ∀ h : List (A × Y), (∀ k < h.length, l k = l' k) →
    lossT l r h = lossT l' r h := by
  intro h
  induction h with
  | nil => exact fun _ => rfl
  | cons x h ih =>
    intro hk
    simp only [List.length_cons] at hk
    rw [lossT, lossT, ih fun k h' => hk k (by omega), hk h.length (by omega)]

/-- **If the bandit may change in every round, every policy loses a constant amount per round.** -/
theorem change_regret_ge {π : List (A × Bool) → A → ℝ} (hπ : IsPolicy π)
    (hA : 2 ≤ Fintype.card A) (n : ℕ) :
    ∃ l : ℕ → A → Bool → ℝ, (∀ k a, IsPMF (l k a)) ∧ (n : ℝ) / 8 ≤ dynRegret π l coinReward n := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hl : ∀ (i : ℕ → A) k a, IsPMF (hidden (1 / 4) (i k) a) := fun i k a =>
    isPMF_hidden (by norm_num) (by norm_num) (i k) a
  suffices h : ∃ i : ℕ → A, (n : ℝ) / 8 ≤ playT π (fun k => hidden (1 / 4) (i k))
      (lossT (fun k => hidden (1 / 4) (i k)) coinReward) n [] by
    obtain ⟨i, hi⟩ := h
    exact ⟨_, hl i, hi.trans_eq (dynRegret_eq hπ (hl i) n).symm⟩
  induction n with
  | zero => exact ⟨fun _ => Classical.arbitrary A, by simp [playT, lossT]⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := ih
    set l := fun k => hidden (1 / 4) (i k) with hld
    -- the arm that the policy chooses with probability at most one half in the next round
    obtain ⟨j, hj⟩ := exists_le_half (q := fun a => playT π l (fun h => π h a) n []) ⟨fun a =>
      (playT_const_fun hπ (hl i) 0 n []).symm.trans_le
        (playT_mono hπ (hl i) n [] fun h _ => (hπ h).1 a), by
      rw [← playT_sum]
      simp only [(hπ _).2]
      exact playT_const_fun hπ (hl i) 1 n []⟩ hA
    refine ⟨Function.update i n j, ?_⟩
    set l' := fun k => hidden (1 / 4) (Function.update i n j k) with hld'
    have hll : ∀ k < n, l' k = l k := fun k hk => by
      simp [hld, hld', Function.update_of_ne hk.ne]
    rw [playT_append, playT_congr (l' := l) n [] fun k hk => hll k (by simpa using hk)]
    calc ((n + 1 : ℕ) : ℝ) / 8 ≤ playT π l (lossT l coinReward) n [] +
          (1 / 4 + -(1 / 4) * playT π l (fun h => π h j) n []) := by
          push_cast; linarith
      _ = playT π l (fun h => lossT l coinReward h + (1 / 4 + -(1 / 4) * π h j)) n [] := by
          rw [playT_add, playT_add, playT_const_fun hπ (hl i), playT_const_mul]
      _ ≤ _ := by
          refine playT_mono hπ (hl i) n [] fun h hh => le_of_eq ?_
          have hh' : h.length = n := by simpa using hh
          have e : l' h.length = hidden (1 / 4) j := by simp [hld', hh']
          have hj' : ∀ a, IsPMF (hidden (1 / 4) j a) :=
            isPMF_hidden (by norm_num) (by norm_num) j
          simp only [playT, lossT, e, gap_hidden (by norm_num : (0 : ℝ) ≤ 1 / 4)]
          rw [lossT_congr (l' := l) h fun k hk => hll k (hh' ▸ hk)]
          have e2 : ∀ a, ∑ y, hidden (1 / 4) j a y *
              (lossT l coinReward h + (1 / 4 - if a = j then 1 / 4 else 0)) =
              lossT l coinReward h + 1 / 4 - if a = j then 1 / 4 else 0 := fun a => by
            rw [← sum_mul, (hj' a).2]; ring
          simp only [e2, mul_sub, sum_sub_distrib, ← sum_mul, (hπ h).2, mul_ite, mul_zero,
            sum_ite_eq', mem_univ, ite_true]
          ring

end BayesianStatistics.Bandit
