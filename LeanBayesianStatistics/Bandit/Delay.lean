/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Bandit.LowerBound
import LeanBayesianStatistics.Bandit.UCB

/-!
# Delayed and batched feedback

`delay lag σ` runs the policy `σ`, but in round `k` the last `lag k` rounds are not yet known.

* A constant `lag` is a fixed reporting delay.
* `batchLag B k = k % B` is play in batches of `B`: all arms of a batch are chosen with what was
  known when the batch began.

Results:

* `delayed_ucb_pulls_le`, `delayed_ucb_regret_le`, `delayed_ucb_regret_le_sqrt`: **a delay costs
  UCB1 only an additive term**, `7/2 (d + 1)` plays per arm when at most `d` rounds are unknown.
  The part that grows with `n` is the same as without delay.
* `batched_ucb_regret_le_sqrt`: the same for batches.
* `delay_regret_ge`: a loss proportional to the delay cannot be avoided.
-/

namespace BayesianStatistics.Bandit

open Finset BayesianStatistics.Finite

variable {A Y : Type*} [Fintype A] [Fintype Y]
  {σ π : List (A × Y) → A → ℝ} {l : A → Y → ℝ} {r : Y → ℝ} {lag : ℕ → ℕ}

/-- Run `σ` without the last `lag k` rounds in round `k`. -/
def delay (lag : ℕ → ℕ) (σ : List (A × Y) → A → ℝ) (h : List (A × Y)) : A → ℝ :=
  σ (h.drop (lag h.length))

/-- In batches of `B`, the rounds of the current batch are unknown. -/
def batchLag (B k : ℕ) : ℕ := k % B

omit [Fintype Y] in
theorem isPolicy_delay (hσ : IsPolicy σ) (lag : ℕ → ℕ) : IsPolicy (delay lag σ) := fun _ => hσ _

/-- The last `m` rounds do not matter for what happened before them. -/
theorem play_drop (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (F : List (A × Y) → ℝ) (j m : ℕ) :
    play π l (fun h => F (h.drop m)) (j + m) [] = play π l F j [] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, play_succ, ← ih]
    simp only [List.drop_succ_cons, round_const hπ hl]

variable [DecidableEq A]

omit [Fintype A] [Fintype Y] in
theorem pulls_le_drop_add (a : A) (m : ℕ) (h : List (A × Y)) :
    pulls a h ≤ pulls a (h.drop m) + m := by
  induction m generalizing h with
  | zero => simp
  | succ m ih =>
    cases h with
    | nil => simp [pulls]
    | cons x h =>
      have := ih h
      simp only [pulls, List.drop_succ_cons]
      split_ifs <;> omega

theorem miss_nonneg (l : A → Y → ℝ) (r : Y → ℝ) (a : A) (s : ℝ) (h : List (A × Y)) :
    0 ≤ miss l r a s h := by unfold miss; split_ifs <;> norm_num

/-- The confidence intervals known in round `k` fail rarely. -/
theorem play_miss_drop_le (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (hr : ∀ y, r y ∈ Set.Icc 0 1)
    (a : A) {s : ℝ} (hs : s ^ 2 = 1) (m k : ℕ) :
    play π l (fun h => miss l r a s (h.drop m)) k [] ≤ 1 / ((k - m : ℕ) : ℝ) ^ 3 := by
  rcases le_total m k with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [play_drop hπ hl, Nat.add_sub_cancel]
    exact play_miss_le hπ hl hr a hs j
  · refine (play_mono (G := fun _ => 0) hπ hl k [] fun h' hh => ?_).trans ?_
    · have h1 : h'.length = k := by simpa using hh
      rw [List.drop_eq_nil_of_le (h1.trans_le h)]
      simp [miss, pulls]
    · rw [play_const hπ hl]; positivity

theorem sum_one_div_cube_lag_le {d : ℕ} (hd : ∀ k, lag k ≤ d) (n : ℕ) :
    ∑ k ∈ range n, 1 / ((k - lag k : ℕ) : ℝ) ^ 3 ≤ ((d : ℝ) + 1) * (5 / 4) := by
  calc _ ≤ ∑ k ∈ range n, ∑ i ∈ range (d + 1), 1 / ((k - i : ℕ) : ℝ) ^ 3 :=
        sum_le_sum fun k _ => single_le_sum (f := fun i => 1 / ((k - i : ℕ) : ℝ) ^ 3)
          (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le (hd k)))
    _ = ∑ i ∈ range (d + 1), ∑ k ∈ range n, 1 / ((k - i : ℕ) : ℝ) ^ 3 := sum_comm
    _ ≤ ∑ i ∈ range (d + 1), (5 / 4 : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left n i))
          fun _ _ _ => by positivity).trans ?_
        rw [sum_range_add]
        have h0 : ∑ k ∈ range i, 1 / ((k - i : ℕ) : ℝ) ^ 3 = 0 := sum_eq_zero fun k hk => by
          rw [Nat.sub_eq_zero_of_le (mem_range.mp hk).le]; norm_num
        rw [h0, zero_add]
        simp only [Nat.add_sub_cancel_left]
        exact sum_one_div_cube_le n
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **UCB1 with delayed results.**  If at most `d` rounds are unknown at any time, a bad arm is
played at most `8 log n / Δ² + 7/2 (d + 1)` times on average. -/
theorem delayed_ucb_pulls_le (hσ : IsPolicy σ) (hu : IsUCB r σ) (hl : ∀ a, IsPMF (l a))
    (hr : ∀ y, r y ∈ Set.Icc 0 1) {d : ℕ} (hd : ∀ k, lag k ≤ d) {a : A} (ha : 0 < gap l r a)
    (n : ℕ) : play (delay lag σ) l (fun h => (pulls a h : ℝ)) n [] ≤
      8 * Real.log n / gap l r a ^ 2 + 7 / 2 * (d + 1) := by
  have : Nonempty A := ⟨a⟩
  have hπ := isPolicy_delay hσ lag
  obtain ⟨b, hb⟩ := exists_mean_eq_best l r
  have hg : gap l r a = mean l r b - mean l r a := by rw [gap, hb]
  set K := 8 * Real.log n / gap l r a ^ 2 with hK
  have hK0 : 0 ≤ K :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg n)) (sq_nonneg _)
  set u := ⌊K⌋₊ + 1 + d with hu'
  have h1 : play (delay lag σ) l (fun h => (late a u h : ℝ)) n [] ≤ (d + 1) * (5 / 2) := by
    rw [play_late hπ hl]
    calc _ ≤ ∑ k ∈ range n, (1 / ((k - lag k : ℕ) : ℝ) ^ 3 + 1 / ((k - lag k : ℕ) : ℝ) ^ 3) := by
          refine sum_le_sum fun k hk => ?_
          refine le_trans ?_ (add_le_add
            (play_miss_drop_le hπ hl hr a (s := 1) (by norm_num) (lag k) k)
            (play_miss_drop_le hπ hl hr b (s := -1) (by norm_num) (lag k) k))
          rw [← play_add]
          refine play_mono hπ hl k [] fun h hh => ?_
          have hk' : h.length = k := by simpa using hh
          split_ifs with hs
          · rw [mul_one, delay, hk']
            refine ucb_play_le_miss hσ hu (n := n) (sub_pos.mp (hg ▸ ha)) ?_ ?_
            · rw [List.length_drop, hk']
              exact (Nat.sub_le _ _).trans (mem_range.mp hk).le
            · rw [← hg, ← hK]
              have h2 := pulls_le_drop_add a (lag k) h
              have h3 := hd k
              exact (Nat.lt_floor_add_one K).trans_le
                (by exact_mod_cast (by omega : ⌊K⌋₊ + 1 ≤ pulls a (h.drop (lag k))))
          · rw [mul_zero]
            exact add_nonneg (miss_nonneg _ _ _ _ _) (miss_nonneg _ _ _ _ _)
      _ ≤ _ := by
          rw [sum_add_distrib]
          linarith [sum_one_div_cube_lag_le hd n]
  calc _ ≤ play (delay lag σ) l (fun h => (u : ℝ) + late a u h) n [] :=
        play_mono hπ hl n [] fun h _ => by exact_mod_cast pulls_le_add_late a u h
    _ = u + play (delay lag σ) l (fun h => (late a u h : ℝ)) n [] := by
        rw [play_add, play_const hπ hl]
    _ ≤ _ := by
        have : (u : ℝ) ≤ K + 1 + d := by
          rw [hu']; push_cast; linarith [Nat.floor_le hK0]
        linarith

/-- **The regret of UCB1 with delay**: the delay does not touch the part that grows with `n`. -/
theorem delayed_ucb_regret_le (hσ : IsPolicy σ) (hu : IsUCB r σ) (hl : ∀ a, IsPMF (l a))
    (hr : ∀ y, r y ∈ Set.Icc 0 1) {d : ℕ} (hd : ∀ k, lag k ≤ d) (n : ℕ) :
    regret (delay lag σ) l r n ≤ ∑ a with 0 < gap l r a,
      (8 * Real.log n / gap l r a + 7 / 2 * (d + 1) * gap l r a) := by
  rw [regret_eq_sum_gap (isPolicy_delay hσ lag) hl, sum_filter]
  refine sum_le_sum fun a _ => ?_
  split_ifs with ha
  · refine (mul_le_mul_of_nonneg_left (delayed_ucb_pulls_le hσ hu hl hr hd ha n) ha.le).trans_eq ?_
    field_simp
  · rw [le_antisymm (not_lt.mp ha) (gap_nonneg l r a), zero_mul]

/-- The regret of UCB1 with delay, without reference to the gaps. -/
theorem delayed_ucb_regret_le_sqrt [Nonempty A] (hσ : IsPolicy σ) (hu : IsUCB r σ)
    (hl : ∀ a, IsPMF (l a)) (hr : ∀ y, r y ∈ Set.Icc 0 1) {d : ℕ} (hd : ∀ k, lag k ≤ d) (n : ℕ) :
    regret (delay lag σ) l r n ≤
      √(8 * Fintype.card A * n * Real.log n) + 7 / 2 * (d + 1) * Fintype.card A :=
  regret_le_sqrt_of_pulls_le (isPolicy_delay hσ lag) hl hr n (by positivity) fun _ ha =>
    delayed_ucb_pulls_le hσ hu hl hr hd ha n

/-- **UCB1 in batches of `B`.** -/
theorem batched_ucb_regret_le_sqrt [Nonempty A] (hσ : IsPolicy σ) (hu : IsUCB r σ)
    (hl : ∀ a, IsPMF (l a)) (hr : ∀ y, r y ∈ Set.Icc 0 1) {B : ℕ} (hB : 0 < B) (n : ℕ) :
    regret (delay (batchLag B) σ) l r n ≤
      √(8 * Fintype.card A * n * Real.log n) + 7 / 2 * B * Fintype.card A := by
  have h := delayed_ucb_regret_le_sqrt (lag := batchLag B) (d := B - 1) hσ hu hl hr
    (fun k => Nat.le_sub_one_of_lt (Nat.mod_lt k hB)) n
  rwa [Nat.cast_sub hB, Nat.cast_one, sub_add_cancel] at h

omit [DecidableEq A] in
/-- With two or more arms, some arm has probability at most one half. -/
theorem exists_le_half {q : A → ℝ} (hq : IsPMF q) (hA : 2 ≤ Fintype.card A) : ∃ i, q i ≤ 1 / 2 := by
  by_contra hcon
  push Not at hcon
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have h1 := sum_lt_sum_of_nonempty (univ_nonempty (α := A)) fun i _ => hcon i
  rw [hq.2, sum_const, card_univ, nsmul_eq_mul] at h1
  have : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast hA
  linarith

/-- **A loss proportional to the delay is unavoidable.**  With a delay of `d` rounds, every
policy loses at least `d / 8` on some bandit. -/
theorem delay_regret_ge {σ : List (A × Bool) → A → ℝ} (hσ : IsPolicy σ)
    (hA : 2 ≤ Fintype.card A) {d n : ℕ} (hn : d ≤ n) :
    ∃ l : A → Bool → ℝ, (∀ a, IsPMF (l a)) ∧
      (d : ℝ) / 8 ≤ regret (delay (fun _ => d) σ) l coinReward n := by
  obtain ⟨i, hi⟩ := exists_le_half (hσ []) hA
  have hπ := isPolicy_delay hσ fun _ => d
  have hl : ∀ a, IsPMF (hidden (1 / 4) i a) := isPMF_hidden (by norm_num) (by norm_num) i
  refine ⟨hidden (1 / 4) i, hl, ?_⟩
  rw [regret_hidden hπ (by norm_num) (by norm_num)]
  have h1 : ∀ k ≤ d, play (delay (fun _ => d) σ) (hidden (1 / 4) i)
      (fun h => (pulls i h : ℝ)) k [] ≤ k / 2 := by
    intro k
    induction k with
    | zero => intro _; simp [play, pulls]
    | succ k ih =>
      intro hk
      rw [play_succ]
      calc _ ≤ play (delay (fun _ => d) σ) (hidden (1 / 4) i)
            (fun h => (pulls i h : ℝ) + 1 / 2) k [] := by
            refine play_mono hπ hl k [] fun h hh => ?_
            rw [round_pulls hπ hl, delay, List.drop_eq_nil_of_le (by simp at hh; omega)]
            linarith
        _ ≤ _ := by
            rw [play_add, play_const hπ hl]
            push_cast
            linarith [ih (by omega)]
  have h2 : ∀ m, play (delay (fun _ => d) σ) (hidden (1 / 4) i)
      (fun h => (pulls i h : ℝ)) (d + m) [] ≤ d / 2 + m := by
    intro m
    induction m with
    | zero => simpa using h1 d le_rfl
    | succ m ih =>
      rw [← add_assoc, play_succ]
      calc _ ≤ play (delay (fun _ => d) σ) (hidden (1 / 4) i)
            (fun h => (pulls i h : ℝ) + 1) (d + m) [] := by
            refine play_mono hπ hl _ [] fun h _ => ?_
            rw [round_pulls hπ hl]
            have : delay (fun _ => d) σ h i ≤ 1 := by
              rw [← (hπ h).2]
              exact single_le_sum (f := delay (fun _ => d) σ h) (fun a _ => (hπ h).1 a) (mem_univ i)
            linarith
        _ ≤ _ := by
            rw [play_add, play_const hπ hl]
            push_cast
            linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have := h2 m
  push_cast
  linarith

end BayesianStatistics.Bandit
