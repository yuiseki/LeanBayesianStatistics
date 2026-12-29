/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Bandit.Play

/-!
# UCB1: optimism in the face of uncertainty

UCB1 plays every arm once and then an arm with the largest upper confidence bound: the average of
its rewards plus `√(2 log k / s)`, where `k` is the number of rounds so far and `s` the number of
plays of the arm.

* `ucb_pulls_le`: an arm that is worse than the best by `Δ` is played at most
  `8 log n / Δ² + 7/2` times on average.
* `ucb_regret_le`: the regret grows only like `log n`.
* `ucb_regret_le_sqrt`: the regret is at most `√(8 |A| n log n) + 7/2 |A|`, whatever the gaps.

The algorithm needs no prior and no knowledge of `n`.  The bounds hold for each parameter, not
only on average over a prior.  The proof follows Auer, Cesa-Bianchi and Fischer (2002).
-/

namespace BayesianStatistics.Bandit

open Finset BayesianStatistics.Finite

variable {A Y : Type*} [Fintype A] [Fintype Y] [DecidableEq A]
  {π : List (A × Y) → A → ℝ} {l : A → Y → ℝ} {r : Y → ℝ}

/-- The width of the confidence interval after `s` plays in `k` rounds. -/
noncomputable def width (k s : ℕ) : ℝ := √(2 * Real.log k / s)

/-- The upper confidence bound of an arm. -/
noncomputable def ucbIndex (r : Y → ℝ) (a : A) (h : List (A × Y)) : ℝ :=
  earned r a h / pulls a h + width h.length (pulls a h)

/-- `π` follows UCB1: it chooses arms not played yet, or, when there are none, arms with the
largest upper confidence bound.  Ties may be broken in any way. -/
def IsUCB (r : Y → ℝ) (π : List (A × Y) → A → ℝ) : Prop :=
  ∀ h a, 0 < π h a → pulls a h = 0 ∨ ∀ b, 0 < pulls b h ∧ ucbIndex r b h ≤ ucbIndex r a h

open scoped Classical in
/-- The confidence interval of `a` fails on the side `σ = ±1`. -/
noncomputable def miss (l : A → Y → ℝ) (r : Y → ℝ) (a : A) (σ : ℝ) (h : List (A × Y)) : ℝ :=
  if 0 < pulls a h ∧ pulls a h * width h.length (pulls a h) ≤
    σ * (earned r a h - pulls a h * mean l r a) then 1 else 0

/-- **The confidence intervals fail rarely**: after `k` rounds with probability at most
`1 / k³`, on each side. -/
theorem play_miss_le (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (hr : ∀ y, r y ∈ Set.Icc 0 1)
    (a : A) {σ : ℝ} (hσ : σ ^ 2 = 1) (k : ℕ) :
    play π l (miss l r a σ) k [] ≤ 1 / (k : ℝ) ^ 3 := by
  classical
  calc _ ≤ play π l (fun h => ∑ s ∈ Icc 1 k, if pulls a h = s ∧ s * width k s ≤
        σ * (earned r a h - s * mean l r a) then (1 : ℝ) else 0) k [] := by
        refine play_mono hπ hl k [] fun h hh => ?_
        have hk : h.length = k := by simpa using hh
        unfold miss
        split_ifs with hm
        · rw [hk] at hm
          refine le_trans (le_of_eq ?_) (single_le_sum (fun s _ => by positivity)
            (mem_Icc.mpr ⟨hm.1, hk ▸ pulls_le_length a h⟩))
          rw [ite_eq_left ⟨rfl, hm.2⟩]
        · positivity
    _ ≤ ∑ s ∈ Icc 1 k, 1 / (k : ℝ) ^ 4 := by
        rw [play_sum]
        refine sum_le_sum fun s hs => ?_
        obtain ⟨h1, h2⟩ := mem_Icc.mp hs
        have hs0 : (0 : ℝ) < s := by exact_mod_cast h1
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h1.trans h2
        refine (play_deviation_le hπ hl hr a hσ (c := width k s) (Real.sqrt_nonneg _) s k).trans_eq ?_
        have hlog := Real.log_nonneg hk1
        rw [width, Real.sq_sqrt (by positivity), show -(2 * (s : ℝ) * (2 * Real.log k / s)) =
          -((4 : ℕ) * Real.log k) by field_simp; norm_num; ring, Real.exp_neg, ← Real.log_pow,
          Real.exp_log (by positivity), one_div]
    _ = _ := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have : (k : ℝ) ≠ 0 := by positivity
          simp only [add_tsub_cancel_right]
          field_simp

/-- **Why UCB1 stops playing a bad arm.**  If a bad arm is played although it was played often,
then a confidence interval has failed. -/
theorem ucb_play_le_miss (hπ : IsPolicy π) (hu : IsUCB r π) {a b : A} {n : ℕ}
    (hab : mean l r a < mean l r b) {h : List (A × Y)} (hn : h.length ≤ n)
    (hs : 8 * Real.log n / (mean l r b - mean l r a) ^ 2 < pulls a h) :
    π h a ≤ miss l r a 1 h + miss l r b (-1) h := by
  have hm : ∀ c σ, 0 ≤ miss l r c σ h := fun c σ => by unfold miss; split_ifs <;> norm_num
  rcases ((hπ h).1 a).eq_or_lt with h0 | h0
  · rw [← h0]; exact add_nonneg (hm _ _) (hm _ _)
  have h1 : π h a ≤ 1 := by
    rw [← (hπ h).2]; exact single_le_sum (f := π h) (fun a _ => (hπ h).1 a) (mem_univ a)
  have hΔ : 0 < mean l r b - mean l r a := sub_pos.mpr hab
  have hpa : 0 < pulls a h := by
    have : (0 : ℝ) < pulls a h := lt_of_le_of_lt
      (div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg n)) (sq_nonneg _)) hs
    exact_mod_cast this
  have hu' := (hu h a h0).resolve_left hpa.ne'
  have hpb := (hu' b).1
  have hi := (hu' b).2
  have ha' : (0 : ℝ) < pulls a h := by exact_mod_cast hpa
  have hb' : (0 : ℝ) < pulls b h := by exact_mod_cast hpb
  by_contra hcon
  have hA : ¬ (0 < pulls a h ∧ pulls a h * width h.length (pulls a h) ≤
      1 * (earned r a h - pulls a h * mean l r a)) := fun hc => hcon (by
    have : miss l r a 1 h = 1 := ite_eq_left hc
    linarith [hm b (-1)])
  have hB : ¬ (0 < pulls b h ∧ pulls b h * width h.length (pulls b h) ≤
      -1 * (earned r b h - pulls b h * mean l r b)) := fun hc => hcon (by
    have : miss l r b (-1) h = 1 := ite_eq_left hc
    linarith [hm a 1])
  have hA' := not_le.mp fun hc => hA ⟨hpa, hc⟩
  have hB' := not_le.mp fun hc => hB ⟨hpb, hc⟩
  -- both intervals hold: the bound of `b` is above its mean, that of `a` below its mean plus twice
  -- the width
  have h2 : earned r a h / pulls a h < mean l r a + width h.length (pulls a h) := by
    rw [div_lt_iff₀ ha']; linarith
  have h3 : mean l r b - width h.length (pulls b h) < earned r b h / pulls b h := by
    rw [lt_div_iff₀ hb']; linarith
  have h4 : 2 * width h.length (pulls a h) < mean l r b - mean l r a := by
    have hlen : (0 : ℝ) < h.length := by exact_mod_cast hpa.trans_le (pulls_le_length a h)
    have hlog : Real.log h.length ≤ Real.log n :=
      Real.log_le_log hlen (by exact_mod_cast hn)
    rw [div_lt_iff₀ (by positivity)] at hs
    have h5 : width h.length (pulls a h) < (mean l r b - mean l r a) / 2 := by
      rw [width, Real.sqrt_lt' (by linarith), div_lt_iff₀ ha']
      linarith
    linarith
  unfold ucbIndex at hi
  linarith

/-- How often `a` was played after it had already been played `u` times. -/
def late (a : A) (u : ℕ) : List (A × Y) → ℕ
  | [] => 0
  | x :: h => late a u h + if x.1 = a ∧ u ≤ pulls a h then 1 else 0

omit [Fintype A] [Fintype Y] in
theorem pulls_le_add_late (a : A) (u : ℕ) (h : List (A × Y)) : pulls a h ≤ u + late a u h := by
  induction h with
  | nil => simp [pulls]
  | cons x h ih =>
    simp only [pulls, late]
    by_cases hx : x.1 = a <;> by_cases hu : u ≤ pulls a h <;> simp only [hx, hu, true_and,
      false_and, ite_true, ite_false] <;> omega

theorem play_late (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (a : A) (u n : ℕ) :
    play π l (fun h => (late a u h : ℝ)) n [] =
      ∑ k ∈ range n, play π l (fun h => π h a * if u ≤ pulls a h then 1 else 0) k [] := by
  induction n with
  | zero => simp [play, late]
  | succ n ih =>
    rw [sum_range_succ, ← ih, play_succ, ← play_add]
    congr 1
    funext h
    simp only [late, Nat.cast_add, mul_add, sum_add_distrib, round_const hπ hl]
    congr 1
    by_cases hu : u ≤ pulls a h <;> simp [hu, (hl _).2]

theorem sum_one_div_cube_le (n : ℕ) : ∑ k ∈ range n, 1 / (k : ℝ) ^ 3 ≤ 5 / 4 := by
  have h : ∀ n : ℕ, ∑ k ∈ range (n + 2), 1 / (k : ℝ) ^ 3 ≤
      5 / 4 - 1 / (2 * ((n + 1 : ℝ) * (n + 2))) := by
    intro n
    induction n with
    | zero => norm_num [sum_range_succ]
    | succ n ih =>
      rw [sum_range_succ]
      have h1 : 1 / ((n + 2 : ℕ) : ℝ) ^ 3 ≤ 1 / (2 * ((n + 1 : ℝ) * (n + 2))) -
          1 / (2 * ((n + 2 : ℝ) * (n + 3))) := by
        have e : 1 / (2 * ((n + 1 : ℝ) * (n + 2))) - 1 / (2 * ((n + 2 : ℝ) * (n + 3))) =
            1 / ((n + 1) * (n + 2) * (n + 3)) := by field_simp; ring
        rw [e]
        push_cast
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      push_cast at h1 ⊢
      have e2 : ((n : ℝ) + 1 + 1) * (n + 1 + 2) = (n + 2) * (n + 3) := by ring
      rw [e2]
      linarith
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right n 2))
    fun _ _ _ => by positivity).trans ((h n).trans ?_)
  have : (0 : ℝ) ≤ 1 / (2 * ((n + 1 : ℝ) * (n + 2))) := by positivity
  linarith

/-- **UCB1 rarely plays a bad arm**: at most `8 log n / Δ² + 7/2` times on average, where `Δ` is
the gap to the best arm. -/
theorem ucb_pulls_le (hπ : IsPolicy π) (hu : IsUCB r π) (hl : ∀ a, IsPMF (l a))
    (hr : ∀ y, r y ∈ Set.Icc 0 1) {a : A} (ha : 0 < gap l r a) (n : ℕ) :
    play π l (fun h => (pulls a h : ℝ)) n [] ≤ 8 * Real.log n / gap l r a ^ 2 + 7 / 2 := by
  have : Nonempty A := ⟨a⟩
  obtain ⟨b, hb⟩ := exists_mean_eq_best l r
  have hg : gap l r a = mean l r b - mean l r a := by rw [gap, hb]
  set K := 8 * Real.log n / gap l r a ^ 2 with hK
  have hK0 : 0 ≤ K :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg n)) (sq_nonneg _)
  set u := ⌊K⌋₊ + 1 with hu'
  have h1 : play π l (fun h => (late a u h : ℝ)) n [] ≤ 5 / 2 := by
    rw [play_late hπ hl]
    calc _ ≤ ∑ k ∈ range n, (1 / (k : ℝ) ^ 3 + 1 / (k : ℝ) ^ 3) := by
          refine sum_le_sum fun k hk => ?_
          refine le_trans ?_ (add_le_add (play_miss_le hπ hl hr a (σ := 1) (by norm_num) k)
            (play_miss_le hπ hl hr b (σ := -1) (by norm_num) k))
          rw [← play_add]
          refine play_mono hπ hl k [] fun h hh => ?_
          have hk' : h.length = k := by simpa using hh
          split_ifs with hs
          · rw [mul_one]
            refine ucb_play_le_miss hπ hu (n := n) (sub_pos.mp (hg ▸ ha))
              (hk' ▸ (mem_range.mp hk).le) ?_
            rw [← hg, ← hK]
            exact (Nat.lt_floor_add_one K).trans_le (by exact_mod_cast hs)
          · rw [mul_zero]
            unfold miss
            split_ifs <;> norm_num
      _ ≤ 5 / 2 := by
          rw [sum_add_distrib]
          linarith [sum_one_div_cube_le n]
  calc _ ≤ play π l (fun h => (u : ℝ) + late a u h) n [] :=
        play_mono hπ hl n [] fun h _ => by exact_mod_cast pulls_le_add_late a u h
    _ = u + play π l (fun h => (late a u h : ℝ)) n [] := by rw [play_add, play_const hπ hl]
    _ ≤ _ := by
        have : (u : ℝ) ≤ K + 1 := by
          rw [hu']; push_cast; linarith [Nat.floor_le hK0]
        linarith

/-- **The regret of UCB1 grows like `log n`.** -/
theorem ucb_regret_le (hπ : IsPolicy π) (hu : IsUCB r π) (hl : ∀ a, IsPMF (l a))
    (hr : ∀ y, r y ∈ Set.Icc 0 1) (n : ℕ) :
    regret π l r n ≤ ∑ a with 0 < gap l r a, (8 * Real.log n / gap l r a + 7 / 2 * gap l r a) := by
  rw [regret_eq_sum_gap hπ hl, sum_filter]
  refine sum_le_sum fun a _ => ?_
  split_ifs with ha
  · refine (mul_le_mul_of_nonneg_left (ucb_pulls_le hπ hu hl hr ha n) ha.le).trans_eq ?_
    field_simp
  · rw [le_antisymm (not_lt.mp ha) (gap_nonneg l r a), zero_mul]

omit [DecidableEq A] in
theorem gap_le_one [Nonempty A] (hl : ∀ a, IsPMF (l a)) (hr : ∀ y, r y ∈ Set.Icc 0 1) (a : A) :
    gap l r a ≤ 1 := by
  obtain ⟨b, hb⟩ := exists_mean_eq_best l r
  have h1 : mean l r b ≤ 1 := by
    rw [← (hl b).2]
    exact sum_le_sum fun y _ => mul_le_of_le_one_right ((hl b).1 y) (hr y).2
  have h2 : 0 ≤ mean l r a := sum_nonneg fun y _ => mul_nonneg ((hl a).1 y) (hr y).1
  rw [gap, ← hb]
  linarith

/-- A logarithmic bound for the number of plays of each bad arm gives a bound for the regret that
does not depend on the gaps. -/
theorem regret_le_sqrt_of_pulls_le [Nonempty A] (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a))
    (hr : ∀ y, r y ∈ Set.Icc 0 1) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hN : ∀ a, 0 < gap l r a → play π l (fun h => (pulls a h : ℝ)) n [] ≤
      8 * Real.log n / gap l r a ^ 2 + C) :
    regret π l r n ≤ √(8 * Fintype.card A * n * Real.log n) + C * Fintype.card A := by
  set N : A → ℝ := fun a => play π l (fun h => (pulls a h : ℝ)) n [] with hNd
  have hN0 : ∀ a, 0 ≤ N a := fun a => play_nonneg hπ hl (fun h => Nat.cast_nonneg _) n _
  have hL := Real.log_natCast_nonneg n
  have h1 : ∀ a, gap l r a * N a ≤ √(8 * Real.log n) * √(N a) + C := by
    intro a
    rcases (gap_nonneg l r a).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; positivity
    have h2 : N a ≤ _ := hN a h0
    have h3 : gap l r a * (N a - C) ≤ √(8 * Real.log n) * √(N a) := by
      rcases le_total (N a) C with h4 | h4
      · exact (mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith)).trans (by positivity)
      · rw [← Real.sqrt_mul (by positivity)]
        refine Real.le_sqrt_of_sq_le ?_
        have h5 : gap l r a ^ 2 * (N a - C) ≤ 8 * Real.log n := by
          have : N a - C ≤ 8 * Real.log n / gap l r a ^ 2 := by linarith
          rwa [le_div_iff₀ (by positivity), mul_comm] at this
        calc (gap l r a * (N a - C)) ^ 2 = gap l r a ^ 2 * (N a - C) * (N a - C) := by ring
          _ ≤ 8 * Real.log n * N a :=
              mul_le_mul h5 (by linarith) (by linarith) (by positivity)
    nlinarith [gap_le_one hl hr a]
  rw [regret_eq_sum_gap hπ hl]
  refine (sum_le_sum fun a _ => h1 a).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_comm (Fintype.card A : ℝ)]
  refine add_le_add_left ?_ _
  have h6 : ∑ a, √(N a) ≤ √(Fintype.card A * n) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun a => √(N a))
    simp only [Real.sq_sqrt (hN0 _), card_univ] at this
    rwa [hNd, sum_play_pulls hπ hl] at this
  refine (mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- **The regret of UCB1 without reference to the gaps.**  The loss per round vanishes, uniformly
over all bandits with rewards in `[0, 1]`. -/
theorem ucb_regret_le_sqrt [Nonempty A] (hπ : IsPolicy π) (hu : IsUCB r π)
    (hl : ∀ a, IsPMF (l a)) (hr : ∀ y, r y ∈ Set.Icc 0 1) (n : ℕ) :
    regret π l r n ≤ √(8 * Fintype.card A * n * Real.log n) + 7 / 2 * Fintype.card A :=
  regret_le_sqrt_of_pulls_le hπ hl hr n (by norm_num) fun _ ha => ucb_pulls_le hπ hu hl hr ha n

/-! ## The algorithm exists -/

open scoped Classical in
/-- A version of UCB1. -/
noncomputable def ucb [Nonempty A] (r : Y → ℝ) (h : List (A × Y)) (a : A) : ℝ :=
  if hz : ∃ b, pulls b h = 0 then if a = hz.choose then 1 else 0
  else if a = (Finite.exists_max fun b => ucbIndex r b h).choose then 1 else 0

omit [Fintype Y] in
theorem isPolicy_ucb [Nonempty A] : IsPolicy (ucb (A := A) r) := by
  classical
  intro h
  unfold ucb
  split_ifs with hz
  · exact ⟨fun a => by dsimp only; split_ifs <;> norm_num, by simp⟩
  · exact ⟨fun a => by dsimp only; split_ifs <;> norm_num, by simp⟩

omit [Fintype Y] in
theorem isUCB_ucb [Nonempty A] : IsUCB r (ucb (A := A) r) := by
  classical
  intro h a ha
  unfold ucb at ha
  split_ifs at ha with hz h1 h1
  · exact .inl (h1 ▸ hz.choose_spec)
  · exact absurd ha (lt_irrefl _)
  · refine .inr fun b => ⟨Nat.pos_of_ne_zero fun hb => hz ⟨b, hb⟩, ?_⟩
    rw [h1]
    exact (Finite.exists_max fun b => ucbIndex r b h).choose_spec b
  · exact absurd ha (lt_irrefl _)

end BayesianStatistics.Bandit
