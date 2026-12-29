/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Bandit.Play

/-!
# What no bandit policy can avoid

* `play_le_log_play_exp`: the **divergence decomposition**.  Two bandits can be told apart only by
  playing the arms in which they differ: the information is the sum over the arms of the expected
  number of plays times the relative entropy of one result.
* `play_sub_le`: hence an event has nearly the same probability under both bandits as long as
  these arms are played rarely.
* `sum_regret_ge`: **the minimax lower bound**.  Hide one slightly better arm among `|A|` equal
  ones.  Whatever the policy, its regret averaged over the hiding places is at least
  `√(|A| n) / 24`.  So the bounds for UCB1 and for Thompson sampling are optimal up to a
  logarithmic factor.

The proof follows Auer, Cesa-Bianchi, Freund and Schapire (2002).
-/

namespace BayesianStatistics.Bandit

open Finset BayesianStatistics.Finite

variable {A Y : Type*} [Fintype A] [Fintype Y]
  {π : List (A × Y) → A → ℝ} {l l' : A → Y → ℝ}

/-- The relative entropy of one result of an arm in two bandits. -/
noncomputable def armDivergence (l l' : A → Y → ℝ) (a : A) : ℝ :=
  ∑ y, l a y * Real.log (l a y / l' a y)

/-- **Change of measure** for one distribution: Gibbs' variational inequality. -/
theorem sum_mul_log_le {q P Z : Y → ℝ} (hq : IsPMF q) (hP : ∀ y, 0 < P y) (hZ : ∀ y, 0 < Z y) :
    ∑ y, q y * Real.log (Z y) ≤
      Real.log (∑ y, P y * Z y) + ∑ y, q y * Real.log (q y / P y) := by
  have hne : (univ : Finset Y).Nonempty := by
    by_contra h
    have := hq.2
    simp [not_nonempty_iff_eq_empty.mp h] at this
  set W := ∑ y, P y * Z y with hW
  have hW0 : 0 < W := sum_pos (fun y _ => mul_pos (hP y) (hZ y)) hne
  have h : ∀ y, q y * Real.log (Z y) ≤
      q y * Real.log W + q y * Real.log (q y / P y) + (P y * Z y / W - q y) := by
    intro y
    rcases (hq.1 y).eq_or_lt with h0 | h0
    · rw [← h0]
      have := div_nonneg (mul_pos (hP y) (hZ y)).le hW0.le
      simpa using this
    · have h1 := Real.log_le_sub_one_of_pos
        (div_pos (mul_pos (hP y) (hZ y)) (mul_pos h0 hW0))
      rw [Real.log_div (mul_pos (hP y) (hZ y)).ne' (mul_pos h0 hW0).ne',
        Real.log_mul (hP y).ne' (hZ y).ne', Real.log_mul h0.ne' hW0.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h0.le
      have h3 : q y * (P y * Z y / (q y * W) - 1) = P y * Z y / W - q y := by field_simp
      rw [h3] at h2
      rw [Real.log_div h0.ne' (hP y).ne']
      linarith
  refine (sum_le_sum fun y _ => h y).trans_eq ?_
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, hq.2, one_mul]
  rw [← hW, div_self hW0.ne']
  ring

/-- Jensen's inequality for the logarithm. -/
theorem sum_mul_log_le_log {q Z : A → ℝ} (hq : IsPMF q) (hZ : ∀ a, 0 < Z a) :
    ∑ a, q a * Real.log (Z a) ≤ Real.log (∑ a, q a * Z a) := by
  have := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ) (w := q) (p := Z)
    (fun a _ => hq.1 a) hq.2 fun a _ => hZ a
  simpa using this

/-- An average of positive numbers is positive. -/
theorem sum_mul_pos {ι : Type*} [Fintype ι] {q Z : ι → ℝ} (hq : IsPMF q) (hZ : ∀ i, 0 < Z i) :
    0 < ∑ i, q i * Z i := by
  refine sum_pos' (fun i _ => mul_nonneg (hq.1 i) (hZ i).le) ?_
  by_contra hcon
  push Not at hcon
  have : ∑ i, q i ≤ 0 := sum_nonpos fun i hi => nonpos_of_mul_nonpos_left (hcon i hi) (hZ i)
  linarith [hq.2]

theorem play_exp_pos (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (G : List (A × Y) → ℝ) (n : ℕ) :
    ∀ h, 0 < play π l (fun h => Real.exp (G h)) n h := by
  induction n with
  | zero => exact fun h => Real.exp_pos _
  | succ n ih =>
    intro h
    exact sum_mul_pos (hπ h) fun a => sum_mul_pos (hl a) fun y => ih _

variable [DecidableEq A]

/-- **The divergence decomposition**, in the variational form: changing the bandit from `l'` to
`l` costs, for each arm, its divergence times the expected number of its plays. -/
theorem play_le_log_play_exp (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (hl' : ∀ a, IsPMF (l' a))
    (hpos : ∀ a y, 0 < l' a y) (G : List (A × Y) → ℝ) (n : ℕ) : ∀ h,
    play π l G n h ≤ Real.log (play π l' (fun h => Real.exp (G h)) n h) +
      (play π l (fun h => ∑ b, armDivergence l l' b * pulls b h) n h -
        ∑ b, armDivergence l l' b * pulls b h) := by
  induction n with
  | zero => intro h; simp [play]
  | succ n ih =>
    intro h
    set D : List (A × Y) → ℝ := fun h => ∑ b, armDivergence l l' b * pulls b h with hD
    have hDc : ∀ a y, D ((a, y) :: h) = D h + armDivergence l l' a := fun a y => by
      simp [hD, pulls, mul_add, sum_add_distrib]
    set Z : A → Y → ℝ := fun a y => play π l' (fun h => Real.exp (G h)) n ((a, y) :: h) with hZ
    have hZ0 : ∀ a y, 0 < Z a y := fun a y => play_exp_pos hπ hl' G n _
    have hW0 : ∀ a, 0 < ∑ y, l' a y * Z a y := fun a => by
      have hne : (univ : Finset Y).Nonempty := by
        by_contra h
        have := (hl a).2
        simp [not_nonempty_iff_eq_empty.mp h] at this
      exact sum_pos (fun y _ => mul_pos (hpos a y) (hZ0 a y)) hne
    calc play π l G (n + 1) h
        ≤ ∑ a, π h a * ∑ y, l a y * (Real.log (Z a y) +
            (play π l D n ((a, y) :: h) - (D h + armDivergence l l' a))) :=
          round_mono hπ hl h fun a y => by rw [← hDc a y]; exact ih _
      _ = ∑ a, π h a * (∑ y, l a y * Real.log (Z a y) - armDivergence l l' a) +
            (play π l D (n + 1) h - D h) := by
          have e : ∀ a, ∑ y, l a y * (Real.log (Z a y) +
              (play π l D n ((a, y) :: h) - (D h + armDivergence l l' a))) =
              (∑ y, l a y * Real.log (Z a y) - armDivergence l l' a) +
                (∑ y, l a y * play π l D n ((a, y) :: h) - D h) := fun a => by
            simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, (hl a).2]
            ring
          simp only [e]
          simp only [mul_add, sum_add_distrib, play, mul_sub, sum_sub_distrib, ← sum_mul,
            (hπ h).2, one_mul]
      _ ≤ ∑ a, π h a * Real.log (∑ y, l' a y * Z a y) + (play π l D (n + 1) h - D h) := by
          refine add_le_add_left (sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left ?_ ((hπ h).1 a)) _
          have := sum_mul_log_le (hl a) (hpos a) (hZ0 a)
          rw [armDivergence]
          linarith
      _ ≤ _ := add_le_add_left (sum_mul_log_le_log (hπ h) hW0) _

/-- **Two bandits that are hard to tell apart look alike**: the expectation of a quantity in
`[0, 1]` differs by at most the information over `t` plus `t / 8`, for every `t > 0`. -/
theorem play_sub_le (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (hl' : ∀ a, IsPMF (l' a))
    (hpos : ∀ a y, 0 < l' a y) {F : List (A × Y) → ℝ} {n : ℕ}
    (hF : ∀ h, h.length = n → F h ∈ Set.Icc 0 1) {t : ℝ} (ht : 0 < t) :
    play π l' F n [] - play π l F n [] ≤
      (∑ b, armDivergence l l' b * play π l (fun h => (pulls b h : ℝ)) n []) / t + t / 8 := by
  have h1 := play_le_log_play_exp hπ hl hl' hpos (fun h => -t * F h) n []
  rw [play_const_mul, play_sum] at h1
  simp only [play_const_mul, pulls, Nat.cast_zero, mul_zero, sum_const_zero, sub_zero] at h1
  set m := play π l' F n [] with hm
  -- the exponential is below its chord, and Hoeffding's lemma holds for a coin
  have h2 : play π l' (fun h => Real.exp (-t * F h)) n [] ≤ 1 - m + m * Real.exp (-t) := by
    calc _ ≤ play π l' (fun h => 1 + (Real.exp (-t) - 1) * F h) n [] := by
          refine play_mono hπ hl' n [] fun h hh => ?_
          have hh' := hF h (by simpa using hh)
          have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-t))
            (sub_nonneg.mpr hh'.2) hh'.1 (by ring)
          simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
          rw [mul_comm (-t)]
          linarith
      _ = _ := by rw [play_add, play_const hπ hl', play_const_mul]; ring
  have hm0 : m ∈ Set.Icc 0 1 := by
    constructor
    · exact (play_const hπ hl' 0 n []).symm.trans_le
        (play_mono hπ hl' n [] fun h hh => (hF h (by simpa using hh)).1)
    · exact (play_mono (G := fun _ => 1) hπ hl' n [] fun h hh =>
        (hF h (by simpa using hh)).2).trans_eq (play_const hπ hl' 1 n [])
  have h3 := sum_mul_exp_le (P := fun b : Bool => if b then m else 1 - m)
    (f := fun b => if b then 1 else 0)
    ⟨fun b => by cases b <;> simp [hm0.1, hm0.2], by simp⟩ (fun b => by cases b <;> simp) (-t)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero,
    add_zero] at h3
  have h4 : 1 - m + m * Real.exp (-t) ≤ Real.exp (-t * m + t ^ 2 / 8) := by
    rw [Real.exp_add]
    have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-t * m)).le
    refine le_trans (le_of_eq ?_) (h5.trans_eq (by ring_nf))
    rw [mul_add, mul_left_comm, mul_left_comm _ (1 - m), ← Real.exp_add, ← Real.exp_add]
    ring_nf
    simp
    ring
  have h6 := (Real.log_le_log (play_exp_pos hπ hl' _ n []) (h2.trans h4)).trans_eq (Real.log_exp _)
  have h7 : t * (m - play π l F n []) ≤
      ∑ b, armDivergence l l' b * play π l (fun h => (pulls b h : ℝ)) n [] + t ^ 2 / 8 := by
    linarith
  calc _ ≤ (∑ b, armDivergence l l' b * play π l (fun h => (pulls b h : ℝ)) n [] + t ^ 2 / 8) / t :=
        (le_div_iff₀ ht).mpr (by linarith)
    _ = _ := by field_simp

/-! ## A slightly better arm, hidden among equal ones -/

/-- The result of an arm is a coin; `true` is worth one. -/
def coinReward (y : Bool) : ℝ := if y then 1 else 0

/-- Every arm is a fair coin, except that arm `i` wins with probability `1/2 + ε`. -/
noncomputable def hidden (ε : ℝ) (i a : A) (y : Bool) : ℝ :=
  1 / 2 + if a = i then (if y then ε else -ε) else 0

/-- Every arm is a fair coin. -/
noncomputable def fair (_ : A) (_ : Bool) : ℝ := 1 / 2

variable {ε : ℝ}

omit [Fintype A] [DecidableEq A] in
theorem isPMF_fair (a : A) : IsPMF (fair a) :=
  ⟨fun _ => by norm_num [fair], by norm_num [fair]⟩

omit [Fintype A] in
theorem hidden_pos (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) (i a : A) (y : Bool) : 0 < hidden ε i a y := by
  unfold hidden; split_ifs <;> linarith

omit [Fintype A] in
theorem isPMF_hidden (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) (i a : A) : IsPMF (hidden ε i a) :=
  ⟨fun y => (hidden_pos h0 h1 i a y).le, by
    by_cases h : a = i <;> simp [hidden, h]; ring⟩

omit [Fintype A] in
theorem mean_hidden (i a : A) :
    mean (hidden ε i) coinReward a = 1 / 2 + if a = i then ε else 0 := by
  by_cases h : a = i <;> simp [mean, hidden, coinReward, h]

theorem best_hidden (h0 : 0 ≤ ε) (i : A) : best (hidden ε i) coinReward = 1 / 2 + ε := by
  have : Nonempty A := ⟨i⟩
  refine le_antisymm (ciSup_le fun a => ?_) ?_
  · rw [mean_hidden]; split_ifs <;> linarith
  · refine le_trans (le_of_eq ?_) (mean_le_best _ _ i)
    simp [mean_hidden]

theorem gap_hidden (h0 : 0 ≤ ε) (i a : A) :
    gap (hidden ε i) coinReward a = ε - if a = i then ε else 0 := by
  rw [gap, best_hidden h0, mean_hidden]; ring

theorem regret_hidden {π : List (A × Bool) → A → ℝ} (hπ : IsPolicy π) (h0 : 0 ≤ ε)
    (h1 : ε < 1 / 2) (i : A) (n : ℕ) : regret π (hidden ε i) coinReward n =
      ε * (n - play π (hidden ε i) (fun h => (pulls i h : ℝ)) n []) := by
  have hl := isPMF_hidden h0 h1 i
  rw [regret_eq_sum_gap hπ hl]
  simp only [gap_hidden h0, sub_mul, sum_sub_distrib, ← mul_sum, sum_play_pulls hπ hl]
  simp
  ring

omit [Fintype A] in
/-- One play of the hidden arm tells little about it. -/
theorem armDivergence_hidden_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 6) (i a : A) :
    armDivergence fair (hidden ε i) a ≤ if a = i then 4 * ε ^ 2 else 0 := by
  by_cases h : a = i
  · subst h
    have hp : 0 < 1 / 2 + ε := by linarith
    have hm : 0 < 1 / 2 + -ε := by linarith
    have hx : 4 * ε ^ 2 ≤ 1 / 9 := by nlinarith
    have hx0 : 0 < 1 - 4 * ε ^ 2 := by linarith
    simp only [armDivergence, fair, hidden, Fintype.sum_bool, ite_true, Bool.false_eq_true,
      ite_false]
    rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]
    have e : 1 / 2 / (1 / 2 + ε) * (1 / 2 / (1 / 2 + -ε)) = 1 / (1 - 4 * ε ^ 2) := by
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) hx0.ne']
      ring
    rw [e]
    have h2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx0)
    have h3 : 1 / (1 - 4 * ε ^ 2) - 1 ≤ 8 * ε ^ 2 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hx0]
      nlinarith [sq_nonneg ε]
    linarith
  · simp [armDivergence, fair, hidden, h]

/-- **The minimax lower bound.**  For every policy, the regret averaged over the hiding places of
the better arm is at least `√(|A| n) / 24`. -/
theorem sum_regret_ge {π : List (A × Bool) → A → ℝ} (hπ : IsPolicy π) {n : ℕ}
    (hA : 2 ≤ Fintype.card A) (hn : Fintype.card A ≤ n) :
    √(Fintype.card A * n) / 24 ≤ (∑ i, regret π (hidden (√(Fintype.card A / n) / 6) i)
      coinReward n) / Fintype.card A := by
  set K := (Fintype.card A : ℝ) with hK
  have hK2 : (2 : ℝ) ≤ K := by rw [hK]; exact_mod_cast hA
  have hn' : K ≤ n := by rw [hK]; exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set ε := √(K / n) / 6 with hε
  have h0 : 0 ≤ ε := by positivity
  have h1 : ε ≤ 1 / 6 := by
    have : √(K / n) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hn0).mpr hn')
    linarith
  have hsq : ε ^ 2 = K / n / 36 := by
    rw [hε, div_pow, Real.sq_sqrt (by positivity)]; norm_num
  set N₀ : A → ℝ := fun i => play π fair (fun h => (pulls i h : ℝ)) n [] with hN₀
  have hN₀0 : ∀ i, 0 ≤ N₀ i := fun i =>
    play_nonneg hπ isPMF_fair (fun h => Nat.cast_nonneg _) n _
  -- the hidden arm is played not much more often than if it were not better
  have key : ∀ i, play π (hidden ε i) (fun h => (pulls i h : ℝ)) n [] ≤
      N₀ i + n * (4 * ε ^ 2 * N₀ i + 1 / 8) := by
    intro i
    have h2 := play_sub_le (F := fun h => (n : ℝ)⁻¹ * pulls i h) hπ isPMF_fair
      (isPMF_hidden h0 (by linarith) i) (hidden_pos h0 (by linarith) i) (n := n)
      (fun h hh => ⟨by positivity, by
        rw [inv_mul_le_iff₀ hn0, mul_one, ← hh]
        exact_mod_cast pulls_le_length i h⟩) one_pos
    rw [play_const_mul, play_const_mul, ← mul_sub, inv_mul_le_iff₀ hn0] at h2
    have h3 : ∑ b, armDivergence fair (hidden ε i) b * N₀ b ≤ 4 * ε ^ 2 * N₀ i := by
      calc _ ≤ ∑ b, (if b = i then 4 * ε ^ 2 else 0) * N₀ b := sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_right (armDivergence_hidden_le h0 h1 i b) (hN₀0 b)
        _ = _ := by simp
    have h4 := mul_le_mul_of_nonneg_left (add_le_add_left h3 (1 / 8)) hn0.le
    rw [div_one] at h2
    linarith
  have hsum : ∑ i, play π (hidden ε i) (fun h => (pulls i h : ℝ)) n [] ≤
      n + n * (4 * ε ^ 2 * n + K / 8) := by
    refine (sum_le_sum fun i _ => key i).trans_eq ?_
    simp only [sum_add_distrib, ← mul_sum, hN₀, sum_play_pulls hπ isPMF_fair, sum_const, card_univ,
      nsmul_eq_mul, ← hK]
    ring
  have h5 : n + n * (4 * ε ^ 2 * n + K / 8) ≤ 3 / 4 * K * n := by
    rw [hsq]
    have : 4 * (K / n / 36) * n = K / 9 := by field_simp; norm_num
    rw [this]
    nlinarith
  have e : √(K * n) = n * √(K / n) := by
    rw [show K * n = n ^ 2 * (K / n) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hn0.le]
  have hreg : ∀ i, regret π (hidden ε i) coinReward n =
      ε * (n - play π (hidden ε i) (fun h => (pulls i h : ℝ)) n []) := fun i =>
    regret_hidden hπ h0 (by linarith) i n
  rw [le_div_iff₀ (by linarith)]
  simp only [hreg]
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hK]
  calc √(K * n) / 24 * K = ε * (K * n - 3 / 4 * K * n) := by rw [e, hε]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h0

/-- **Every policy has a bandit on which it loses at least `√(|A| n) / 24`.** -/
theorem exists_regret_ge {π : List (A × Bool) → A → ℝ} (hπ : IsPolicy π) {n : ℕ}
    (hA : 2 ≤ Fintype.card A) (hn : Fintype.card A ≤ n) :
    ∃ l : A → Bool → ℝ, (∀ a, IsPMF (l a)) ∧
      √(Fintype.card A * n) / 24 ≤ regret π l coinReward n := by
  have hK : (0 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 0 < Fintype.card A)
  have hn0 : (0 : ℝ) < n := hK.trans_le (by exact_mod_cast hn)
  have h1 : √((Fintype.card A : ℝ) / n) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one hn0).mpr (by exact_mod_cast hn))
  by_contra hcon
  push Not at hcon
  have h2 := sum_regret_ge hπ hA hn
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have h3 := sum_lt_sum_of_nonempty (univ_nonempty (α := A)) fun i _ =>
    hcon (hidden (√(Fintype.card A / n) / 6) i) (isPMF_hidden (by positivity) (by linarith) i)
  rw [sum_const, card_univ, nsmul_eq_mul] at h3
  rw [le_div_iff₀ hK] at h2
  linarith

end BayesianStatistics.Bandit
