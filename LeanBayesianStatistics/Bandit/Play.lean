/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Finite.Pinsker

/-!
# Multi-armed bandits

In each round a player chooses an arm `a` and sees a result `y`, drawn with probability `l a y`.
The result is worth `r y`.  The player does not know `l`.

* A **policy** `π h a` is the probability of choosing `a` after the history `h`, a list of the
  arms and results so far, the latest first.  It may use the whole history.
* `play π l F n h`: the expected value of `F` at the history reached from `h` in `n` rounds.
* `regret π l r n`: what `n` rounds earn less than always playing the best arm.
* `regret_eq_sum_gap`: the **regret decomposition**.  The regret is the sum over the arms of the
  gap to the best arm times the expected number of plays.
* `play_deviation_le`: a **concentration inequality** for the average of an arm, although the
  policy decides from the results how often the arm is played.
-/

namespace BayesianStatistics.Bandit

open Finset BayesianStatistics.Finite

variable {A Y : Type*} [Fintype A] [Fintype Y]

/-- After every history, the policy gives a probability distribution of the arms. -/
def IsPolicy (π : List (A × Y) → A → ℝ) : Prop := ∀ h, IsPMF (π h)

/-- The expected value of `F` at the history reached from `h` in `n` rounds. -/
def play (π : List (A × Y) → A → ℝ) (l : A → Y → ℝ) (F : List (A × Y) → ℝ) :
    ℕ → List (A × Y) → ℝ
  | 0, h => F h
  | n + 1, h => ∑ a, π h a * ∑ y, l a y * play π l F n ((a, y) :: h)

variable {π : List (A × Y) → A → ℝ} {l : A → Y → ℝ} {F G : List (A × Y) → ℝ}

/-- An average over one round is monotone. -/
theorem round_mono (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) {f g : A → Y → ℝ}
    (h : List (A × Y)) (hfg : ∀ a y, f a y ≤ g a y) :
    ∑ a, π h a * ∑ y, l a y * f a y ≤ ∑ a, π h a * ∑ y, l a y * g a y :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hfg a y) ((hl a).1 y)) ((hπ h).1 a)

theorem round_const (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (h : List (A × Y)) (c : ℝ) :
    ∑ a, π h a * ∑ y, l a y * c = c := by
  simp only [← sum_mul, (hl _).2, (hπ h).2, one_mul]

/-- The expectation is monotone; only histories of the right length matter. -/
theorem play_mono (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (n : ℕ) :
    ∀ h, (∀ h', h'.length = n + h.length → F h' ≤ G h') → play π l F n h ≤ play π l G n h := by
  induction n with
  | zero => exact fun h hFG => hFG h (by simp)
  | succ n ih =>
    exact fun h hFG => round_mono hπ hl h fun a y => ih _ fun h' hh' => hFG h' (by
      rw [hh', List.length_cons]; ring)

theorem play_const (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (c : ℝ) (n : ℕ) :
    ∀ h, play π l (fun _ => c) n h = c := by
  induction n with
  | zero => exact fun h => rfl
  | succ n ih => intro h; simp only [play, ih, round_const hπ hl]

theorem play_add (n : ℕ) :
    ∀ h, play π l (fun h => F h + G h) n h = play π l F n h + play π l G n h := by
  induction n with
  | zero => exact fun h => rfl
  | succ n ih => intro h; simp only [play, ih, mul_add, sum_add_distrib]

theorem play_const_mul (c : ℝ) (n : ℕ) :
    ∀ h, play π l (fun h => c * F h) n h = c * play π l F n h := by
  induction n with
  | zero => exact fun h => rfl
  | succ n ih =>
    intro h
    simp only [play, ih, mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun y _ => by ring

theorem play_sum {ι : Type*} (s : Finset ι) (f : ι → List (A × Y) → ℝ) (n : ℕ) (h : List (A × Y)) :
    play π l (fun h => ∑ i ∈ s, f i h) n h = ∑ i ∈ s, play π l (f i) n h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := play_const_mul (π := π) (l := l) (F := fun _ => 0) 0 n h
    simpa using this
  | insert i s hi ih => simp only [sum_insert hi, play_add, ih]

theorem play_nonneg (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (hF : ∀ h, 0 ≤ F h) (n : ℕ)
    (h : List (A × Y)) : 0 ≤ play π l F n h :=
  (play_const hπ hl 0 n h).symm.le.trans (play_mono hπ hl n h fun h' _ => hF h')

/-- The last round can be split off instead of the first. -/
theorem play_succ (n : ℕ) : ∀ h, play π l F (n + 1) h =
    play π l (fun h => ∑ a, π h a * ∑ y, l a y * F ((a, y) :: h)) n h := by
  induction n with
  | zero => exact fun h => rfl
  | succ n ih =>
    intro h
    rw [play]
    simp only [ih]
    rfl

/-! ## Plays and rewards -/

/-- The expected value of an arm. -/
def mean (l : A → Y → ℝ) (r : Y → ℝ) (a : A) : ℝ := ∑ y, l a y * r y

/-- The value of the best arm. -/
noncomputable def best (l : A → Y → ℝ) (r : Y → ℝ) : ℝ := ⨆ a, mean l r a

/-- What one play of `a` loses against the best arm. -/
noncomputable def gap (l : A → Y → ℝ) (r : Y → ℝ) (a : A) : ℝ := best l r - mean l r a

/-- The sum of all rewards. -/
def total (r : Y → ℝ) (h : List (A × Y)) : ℝ := (h.map fun x => r x.2).sum

/-- What `n` rounds are expected to earn less than always playing the best arm. -/
noncomputable def regret (π : List (A × Y) → A → ℝ) (l : A → Y → ℝ) (r : Y → ℝ) (n : ℕ) : ℝ :=
  n * best l r - play π l (total r) n []

/-- The loss of the choices in a history. -/
noncomputable def loss (l : A → Y → ℝ) (r : Y → ℝ) (h : List (A × Y)) : ℝ :=
  (h.map fun x => gap l r x.1).sum

theorem mean_le_best (l : A → Y → ℝ) (r : Y → ℝ) (a : A) : mean l r a ≤ best l r :=
  le_ciSup (f := mean l r) (Set.finite_range _).bddAbove a

theorem gap_nonneg (l : A → Y → ℝ) (r : Y → ℝ) (a : A) : 0 ≤ gap l r a :=
  sub_nonneg.mpr (mean_le_best l r a)

theorem exists_mean_eq_best [Nonempty A] (l : A → Y → ℝ) (r : Y → ℝ) :
    ∃ a, mean l r a = best l r := exists_eq_ciSup_of_finite

variable [DecidableEq A] {r : Y → ℝ}

/-- How often `a` was played. -/
def pulls (a : A) : List (A × Y) → ℕ
  | [] => 0
  | x :: h => pulls a h + if x.1 = a then 1 else 0

/-- The sum of the rewards from `a`. -/
def earned (r : Y → ℝ) (a : A) : List (A × Y) → ℝ
  | [] => 0
  | x :: h => earned r a h + if x.1 = a then r x.2 else 0

omit [Fintype Y] in
theorem sum_pulls (h : List (A × Y)) : ∑ a, pulls a h = h.length := by
  induction h with
  | nil => simp [pulls]
  | cons x h ih => simp [pulls, sum_add_distrib, ih]

omit [Fintype A] [Fintype Y] in
theorem pulls_le_length (a : A) (h : List (A × Y)) : pulls a h ≤ h.length := by
  induction h with
  | nil => simp [pulls]
  | cons x h ih => simp only [pulls, List.length_cons]; split_ifs <;> omega

/-- The expected numbers of plays add up to the number of rounds. -/
theorem sum_play_pulls (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (n : ℕ) :
    ∑ a, play π l (fun h => (pulls a h : ℝ)) n [] = n := by
  rw [← play_sum]
  refine le_antisymm ?_ ?_
  · refine (play_mono (G := fun _ => (n : ℝ)) hπ hl n [] fun h hh => ?_).trans_eq
      (play_const hπ hl _ n _)
    rw [← Nat.cast_sum, sum_pulls, hh]; simp
  · refine (play_const hπ hl (n : ℝ) n []).symm.trans_le (play_mono hπ hl n [] fun h hh => ?_)
    rw [← Nat.cast_sum, sum_pulls, hh]; simp

/-- One more round adds the probability of playing `b`. -/
theorem round_pulls (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (b : A) (h : List (A × Y)) :
    ∑ a, π h a * ∑ y, l a y * (pulls b ((a, y) :: h) : ℝ) = pulls b h + π h b := by
  simp only [pulls, Nat.cast_add, mul_add, sum_add_distrib, round_const hπ hl]
  simp [(hl _).2]

/-- **Wald's identity**: each play of `a` is worth its mean, although the policy looks at the
rewards. -/
theorem play_total (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (n : ℕ) :
    play π l (total r) n [] = ∑ a, mean l r a * play π l (fun h => (pulls a h : ℝ)) n [] := by
  induction n with
  | zero => simp [play, total, pulls]
  | succ n ih =>
    have e1 : ∀ h, ∑ a, π h a * ∑ y, l a y * total r ((a, y) :: h) =
        total r h + ∑ a, mean l r a * π h a := fun h => by
      simp only [total, List.map_cons, List.sum_cons, mul_add, sum_add_distrib, round_const hπ hl]
      rw [add_comm]
      exact congrArg _ (sum_congr rfl fun a _ => mul_comm _ _)
    simp only [play_succ, e1, round_pulls hπ hl, play_add, play_sum, play_const_mul, ih, mul_add,
      sum_add_distrib]

/-- **The regret decomposition.** -/
theorem regret_eq_sum_gap (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (n : ℕ) :
    regret π l r n = ∑ a, gap l r a * play π l (fun h => (pulls a h : ℝ)) n [] := by
  simp only [regret, play_total hπ hl, gap, sub_mul, sum_sub_distrib, ← mul_sum,
    sum_play_pulls hπ hl]
  ring

omit [DecidableEq A] in
/-- No policy beats the best arm. -/
theorem regret_nonneg (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (n : ℕ) : 0 ≤ regret π l r n := by
  classical
  rw [regret_eq_sum_gap hπ hl]
  exact sum_nonneg fun a _ => mul_nonneg (gap_nonneg l r a)
    (play_nonneg hπ hl (fun h => Nat.cast_nonneg _) n _)

theorem loss_eq_sum (l : A → Y → ℝ) (r : Y → ℝ) (h : List (A × Y)) :
    loss l r h = ∑ a, gap l r a * pulls a h := by
  induction h with
  | nil => simp [loss, pulls]
  | cons x h ih =>
    simp only [loss, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp [pulls, mul_add, sum_add_distrib, add_comm]

omit [DecidableEq A] in
/-- The regret is the expected loss of the choices. -/
theorem regret_eq_play_loss (hπ : IsPolicy π)
    (hl : ∀ a, IsPMF (l a)) (n : ℕ) : regret π l r n = play π l (loss l r) n [] := by
  classical
  rw [regret_eq_sum_gap hπ hl, show loss l r = _ from funext (loss_eq_sum l r), play_sum]
  simp only [play_const_mul]

/-! ## Concentration under a policy that looks at the results -/

/-- The exponential of the deviation of an arm, with the compensator of Hoeffding's lemma, does
not grow on average: a supermartingale. -/
theorem play_exp_le (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (hr : ∀ y, r y ∈ Set.Icc 0 1)
    (a : A) (t : ℝ) (n : ℕ) :
    play π l (fun h => Real.exp (t * (earned r a h - pulls a h * mean l r a) -
      t ^ 2 / 8 * pulls a h)) n [] ≤ 1 := by
  induction n with
  | zero => simp [play, earned, pulls]
  | succ n ih =>
    rw [play_succ]
    refine (play_mono hπ hl n [] fun h _ => ?_).trans ih
    set M := Real.exp (t * (earned r a h - pulls a h * mean l r a) - t ^ 2 / 8 * pulls a h)
    have key : ∀ b, ∑ y, l b y * Real.exp (t * (earned r a ((b, y) :: h) -
        pulls a ((b, y) :: h) * mean l r a) - t ^ 2 / 8 * pulls a ((b, y) :: h)) ≤ M := by
      intro b
      by_cases hb : b = a
      · subst hb
        have e : ∀ y, l b y * Real.exp (t * (earned r b ((b, y) :: h) -
            pulls b ((b, y) :: h) * mean l r b) - t ^ 2 / 8 * pulls b ((b, y) :: h)) =
            M * Real.exp (-(t ^ 2 / 8)) * (l b y * Real.exp (t * (r y - mean l r b))) := by
          intro y
          rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]
          simp only [earned, pulls, ite_true]
          push_cast
          congr 2
          ring
        simp only [e, ← mul_sum]
        have h1 := sum_mul_exp_le (hl b) hr t
        calc _ ≤ M * Real.exp (-(t ^ 2 / 8)) * Real.exp (t ^ 2 / 8) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = M := by rw [mul_assoc, ← Real.exp_add]; simp
      · simp only [earned, pulls, hb, ite_false, add_zero, ← sum_mul, (hl b).2, one_mul]
        exact le_rfl
    calc _ ≤ ∑ b, π h b * M := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (key b) ((hπ h).1 b)
      _ = M := by rw [← sum_mul, (hπ h).2, one_mul]

open scoped Classical in
/-- **Hoeffding's inequality for an arm under any policy.**  The probability that `a` was played
`s` times and that its average is off by `c` is at most `exp (-2 s c²)`.  The direction of the
deviation is the sign `σ = ±1`. -/
theorem play_deviation_le (hπ : IsPolicy π) (hl : ∀ a, IsPMF (l a)) (hr : ∀ y, r y ∈ Set.Icc 0 1)
    (a : A) {σ : ℝ} (hσ : σ ^ 2 = 1) {c : ℝ} (hc : 0 ≤ c) (s n : ℕ) :
    play π l (fun h => if pulls a h = s ∧ s * c ≤ σ * (earned r a h - s * mean l r a)
      then 1 else 0) n [] ≤ Real.exp (-(2 * s * c ^ 2)) := by
  have h1 := play_exp_le hπ hl hr a (4 * σ * c) n
  calc _ ≤ play π l (fun h => Real.exp (-(2 * s * c ^ 2)) *
        Real.exp (4 * σ * c * (earned r a h - pulls a h * mean l r a) -
          (4 * σ * c) ^ 2 / 8 * pulls a h)) n [] := by
        refine play_mono hπ hl n [] fun h _ => ?_
        split_ifs with hh
        · rw [← Real.exp_add, hh.1]
          refine Real.one_le_exp ?_
          have h2 := mul_le_mul_of_nonneg_left hh.2 (by positivity : 0 ≤ 4 * c)
          have h3 : (4 * σ * c) ^ 2 = 16 * c ^ 2 := by rw [mul_pow, mul_pow, hσ]; ring
          rw [h3]
          nlinarith
        · positivity
    _ ≤ _ := by
        rw [play_const_mul]
        exact mul_le_of_le_one_right (Real.exp_pos _).le h1

end BayesianStatistics.Bandit
