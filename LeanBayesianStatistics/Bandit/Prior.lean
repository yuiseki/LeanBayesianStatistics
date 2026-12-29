/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Bandit.LowerBound
import LeanBayesianStatistics.Bandit.UCB
import LeanBayesianStatistics.Design.Thompson

/-!
# Bandits with a prior

A rule that looks only at the current belief, such as Thompson sampling, is a policy in the sense
of `Bandit/Play.lean`: the belief is a function of the history.

* `cumRegret_eq_sum_regret`: the regret of `Design/Thompson.lean` is the regret of that policy,
  averaged over the prior.
* `thompson_policy_regret_le`: Thompson sampling as a bandit policy.
* `cumRegret_ge`: **no rule on beliefs does better than `√(|A| n) / 24`** on the uniform prior over
  hidden arms, so Thompson sampling is optimal up to the factor `√(log |A|)`.
* `ucb_bayes_regret_le`: UCB1 has a guarantee for every prior, without using it.
-/

namespace BayesianStatistics.Bandit

open Finset BayesianStatistics.Finite BayesianStatistics.Design

variable {Θ A Y : Type*} [Fintype Θ] [Fintype A] [Fintype Y]
  {L : A → Θ → Y → ℝ} {r : Y → ℝ} {p : Θ → ℝ}

open scoped Classical in
/-- The belief after a history.  A result that the belief holds impossible does not change it. -/
noncomputable def belief (L : A → Θ → Y → ℝ) (p : Θ → ℝ) : List (A × Y) → Θ → ℝ
  | [] => p
  | x :: h => if predicted (belief L p h) (L x.1) x.2 = 0 then belief L p h
      else updated (belief L p h) (L x.1) x.2

omit [Fintype A] in
theorem isPMF_belief (hp : IsPMF p) (hL : ∀ a θ, IsPMF (L a θ)) (h : List (A × Y)) :
    IsPMF (belief L p h) := by
  induction h with
  | nil => exact hp
  | cons x h ih =>
    rw [belief]
    split_ifs with h0
    · exact ih
    · exact isPMF_posterior ih.1 (fun θ => (hL x.1 θ).1 x.2)
        (lt_of_le_of_ne (predicted_nonneg ih (fun θ => (hL x.1 θ).1) x.2) (Ne.symm h0))

/-- The policy that applies the rule `act` to the current belief. -/
noncomputable def beliefPolicy (act : (Θ → ℝ) → A → ℝ) (L : A → Θ → Y → ℝ) (p : Θ → ℝ)
    (h : List (A × Y)) : A → ℝ := act (belief L p h)

theorem isPolicy_beliefPolicy {act : (Θ → ℝ) → A → ℝ} (hact : ∀ q, IsPMF q → IsPMF (act q))
    (hp : IsPMF p) (hL : ∀ a θ, IsPMF (L a θ)) : IsPolicy (beliefPolicy act L p) :=
  fun h => hact _ (isPMF_belief hp hL h)

/-- The bandit with the parameter `θ`. -/
def bandit (L : A → Θ → Y → ℝ) (θ : Θ) (a : A) (y : Y) : ℝ := L a θ y

/-- The loss of the choices in a history. -/
noncomputable def loss (l : A → Y → ℝ) (r : Y → ℝ) (h : List (A × Y)) : ℝ :=
  (h.map fun x => gap l r x.1).sum

theorem loss_eq_sum [DecidableEq A] (l : A → Y → ℝ) (r : Y → ℝ) (h : List (A × Y)) :
    loss l r h = ∑ a, gap l r a * pulls a h := by
  induction h with
  | nil => simp [loss, pulls]
  | cons x h ih =>
    simp only [loss, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp [pulls, mul_add, sum_add_distrib, add_comm]

theorem regret_eq_play_loss {π : List (A × Y) → A → ℝ} {l : A → Y → ℝ} (hπ : IsPolicy π)
    (hl : ∀ a, IsPMF (l a)) (n : ℕ) : regret π l r n = play π l (loss l r) n [] := by
  classical
  rw [regret_eq_sum_gap hπ hl, show loss l r = _ from funext (loss_eq_sum l r), play_sum]
  simp only [play_const_mul]

/-- The loss of a round against the best arms is the expected gap. -/
theorem design_regret_eq [Nonempty A] {α : A → ℝ} (hα : IsPMF α) :
    Design.regret α (fun θ => shareTies fun a => armMean L r a θ) L r p =
      ∑ a, α a * ∑ θ, p θ * gap (bandit L θ) r a := by
  have hb : ∀ θ, ∑ b, shareTies (fun a => armMean L r a θ) b * armMean L r b θ =
      best (bandit L θ) r := by
    intro θ
    refine le_antisymm ?_ (ciSup_le fun a => le_sum_shareTies (fun a => armMean L r a θ) a)
    calc _ ≤ ∑ b, shareTies (fun a => armMean L r a θ) b * best (bandit L θ) r :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (mean_le_best (bandit L θ) r b)
            ((isPMF_shareTies _).1 b)
      _ = _ := by rw [← sum_mul, (isPMF_shareTies _).2, one_mul]
  have hg : ∀ θ a, gap (bandit L θ) r a = best (bandit L θ) r - armMean L r a θ := fun _ _ => rfl
  simp only [Design.regret, hb, hg, mul_sub, sum_sub_distrib, ← sum_mul, hα.2, one_mul]

/-- **The regret of a rule on beliefs is the regret of its policy, averaged over the prior.** -/
theorem cumRegret_eq_sum_regret [Nonempty A] {act : (Θ → ℝ) → A → ℝ}
    (hact : ∀ q, IsPMF q → IsPMF (act q)) (hp : IsPMF p) (hL : ∀ a θ, IsPMF (L a θ))
    (n : ℕ) :
    cumRegret act (fun θ => shareTies fun a => armMean L r a θ) L r n p =
      ∑ θ, p θ * regret (beliefPolicy act L p) (bandit L θ) r n := by
  have key : ∀ n h,
      cumRegret act (fun θ => shareTies fun a => armMean L r a θ) L r n (belief L p h) =
        ∑ θ, belief L p h θ * (play (beliefPolicy act L p) (bandit L θ) (loss (bandit L θ) r) n h -
          loss (bandit L θ) r h) := by
    intro n
    induction n with
    | zero => intro h; simp [cumRegret, play]
    | succ n ih =>
      intro h
      have hq := isPMF_belief hp hL h
      set q := belief L p h with hqd
      have hα := hact q hq
      rw [cumRegret, design_regret_eq hα]
      have e1 : ∀ a y, predicted q (L a) y * cumRegret act
          (fun θ => shareTies fun a => armMean L r a θ) L r n (updated q (L a) y) =
          ∑ θ, q θ * L a θ y * (play (beliefPolicy act L p) (bandit L θ) (loss (bandit L θ) r) n
            ((a, y) :: h) - (loss (bandit L θ) r h + gap (bandit L θ) r a)) := by
        intro a y
        have hl0 : ∀ θ y, 0 ≤ L a θ y := fun θ => (hL a θ).1
        rcases (predicted_nonneg hq hl0 y).eq_or_lt with h0 | h0
        · have hz : ∀ θ, q θ * L a θ y = 0 := fun θ => by
            rw [← predicted_mul_updated hq hl0, ← h0, zero_mul]
          simp [← h0, hz]
        · have := ih ((a, y) :: h)
          rw [show belief L p ((a, y) :: h) = updated q (L a) y from
            ite_eq_right h0.ne'] at this
          rw [this, mul_sum]
          refine sum_congr rfl fun θ _ => ?_
          rw [← mul_assoc, predicted_mul_updated hq hl0]
          simp only [loss, List.map_cons, List.sum_cons]
          ring
      have e2 : ∀ a, ∑ y, predicted q (L a) y * cumRegret act
          (fun θ => shareTies fun a => armMean L r a θ) L r n (updated q (L a) y) =
          ∑ θ, q θ * (∑ y, L a θ y * play (beliefPolicy act L p) (bandit L θ)
            (loss (bandit L θ) r) n ((a, y) :: h) -
              (loss (bandit L θ) r h + gap (bandit L θ) r a)) := by
        intro a
        simp only [e1]
        rw [sum_comm]
        refine sum_congr rfl fun θ _ => ?_
        simp only [mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib, ← sum_mul, (hL a θ).2, one_mul]
      have e3 : ∀ a, ∑ θ, q θ * gap (bandit L θ) r a + ∑ θ, q θ * (∑ y, L a θ y *
          play (beliefPolicy act L p) (bandit L θ) (loss (bandit L θ) r) n ((a, y) :: h) -
            (loss (bandit L θ) r h + gap (bandit L θ) r a)) =
          ∑ θ, q θ * (∑ y, L a θ y * play (beliefPolicy act L p) (bandit L θ)
            (loss (bandit L θ) r) n ((a, y) :: h) - loss (bandit L θ) r h) := fun a => by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun θ _ => by ring
      simp only [e2]
      rw [← sum_add_distrib]
      simp only [← mul_add, e3]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun θ _ => ?_
      have e4 : play (beliefPolicy act L p) (bandit L θ) (loss (bandit L θ) r) (n + 1) h =
          ∑ a, act q a * ∑ y, L a θ y * play (beliefPolicy act L p) (bandit L θ)
            (loss (bandit L θ) r) n ((a, y) :: h) := rfl
      rw [e4]
      have e5 : loss (bandit L θ) r h = ∑ a, act q a * loss (bandit L θ) r h := by
        rw [← sum_mul, hα.2, one_mul]
      conv_rhs => rw [e5, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun a _ => by ring
  have := key n []
  rw [show belief L p [] = p from rfl] at this
  rw [this]
  refine sum_congr rfl fun θ _ => ?_
  rw [regret_eq_play_loss (l := bandit L θ) (isPolicy_beliefPolicy hact hp hL) fun a => hL a θ]
  simp [loss]

/-- **Thompson sampling as a bandit policy**, with the regret averaged over the prior. -/
theorem thompson_policy_regret_le [Nonempty A] (hp : IsPMF p) (hL : ∀ a θ, IsPMF (L a θ))
    (hr : ∀ y, r y ∈ Set.Icc 0 1) (n : ℕ) :
    ∑ θ, p θ * regret (beliefPolicy (fun q => drawProb q fun θ =>
      shareTies fun a => armMean L r a θ) L p) (bandit L θ) r n ≤
      √(Fintype.card A * n * Real.log (Fintype.card A) / 2) := by
  rw [← cumRegret_eq_sum_regret (fun q hq => isPMF_drawProb hq fun θ => isPMF_shareTies _) hp hL]
  exact thompson_regret_le_log_card hp (fun θ => isPMF_shareTies _) hL hr n

/-- **No rule on beliefs does better than `√(|A| n) / 24`**: there is a family of bandits on which
every rule loses at least this much on average over the uniform prior. -/
theorem cumRegret_ge [DecidableEq A] {n : ℕ} (hA : 2 ≤ Fintype.card A)
    (hn : Fintype.card A ≤ n) :
    ∃ L : A → A → Bool → ℝ, (∀ a θ, IsPMF (L a θ)) ∧
      ∀ act : (A → ℝ) → A → ℝ, (∀ q, IsPMF q → IsPMF (act q)) →
        √(Fintype.card A * n) / 24 ≤
          cumRegret act (fun θ => shareTies fun a => armMean L coinReward a θ) L coinReward n
            fun _ => 1 / (Fintype.card A : ℝ) := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hK : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hn' : (Fintype.card A : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : √((Fintype.card A : ℝ) / n) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one (hK.trans_le hn')).mpr hn')
  have hL : ∀ a θ, IsPMF (hidden (A := A) (√((Fintype.card A : ℝ) / n) / 6) θ a) := fun a θ =>
    isPMF_hidden (by positivity) (by linarith) θ a
  refine ⟨fun a θ => hidden (√((Fintype.card A : ℝ) / n) / 6) θ a, hL, fun act hact => ?_⟩
  have hp : IsPMF fun _ : A => 1 / (Fintype.card A : ℝ) := ⟨fun _ => by positivity, by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hK.ne']⟩
  rw [cumRegret_eq_sum_regret hact hp hL, ← mul_sum, one_div_mul_eq_div]
  exact sum_regret_ge (isPolicy_beliefPolicy hact hp hL) hA hn

/-- **UCB1 is good for every prior**, although it does not use the prior. -/
theorem ucb_bayes_regret_le [Nonempty A] [DecidableEq A] {π : List (A × Y) → A → ℝ}
    (hπ : IsPolicy π) (hu : IsUCB r π) (hp : IsPMF p) (hL : ∀ a θ, IsPMF (L a θ))
    (hr : ∀ y, r y ∈ Set.Icc 0 1) (n : ℕ) :
    ∑ θ, p θ * regret π (bandit L θ) r n ≤
      √(8 * Fintype.card A * n * Real.log n) + 7 / 2 * Fintype.card A := by
  calc _ ≤ ∑ θ, p θ * (√(8 * Fintype.card A * n * Real.log n) + 7 / 2 * Fintype.card A) :=
        sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
          (ucb_regret_le_sqrt hπ hu (fun a => hL a θ) hr n) (hp.1 θ)
    _ = _ := by rw [← sum_mul, hp.2, one_mul]

end BayesianStatistics.Bandit
