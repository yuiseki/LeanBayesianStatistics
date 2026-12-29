/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Design.Entropy
import LeanBayesianStatistics.Design.ValueOfInformation
import LeanBayesianStatistics.Finite.Pinsker

/-!
# Thompson sampling

An arm `a` gives the result `y` with probability `L a θ y`, and the result is worth
`r y ∈ [0, 1]`.  **Thompson sampling** draws a parameter from the current belief and plays an arm
that is best for the drawn parameter.  It then updates the belief with the result.

* `shareTies m`: the best arms for the values `m`, each with the same probability.
* `drawProb p o a`: the probability of playing `a` when `θ` is drawn from the belief `p` and the
  arm from `o θ`.  With `o θ` the best arms for `θ`, this is the probability that `a` is the best
  arm (**probability matching**), and it is a probability distribution
  (`isPMF_drawProb`).
* `cumRegret act o L r n p`: the expected loss in `n` rounds against playing `o θ` with the true
  `θ` known, for a rule `act` that turns a belief into probabilities of the arms.
* `regret_sq_le_information`: **what a round of Thompson sampling loses is paid for by what it
  learns** about the best arm.
* `thompson_regret_le`: the expected loss in `n` rounds is at most
  `√(|A| n H / 2)`, where `H` is the entropy of the best arm under the prior, hence at most
  `√(|A| n log |A| / 2)` (`thompson_regret_le_log_card`).  The loss per round vanishes.

The proof follows Russo and Van Roy (2016).  The bound is an average over the prior.  It holds for
any comparison `o`, also one that is not optimal.

Playing the arm that is most probably the best, instead of drawing, has no such guarantee; see
`Counterexamples/Thompson.lean`.
-/

namespace BayesianStatistics.Design

open Finset BayesianStatistics.Finite

variable {Θ A Y : Type*} [Fintype Θ] [Fintype A] [Fintype Y]

/-! ## The best arms, with ties shared -/

open scoped Classical in
/-- Every arm of largest value, with the same probability. -/
noncomputable def shareTies (m : A → ℝ) (a : A) : ℝ :=
  if ∀ b, m b ≤ m a then 1 / (#{a | ∀ b, m b ≤ m a} : ℝ) else 0

theorem isPMF_shareTies [Nonempty A] (m : A → ℝ) : IsPMF (shareTies m) := by
  classical
  refine ⟨fun a => by unfold shareTies; split_ifs <;> positivity, ?_⟩
  obtain ⟨a, ha⟩ := Finite.exists_max m
  have hc : (#{a | ∀ b, m b ≤ m a} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_ne_zero_of_mem (mem_filter.mpr ⟨mem_univ a, ha⟩))
  unfold shareTies
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  convert mul_one_div_cancel hc

/-- Playing the best arms earns the largest value. -/
theorem le_sum_shareTies [Nonempty A] (m : A → ℝ) (a : A) : m a ≤ ∑ b, shareTies m b * m b := by
  calc m a = ∑ b, shareTies m b * m a := by rw [← sum_mul, (isPMF_shareTies m).2, one_mul]
    _ ≤ _ := sum_le_sum fun b _ => by
      unfold shareTies
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left (h a) (by positivity)
      · simp

theorem shareTies_eq_of_lt [DecidableEq A] {m : A → ℝ} {a : A} (h : ∀ b, b ≠ a → m b < m a) :
    shareTies m = fun b => if b = a then 1 else 0 := by
  classical
  have h1 : ∀ b, (∀ c, m c ≤ m b) ↔ b = a := fun b =>
    ⟨fun hb => by_contra fun hne => (h b hne).not_ge (hb a), fun hb c => by
      subst hb
      rcases eq_or_ne c b with rfl | hc
      · exact le_rfl
      · exact (h c hc).le⟩
  funext b
  simp only [shareTies, h1]
  simp [filter_eq']

/-! ## Playing against a belief -/

/-- The probability of playing `a` when `θ` is drawn from `p` and the arm from `o θ`. -/
noncomputable def drawProb (p : Θ → ℝ) (o : Θ → A → ℝ) (a : A) : ℝ := ∑ θ, p θ * o θ a

/-- The expected value of arm `a` when the parameter is `θ`. -/
noncomputable def armMean (L : A → Θ → Y → ℝ) (r : Y → ℝ) (a : A) (θ : Θ) : ℝ := ∑ y, L a θ y * r y

/-- The expected loss of one round against `o`, when the arm is played with probability `α`. -/
noncomputable def regret (α : A → ℝ) (o : Θ → A → ℝ) (L : A → Θ → Y → ℝ) (r : Y → ℝ)
    (p : Θ → ℝ) : ℝ :=
  ∑ θ, p θ * ∑ b, o θ b * armMean L r b θ - ∑ a, α a * ∑ θ, p θ * armMean L r a θ

/-- The expected loss of `n` rounds.  The rule `act` sees the current belief, which is updated
after each result. -/
noncomputable def cumRegret (act : (Θ → ℝ) → A → ℝ) (o : Θ → A → ℝ) (L : A → Θ → Y → ℝ)
    (r : Y → ℝ) : ℕ → (Θ → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, p => regret (act p) o L r p +
      ∑ a, act p a * ∑ y, predicted p (L a) y * cumRegret act o L r n (updated p (L a) y)

/-- The uncertainty about the best arm. -/
noncomputable def armEntropy (o : Θ → A → ℝ) (p : Θ → ℝ) : ℝ := ∑ a, Real.negMulLog (drawProb p o a)

variable {p : Θ → ℝ} {o : Θ → A → ℝ} {L : A → Θ → Y → ℝ} {r : Y → ℝ}

/-- **Probability matching**: the probabilities that each arm is the best add up to one. -/
theorem isPMF_drawProb (hp : IsPMF p) (ho : ∀ θ, IsPMF (o θ)) : IsPMF (drawProb p o) := by
  refine ⟨fun a => sum_nonneg fun θ _ => mul_nonneg (hp.1 θ) ((ho θ).1 a), ?_⟩
  simp only [drawProb]
  rw [sum_comm]
  simp only [← mul_sum, (ho _).2, mul_one, hp.2]

theorem armEntropy_nonneg (hp : IsPMF p) (ho : ∀ θ, IsPMF (o θ)) : 0 ≤ armEntropy o p :=
  sum_nonneg fun a _ => Real.negMulLog_nonneg ((isPMF_drawProb hp ho).1 a) (by
    rw [← (isPMF_drawProb hp ho).2]
    exact single_le_sum (f := drawProb p o) (fun a _ => (isPMF_drawProb hp ho).1 a) (mem_univ a))

theorem armEntropy_le_log_card [Nonempty A] (hp : IsPMF p) (ho : ∀ θ, IsPMF (o θ)) :
    armEntropy o p ≤ Real.log (Fintype.card A) := by
  classical
  have h := entropy_le_log_card (P := drawProb p o) (X := id) (isPMF_drawProb hp ho)
  refine le_trans (le_of_eq ?_) h
  simp [armEntropy, entropy, cell, Real.negMulLog]

/-- No rule beats the best arms: the loss against them is never negative. -/
theorem regret_nonneg [Nonempty A] {α : A → ℝ} (hp : IsPMF p) (hα : IsPMF α) :
    0 ≤ regret α (fun θ => shareTies fun a => armMean L r a θ) L r p := by
  refine sub_nonneg.mpr ?_
  calc ∑ a, α a * ∑ θ, p θ * armMean L r a θ
      = ∑ θ, p θ * ∑ a, α a * armMean L r a θ := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun θ _ => sum_congr rfl fun a _ => by ring
    _ ≤ _ := sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (by
        calc ∑ a, α a * armMean L r a θ ≤ ∑ a, α a * ∑ b, shareTies (fun a => armMean L r a θ) b *
              armMean L r b θ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
                (le_sum_shareTies (fun a => armMean L r a θ) a) (hα.1 a)
          _ = _ := by rw [← sum_mul, hα.2, one_mul]) (hp.1 θ)

/-! ## Information about the best arm -/

/-- The joint probability that `b` is the arm of the comparison and `y` the result of a play
with likelihood `l`. -/
noncomputable def jointArm (p : Θ → ℝ) (o : Θ → A → ℝ) (l : Θ → Y → ℝ) (b : A) (y : Y) : ℝ :=
  ∑ θ, p θ * o θ b * l θ y

/-- The expected fall of the uncertainty about the best arm after one play. -/
noncomputable def armInfo (p : Θ → ℝ) (o : Θ → A → ℝ) (l : Θ → Y → ℝ) : ℝ :=
  armEntropy o p - ∑ y, predicted p l y * armEntropy o (updated p l y)

variable {l : Θ → Y → ℝ}

omit [Fintype A] [Fintype Y] in
theorem jointArm_nonneg (hp : IsPMF p) (ho : ∀ θ a, 0 ≤ o θ a) (hl : ∀ θ y, 0 ≤ l θ y) (b : A)
    (y : Y) : 0 ≤ jointArm p o l b y :=
  sum_nonneg fun θ _ => mul_nonneg (mul_nonneg (hp.1 θ) (ho θ b)) (hl θ y)

omit [Fintype A] in
theorem sum_jointArm_right (hl : ∀ θ, IsPMF (l θ)) (b : A) :
    ∑ y, jointArm p o l b y = drawProb p o b := by
  simp only [jointArm]
  rw [sum_comm]
  simp only [← mul_sum, (hl _).2, mul_one, drawProb]

omit [Fintype Y] in
theorem sum_jointArm_left (ho : ∀ θ, IsPMF (o θ)) (y : Y) :
    ∑ b, jointArm p o l b y = predicted p l y := by
  simp only [jointArm, predicted, evidence_eq_sum]
  rw [sum_comm]
  simp only [← sum_mul, ← mul_sum, (ho _).2, mul_one]

omit [Fintype A] [Fintype Y] in
theorem predicted_mul_drawProb (hp : IsPMF p) (hl : ∀ θ y, 0 ≤ l θ y) (b : A) (y : Y) :
    predicted p l y * drawProb (updated p l y) o b = jointArm p o l b y := by
  simp only [drawProb, jointArm, mul_sum, ← mul_assoc, predicted_mul_updated hp hl]
  exact sum_congr rfl fun θ _ => by ring

omit [Fintype Y] in
theorem predicted_mul_armEntropy (hp : IsPMF p) (hl : ∀ θ y, 0 ≤ l θ y) (y : Y) :
    predicted p l y * armEntropy o (updated p l y) =
      -∑ b, jointArm p o l b y * Real.log (jointArm p o l b y / predicted p l y) := by
  simp only [armEntropy, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← predicted_mul_drawProb hp hl b y]
  by_cases h : predicted p l y = 0
  · simp [h]
  · rw [mul_div_cancel_left₀ _ h, Real.negMulLog]
    ring

/-- **Learning about the best arm.**  The information of a play is at least twice the squared
change that knowing the best arm `b` would make to the expected value, averaged over `b`. -/
theorem sum_sq_le_armInfo (hp : IsPMF p) (ho : ∀ θ, IsPMF (o θ)) (hl : ∀ θ, IsPMF (l θ))
    (hr : ∀ y, r y ∈ Set.Icc 0 1) :
    ∑ b, 2 * drawProb p o b * ((∑ y, jointArm p o l b y * r y) / drawProb p o b -
      ∑ y, predicted p l y * r y) ^ 2 ≤ armInfo p o l := by
  have hj := jointArm_nonneg (o := o) (l := l) hp (fun θ => (ho θ).1) fun θ => (hl θ).1
  have e : armInfo p o l = ∑ b, (Real.negMulLog (drawProb p o b) +
      ∑ y, jointArm p o l b y * Real.log (jointArm p o l b y / predicted p l y)) := by
    rw [armInfo, sum_congr rfl fun y _ => predicted_mul_armEntropy hp (fun θ => (hl θ).1) y]
    simp only [sum_neg_distrib, sum_add_distrib, armEntropy]
    rw [sum_comm (s := (univ : Finset A))]
    ring
  rw [e]
  refine sum_le_sum fun b _ => ?_
  rcases ((isPMF_drawProb hp ho).1 b).eq_or_lt with h0 | h0
  · have hz : ∀ y, jointArm p o l b y = 0 := fun y =>
      (sum_eq_zero_iff_of_nonneg fun y _ => hj b y).mp
        ((sum_jointArm_right hl b).trans h0.symm) y (mem_univ y)
    simp [← h0, hz]
  set α := drawProb p o b with hα
  have hle : ∀ y, jointArm p o l b y ≤ predicted p l y := fun y => by
    rw [← sum_jointArm_left ho y]
    exact single_le_sum (f := fun b => jointArm p o l b y) (fun b _ => hj b y) (mem_univ b)
  have hP := two_mul_sq_sub_le_relEntropy (q := fun y => jointArm p o l b y / α)
    (P := predicted p l) (f := r)
    ⟨fun y => div_nonneg (hj b y) h0.le, by
      rw [← sum_div, sum_jointArm_right hl b]; exact div_self h0.ne'⟩
    ⟨predicted_nonneg hp fun θ => (hl θ).1, sum_predicted hp hl⟩
    (fun y hy => ((div_pos_iff_of_pos_right h0).mp hy).trans_le (hle y)) hr
  have e1 : ∑ y, jointArm p o l b y / α * r y = (∑ y, jointArm p o l b y * r y) / α := by
    rw [sum_div]; exact sum_congr rfl fun y _ => by ring
  have e2 : α * ∑ y, jointArm p o l b y / α * Real.log (jointArm p o l b y / α / predicted p l y) =
      Real.negMulLog α +
        ∑ y, jointArm p o l b y * Real.log (jointArm p o l b y / predicted p l y) := by
    have h3 : Real.negMulLog α = ∑ y, -(jointArm p o l b y * Real.log α) := by
      rw [sum_neg_distrib, ← sum_mul, sum_jointArm_right hl b, Real.negMulLog]; ring
    rw [h3, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rcases (hj b y).eq_or_lt with h | h
    · simp [← h]
    · have hy := h.trans_le (hle y)
      rw [div_right_comm, Real.log_div (div_pos h hy).ne' h0.ne']
      field_simp
      ring
  rw [e1] at hP
  have := mul_le_mul_of_nonneg_left hP h0.le
  rw [e2] at this
  linarith

/-- **The loss of one round of Thompson sampling is bounded by what it learns** about the best
arm, for every exchange rate `η`. -/
theorem regret_le_information (hp : IsPMF p) (ho : ∀ θ, IsPMF (o θ)) (hL : ∀ a θ, IsPMF (L a θ))
    (hr : ∀ y, r y ∈ Set.Icc 0 1) {η : ℝ} (hη : 0 < η) :
    regret (drawProb p o) o L r p ≤
      (∑ a, drawProb p o a * armInfo p o (L a)) / η + Fintype.card A * η / 8 := by
  have hα := isPMF_drawProb hp ho
  have hj := fun a => jointArm_nonneg (o := o) (l := L a) hp (fun θ => (ho θ).1) fun θ => (hL a θ).1
  -- the change of the expected value of `a` when `b` is known to be the best arm
  set Δ : A → A → ℝ := fun a b => (∑ y, jointArm p o (L a) b y * r y) / drawProb p o b -
    ∑ y, predicted p (L a) y * r y with hΔ
  have e : regret (drawProb p o) o L r p = ∑ a, drawProb p o a * Δ a a := by
    have e1 : ∀ a, ∑ y, predicted p (L a) y * r y = ∑ θ, p θ * armMean L r a θ := fun a => by
      simp only [predicted, evidence_eq_sum, armMean, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun θ _ => sum_congr rfl fun y _ => by ring
    have e2 : ∑ θ, p θ * ∑ b, o θ b * armMean L r b θ =
        ∑ a, ∑ y, jointArm p o (L a) a y * r y := by
      simp only [jointArm, armMean, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun θ _ => by ring
    rw [regret, e2, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← e1, hΔ]
    by_cases h : drawProb p o a = 0
    · have hz : ∀ y, jointArm p o (L a) a y = 0 := fun y =>
        (sum_eq_zero_iff_of_nonneg fun y _ => hj a a y).mp
          ((sum_jointArm_right (hL a) a).trans h) y (mem_univ y)
      simp [h, hz]
    · dsimp only
      rw [mul_sub, mul_div_cancel₀ _ h]
  have step : ∀ a, drawProb p o a * Δ a a ≤
      drawProb p o a * armInfo p o (L a) / η + η / 8 := by
    intro a
    have h1 : 2 * drawProb p o a * Δ a a ^ 2 ≤ armInfo p o (L a) :=
      (single_le_sum (f := fun b => 2 * drawProb p o b * Δ a b ^ 2)
        (fun b _ => mul_nonneg (mul_nonneg zero_le_two (hα.1 b)) (sq_nonneg _))
        (mem_univ a)).trans (sum_sq_le_armInfo hp ho (hL a) hr)
    have h2 := mul_le_mul_of_nonneg_left h1 (hα.1 a)
    have h3 := div_le_div_of_nonneg_right h2 hη.le
    refine le_trans ?_ (add_le_add_left h3 _)
    have h4 : drawProb p o a * (2 * drawProb p o a * Δ a a ^ 2) / η + η / 8 -
        drawProb p o a * Δ a a = (4 * (drawProb p o a * Δ a a) - η) ^ 2 / (8 * η) := by
      field_simp
      ring
    have h5 : 0 ≤ (4 * (drawProb p o a * Δ a a) - η) ^ 2 / (8 * η) := by positivity
    linarith
  rw [e]
  refine (sum_le_sum fun a _ => step a).trans_eq ?_
  rw [sum_add_distrib, sum_div, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- A bound for every exchange rate gives the bound at the best rate. -/
theorem le_two_mul_sqrt {R H c : ℝ} (hH : 0 ≤ H) (hc : 0 < c)
    (h : ∀ η : ℝ, 0 < η → R ≤ H / η + c * η) : R ≤ 2 * √(H * c) := by
  by_contra hcon
  push Not at hcon
  have hR : 0 < R := (by positivity : 0 ≤ 2 * √(H * c)).trans_lt hcon
  have h1 := h (R / (2 * c)) (by positivity)
  have h2 : 4 * (H * c) < R ^ 2 := by
    have := pow_lt_pow_left₀ hcon (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (mul_nonneg hH hc.le), show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  have h3 : H / (R / (2 * c)) + c * (R / (2 * c)) - R = (4 * (H * c) - R ^ 2) / (2 * R) := by
    field_simp
    ring
  have h4 : (4 * (H * c) - R ^ 2) / (2 * R) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

/-- **The square of the loss of one round is at most `|A| / 2` times the information** that the
round gives about the best arm. -/
theorem regret_sq_le_information [Nonempty A] (hp : IsPMF p) (ho : ∀ θ, IsPMF (o θ))
    (hL : ∀ a θ, IsPMF (L a θ)) (hr : ∀ y, r y ∈ Set.Icc 0 1) :
    regret (drawProb p o) o L r p ≤
      √(Fintype.card A / 2 * ∑ a, drawProb p o a * armInfo p o (L a)) := by
  have hc : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hI : 0 ≤ ∑ a, drawProb p o a * armInfo p o (L a) := sum_nonneg fun a _ =>
    mul_nonneg ((isPMF_drawProb hp ho).1 a) ((sum_nonneg fun b _ => mul_nonneg
      (mul_nonneg zero_le_two ((isPMF_drawProb hp ho).1 b)) (sq_nonneg _)).trans
        (sum_sq_le_armInfo hp ho (hL a) hr))
  refine (le_two_mul_sqrt hI (c := Fintype.card A / 8) (by positivity) fun η hη =>
    (regret_le_information hp ho hL hr hη).trans_eq (by ring)).trans_eq ?_
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
    ← Real.sqrt_mul (by norm_num)]
  congr 1
  rw [show √4 = (2 : ℝ) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  ring

/-! ## Many rounds -/

/-- The loss of `n` rounds, for every exchange rate `η`. -/
theorem thompson_regret_le_rate (ho : ∀ θ, IsPMF (o θ)) (hL : ∀ a θ, IsPMF (L a θ))
    (hr : ∀ y, r y ∈ Set.Icc 0 1) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∀ p : Θ → ℝ, IsPMF p → cumRegret (fun p => drawProb p o) o L r n p ≤
      armEntropy o p / η + n * (Fintype.card A * η / 8) := by
  induction n with
  | zero =>
    intro p hp
    have := div_nonneg (armEntropy_nonneg hp ho) hη.le
    simpa [cumRegret] using this
  | succ n ih =>
    intro p hp
    set c := Fintype.card A * η / 8 with hc
    have hα := isPMF_drawProb hp ho
    have h1 : ∀ a, ∑ y, predicted p (L a) y *
        cumRegret (fun p => drawProb p o) o L r n (updated p (L a) y) ≤
        (armEntropy o p - armInfo p o (L a)) / η + n * c := by
      intro a
      calc _ ≤ ∑ y, predicted p (L a) y * (armEntropy o (updated p (L a) y) / η + n * c) := by
            refine sum_le_sum fun y _ => ?_
            rcases (predicted_nonneg hp (fun θ => (hL a θ).1) y).eq_or_lt with h | h
            · simp [← h]
            · exact mul_le_mul_of_nonneg_left
                (ih _ (isPMF_posterior hp.1 (fun θ => (hL a θ).1 y) h)) h.le
        _ = _ := by
            simp only [mul_add, sum_add_distrib, ← sum_mul, sum_predicted hp (hL a), one_mul,
              armInfo, sub_sub_cancel, sum_div, mul_div_assoc]
    have h2 := sum_le_sum fun a (_ : a ∈ univ) => mul_le_mul_of_nonneg_left (h1 a) (hα.1 a)
    have h3 : ∑ a, drawProb p o a * ((armEntropy o p - armInfo p o (L a)) / η + n * c) =
        armEntropy o p / η + n * c - (∑ a, drawProb p o a * armInfo p o (L a)) / η := by
      have : ∀ a, drawProb p o a * ((armEntropy o p - armInfo p o (L a)) / η + n * c) =
          drawProb p o a * (armEntropy o p / η + n * c) -
            drawProb p o a * armInfo p o (L a) / η := fun a => by ring
      simp only [this, sum_sub_distrib, ← sum_mul, hα.2, one_mul, sum_div]
    have h4 := regret_le_information hp ho hL hr hη
    rw [cumRegret]
    push_cast
    linarith

/-- **The regret of Thompson sampling.**  In `n` rounds the expected loss is at most
`√(|A| n H / 2)`, where `H` is the entropy of the best arm under the prior. -/
theorem thompson_regret_le [Nonempty A] (hp : IsPMF p) (ho : ∀ θ, IsPMF (o θ))
    (hL : ∀ a θ, IsPMF (L a θ)) (hr : ∀ y, r y ∈ Set.Icc 0 1) (n : ℕ) :
    cumRegret (fun p => drawProb p o) o L r n p ≤
      √(Fintype.card A * n * armEntropy o p / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cumRegret]
  have hc : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hH := armEntropy_nonneg hp ho
  have h := le_two_mul_sqrt hH (c := n * Fintype.card A / 8) (by positivity) fun η hη =>
    (thompson_regret_le_rate ho hL hr hη n p hp).trans_eq (by ring)
  refine h.trans_eq ?_
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [← h4, ← Real.sqrt_mul (by norm_num), h4]
  congr 1
  ring

/-- The bound without reference to the prior. -/
theorem thompson_regret_le_log_card [Nonempty A] (hp : IsPMF p) (ho : ∀ θ, IsPMF (o θ))
    (hL : ∀ a θ, IsPMF (L a θ)) (hr : ∀ y, r y ∈ Set.Icc 0 1) (n : ℕ) :
    cumRegret (fun p => drawProb p o) o L r n p ≤
      √(Fintype.card A * n * Real.log (Fintype.card A) / 2) := by
  refine (thompson_regret_le hp ho hL hr n).trans (Real.sqrt_le_sqrt ?_)
  have := mul_le_mul_of_nonneg_left (armEntropy_le_log_card hp ho)
    (by positivity : (0 : ℝ) ≤ Fintype.card A * n)
  linarith

end BayesianStatistics.Design
