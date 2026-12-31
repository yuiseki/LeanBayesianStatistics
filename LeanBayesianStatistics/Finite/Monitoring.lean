/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Finite.Belief

/-!
# Looking at a belief again and again

A study produces results one at a time.  After each result the belief in a hypothesis is
computed, and the study may stop, adopt or discard the hypothesis, or choose the next
experiment.  This file shows which guarantees survive.

`q θ h y` is the probability of the next result `y` when the parameter is `θ` and the results so
far are `h`, the latest first.  The dependence on `h` covers experiments chosen from earlier
results.  `stopped (q θ) T F n h` is the expected value of `F` at the first history for which `T`
holds, or after `n` more results if none does.

* `stopped_adopt_error`, `stopped_discard_error`: for every stopping rule, a hypothesis adopted at
  a belief of at least `1 − ε` is false with probability at most `ε`, and the same for discarding.
  The hypothesis may even depend on the results, if it is judged as it read when it was adopted.
* `stopped_belief`: no stopping rule changes the expected belief in a fixed hypothesis.
* `ever_convinced_le`: the probability that the belief in a fixed hypothesis *ever* reaches `c`
  is at most the prior belief divided by `c`.
* `ever_adopt_false_le`: if the hypothesis is false, the probability that the belief ever reaches
  `1 − ε` is at most `ε / (1 − ε)` times the prior odds.
* `approx_adopt_error`, `approx_discard_error`: with beliefs known up to `δ`, the errors are at
  most `ε + δ`.

All of them are averages under the prior and the model, with no assumption on the number of looks.
`Counterexamples.MovingClaim` shows what fails when the hypothesis changes on the way.
-/

namespace BayesianStatistics.Finite

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Θ Y : Type*} [Fintype Θ] [Fintype Y]

/-- The expected value of `F` at the first history that satisfies `T`, or after `n` more results. -/
def stopped (q : List Y → Y → K) (T : List Y → Prop) [DecidablePred T] (F : List Y → K) :
    ℕ → List Y → K
  | 0, h => F h
  | n + 1, h => if T h then F h else ∑ y, q h y * stopped q T F n (y :: h)

/-- The probability of the history `h`, the latest result first. -/
def historyLik (q : List Y → Y → K) : List Y → K
  | [] => 1
  | y :: h => historyLik q h * q h y

/-- The belief in `A` after the history `h`. -/
def beliefAfter (p : Θ → K) (q : Θ → List Y → Y → K) (h : List Y) (A : Finset Θ) : K :=
  belief p (fun θ => historyLik (q θ) h) A

variable {p : Θ → K} {q : Θ → List Y → Y → K} {T : List Y → Prop} [DecidablePred T]

omit [Fintype Θ] [Fintype Y] in
theorem historyLik_nonneg (hq : ∀ θ h y, 0 ≤ q θ h y) (θ : Θ) : ∀ h, 0 ≤ historyLik (q θ) h
  | [] => zero_le_one
  | y :: h => mul_nonneg (historyLik_nonneg hq θ h) (hq θ h y)

/-- **The principle behind all guarantees**: what holds for the joint weights after every history
holds for every stopping rule. -/
theorem stopped_le {F G : Θ → List Y → K}
    (h : ∀ h, ∑ θ, p θ * historyLik (q θ) h * F θ h ≤ ∑ θ, p θ * historyLik (q θ) h * G θ h)
    (n : ℕ) : ∀ l, ∑ θ, p θ * historyLik (q θ) l * stopped (q θ) T (F θ) n l ≤
      ∑ θ, p θ * historyLik (q θ) l * stopped (q θ) T (G θ) n l := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro l
    by_cases hT : T l
    · simpa only [stopped, ite_eq_left hT] using h l
    · have key : ∀ F : Θ → List Y → K,
          ∑ θ, p θ * historyLik (q θ) l * stopped (q θ) T (F θ) (n + 1) l =
          ∑ y, ∑ θ, p θ * historyLik (q θ) (y :: l) * stopped (q θ) T (F θ) n (y :: l) := by
        intro F
        rw [sum_comm]
        refine sum_congr rfl fun θ _ => ?_
        rw [stopped, ite_eq_right hT, mul_sum]
        exact sum_congr rfl fun y _ => by rw [historyLik]; ring
      rw [key, key]
      exact sum_le_sum fun y _ => ih (y :: l)

/-- `stopped_le` from the start of the study. -/
theorem stopped_le_nil {F G : Θ → List Y → K}
    (h : ∀ h, ∑ θ, p θ * historyLik (q θ) h * F θ h ≤ ∑ θ, p θ * historyLik (q θ) h * G θ h)
    (n : ℕ) : ∑ θ, p θ * stopped (q θ) T (F θ) n [] ≤ ∑ θ, p θ * stopped (q θ) T (G θ) n [] := by
  simpa [historyLik] using stopped_le (T := T) h n []

omit [IsStrictOrderedRing K] [LinearOrder K] in
theorem stopped_const_mul (q : List Y → Y → K) (c : K) (F : List Y → K) (n : ℕ) :
    ∀ h, stopped q T (fun h => c * F h) n h = c * stopped q T F n h := by
  induction n with
  | zero => exact fun h => rfl
  | succ n ih =>
    intro h
    simp only [stopped, ih, mul_ite, mul_sum]
    split_ifs
    · rfl
    · exact sum_congr rfl fun y _ => by ring

omit [IsStrictOrderedRing K] [LinearOrder K] in
theorem stopped_const {q : List Y → Y → K} (hq : ∀ h, ∑ y, q h y = 1) (c : K) (n : ℕ) :
    ∀ h, stopped q T (fun _ => c) n h = c := by
  induction n with
  | zero => exact fun h => rfl
  | succ n ih => intro h; simp [stopped, ih, ← sum_mul, hq]

theorem stopped_mono {q : List Y → Y → K} (hq : ∀ h y, 0 ≤ q h y) {F G : List Y → K}
    (h : ∀ h, F h ≤ G h) (n : ℕ) : ∀ l, stopped q T F n l ≤ stopped q T G n l := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro l
    simp only [stopped]
    split_ifs
    · exact h l
    · exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _) (hq l y)

/-- The joint weight of the history and a hypothesis. -/
theorem weight_eq (hp : ∀ θ, 0 ≤ p θ) (hq : ∀ θ h y, 0 ≤ q θ h y) (h : List Y) (A : Finset Θ) :
    (∑ θ, p θ * historyLik (q θ) h) * beliefAfter p q h A = ∑ θ ∈ A, p θ * historyLik (q θ) h :=
  evidence_mul_belief (L := fun θ h => historyLik (q θ) h) hp (historyLik_nonneg hq) A h

theorem weight_nonneg (hp : ∀ θ, 0 ≤ p θ) (hq : ∀ θ h y, 0 ≤ q θ h y) (h : List Y) :
    0 ≤ ∑ θ, p θ * historyLik (q θ) h :=
  sum_nonneg fun θ _ => mul_nonneg (hp θ) (historyLik_nonneg hq θ h)

variable [DecidableEq Θ]

/-- **The error of adopting, for every stopping rule.**  `D` is the set of histories at which the
hypothesis is adopted, `A h` the hypothesis as it reads after `h`. -/
theorem stopped_adopt_error (hp : ∀ θ, 0 ≤ p θ) (hq : ∀ θ h y, 0 ≤ q θ h y)
    {A : List Y → Finset Θ} {D : List Y → Prop} [DecidablePred D] {ε : K}
    (hD : ∀ h, D h → 1 - ε ≤ beliefAfter p q h (A h)) (n : ℕ) :
    ∑ θ, p θ * stopped (q θ) T (fun h => if D h ∧ θ ∉ A h then 1 else 0) n [] ≤
      ε * ∑ θ, p θ * stopped (q θ) T (fun h => if D h then 1 else 0) n [] := by
  have := stopped_le_nil (p := p) (q := q) (T := T)
    (F := fun θ h => if D h ∧ θ ∉ A h then 1 else 0)
    (G := fun _ h => ε * if D h then 1 else 0) (fun h => ?_) n
  · simpa only [stopped_const_mul, mul_left_comm _ ε, ← mul_sum] using this
  · by_cases hd : D h
    · have h1 := mul_le_mul_of_nonneg_left (hD h hd) (weight_nonneg hp hq h)
      rw [weight_eq hp hq] at h1
      have h2 := sum_add_sum_compl (A h) fun θ => p θ * historyLik (q θ) h
      have h3 : ∑ θ, p θ * historyLik (q θ) h * (if D h ∧ θ ∉ A h then 1 else 0) =
          ∑ θ ∈ (A h)ᶜ, p θ * historyLik (q θ) h := by
        simp only [hd, true_and, mul_ite, mul_one, mul_zero, ← sum_filter]
        exact sum_congr (by ext; simp) fun _ _ => rfl
      rw [h3]
      simp only [hd, ite_true, mul_one, ← sum_mul]
      linarith
    · simp [hd]

/-- **The error of discarding, for every stopping rule.** -/
theorem stopped_discard_error (hp : ∀ θ, 0 ≤ p θ) (hq : ∀ θ h y, 0 ≤ q θ h y)
    {A : List Y → Finset Θ} {D : List Y → Prop} [DecidablePred D] {ε : K}
    (hD : ∀ h, D h → beliefAfter p q h (A h) ≤ ε) (n : ℕ) :
    ∑ θ, p θ * stopped (q θ) T (fun h => if D h ∧ θ ∈ A h then 1 else 0) n [] ≤
      ε * ∑ θ, p θ * stopped (q θ) T (fun h => if D h then 1 else 0) n [] := by
  have := stopped_le_nil (p := p) (q := q) (T := T)
    (F := fun θ h => if D h ∧ θ ∈ A h then 1 else 0)
    (G := fun _ h => ε * if D h then 1 else 0) (fun h => ?_) n
  · simpa only [stopped_const_mul, mul_left_comm _ ε, ← mul_sum] using this
  · by_cases hd : D h
    · have h1 := mul_le_mul_of_nonneg_left (hD h hd) (weight_nonneg hp hq h)
      rw [weight_eq hp hq] at h1
      have h3 : ∑ θ, p θ * historyLik (q θ) h * (if D h ∧ θ ∈ A h then 1 else 0) =
          ∑ θ ∈ A h, p θ * historyLik (q θ) h := by
        simp only [hd, true_and, mul_ite, mul_one, mul_zero, ← sum_filter]
        exact sum_congr (by ext; simp) fun _ _ => rfl
      rw [h3]
      simp only [hd, ite_true, mul_one, ← sum_mul]
      linarith
    · simp [hd]

/-- **Adopting on an approximate belief.**  If the computed belief `b` is within `δ` of the belief
whenever the hypothesis is adopted, the error grows by at most `δ`. -/
theorem approx_adopt_error (hp : ∀ θ, 0 ≤ p θ) (hq : ∀ θ h y, 0 ≤ q θ h y)
    {A : List Y → Finset Θ} {D : List Y → Prop} [DecidablePred D] {b : List Y → K} {ε δ : K}
    (hb : ∀ h, D h → |b h - beliefAfter p q h (A h)| ≤ δ) (hD : ∀ h, D h → 1 - ε ≤ b h) (n : ℕ) :
    ∑ θ, p θ * stopped (q θ) T (fun h => if D h ∧ θ ∉ A h then 1 else 0) n [] ≤
      (ε + δ) * ∑ θ, p θ * stopped (q θ) T (fun h => if D h then 1 else 0) n [] :=
  stopped_adopt_error hp hq
    (fun h hd => by linarith [hD h hd, (abs_le.mp (hb h hd)).2]) n

/-- **Discarding on an approximate belief.** -/
theorem approx_discard_error (hp : ∀ θ, 0 ≤ p θ) (hq : ∀ θ h y, 0 ≤ q θ h y)
    {A : List Y → Finset Θ} {D : List Y → Prop} [DecidablePred D] {b : List Y → K} {ε δ : K}
    (hb : ∀ h, D h → |b h - beliefAfter p q h (A h)| ≤ δ) (hD : ∀ h, D h → b h ≤ ε) (n : ℕ) :
    ∑ θ, p θ * stopped (q θ) T (fun h => if D h ∧ θ ∈ A h then 1 else 0) n [] ≤
      (ε + δ) * ∑ θ, p θ * stopped (q θ) T (fun h => if D h then 1 else 0) n [] :=
  stopped_discard_error hp hq
    (fun h hd => by linarith [hD h hd, (abs_le.mp (hb h hd)).1]) n

omit [DecidableEq Θ] in
/-- **No stopping rule can be planned to convince**: the expected belief in a fixed hypothesis at
the time of stopping is the prior belief. -/
theorem stopped_belief (hp : ∀ θ, 0 ≤ p θ) (hq : ∀ θ h, IsPMF (q θ h)) (A : Finset Θ) (n : ℕ) :
    ∑ θ, p θ * stopped (q θ) T (fun h => beliefAfter p q h A) n [] = ∑ θ ∈ A, p θ := by
  classical
  have h0 : ∀ θ h y, 0 ≤ q θ h y := fun θ h => (hq θ h).1
  have e : ∀ h, ∑ θ, p θ * historyLik (q θ) h * beliefAfter p q h A =
      ∑ θ, p θ * historyLik (q θ) h * (if θ ∈ A then 1 else 0) := fun h => by
    rw [← sum_mul, weight_eq hp h0]; simp
  have h1 := le_antisymm
    (stopped_le_nil (p := p) (q := q) (T := T) (F := fun _ h => beliefAfter p q h A)
      (G := fun θ _ => if θ ∈ A then 1 else 0) (fun h => (e h).le) n)
    (stopped_le_nil (p := p) (q := q) (T := T) (F := fun θ _ => if θ ∈ A then 1 else 0)
      (G := fun _ h => beliefAfter p q h A) (fun h => (e h).ge) n)
  rw [h1]
  simp [stopped_const fun h => (hq _ h).2]

omit [DecidableEq Θ] in
/-- The probability that the belief in `A` reaches `c` within `n` results. -/
def everReaches (p : Θ → K) (q : Θ → List Y → Y → K) (A : Finset Θ) (c : K) (n : ℕ) (θ : Θ) : K :=
  stopped (q θ) (fun h => c ≤ beliefAfter p q h A)
    (fun h => if c ≤ beliefAfter p q h A then 1 else 0) n []

omit [DecidableEq Θ] in
theorem everReaches_nonneg (hq : ∀ θ h, IsPMF (q θ h)) (A : Finset Θ) (c : K) (n : ℕ) (θ : Θ) :
    0 ≤ everReaches p q A c n θ := by
  rw [← stopped_const (T := fun h => c ≤ beliefAfter p q h A) (fun h => (hq θ h).2) 0 n []]
  exact stopped_mono (fun h => (hq θ h).1) (fun h => by split_ifs <;> simp) n []

omit [DecidableEq Θ] in
theorem everReaches_le_one (hq : ∀ θ h, IsPMF (q θ h)) (A : Finset Θ) (c : K) (n : ℕ) (θ : Θ) :
    everReaches p q A c n θ ≤ 1 := by
  rw [← stopped_const (T := fun h => c ≤ beliefAfter p q h A) (fun h => (hq θ h).2) 1 n []]
  exact stopped_mono (fun h => (hq θ h).1) (fun h => by split_ifs <;> simp) n []

omit [DecidableEq Θ] in
/-- Reaching the belief `c` weighs at least a share `c` on the hypothesis. -/
theorem mul_everReaches_le (hp : ∀ θ, 0 ≤ p θ) (hq : ∀ θ h, IsPMF (q θ h)) (A : Finset Θ) (c : K)
    (n : ℕ) :
    c * ∑ θ, p θ * everReaches p q A c n θ ≤ ∑ θ ∈ A, p θ * everReaches p q A c n θ := by
  classical
  have h0 : ∀ θ h y, 0 ≤ q θ h y := fun θ h => (hq θ h).1
  have := stopped_le_nil (p := p) (q := q) (T := fun h => c ≤ beliefAfter p q h A)
    (F := fun _ h => c * if c ≤ beliefAfter p q h A then 1 else 0)
    (G := fun θ h => (if θ ∈ A then 1 else 0) * if c ≤ beliefAfter p q h A then 1 else 0)
    (fun h => ?_) n
  · simp only [stopped_const_mul, mul_left_comm _ c, ← mul_sum] at this
    simpa [everReaches] using this
  · by_cases hc : c ≤ beliefAfter p q h A
    · have h1 := mul_le_mul_of_nonneg_left hc (weight_nonneg hp h0 h)
      rw [weight_eq hp h0] at h1
      simpa [hc, ← sum_mul] using h1
    · simp [hc]

omit [DecidableEq Θ] in
/-- **It is unlikely that a fixed hypothesis ever looks convincing**: the belief reaches `c` at
some time with probability at most the prior belief over `c`, however often one looks. -/
theorem ever_convinced_le (hp : ∀ θ, 0 ≤ p θ) (hq : ∀ θ h, IsPMF (q θ h)) (A : Finset Θ) {c : K}
    (hc : 0 < c) (n : ℕ) : ∑ θ, p θ * everReaches p q A c n θ ≤ (∑ θ ∈ A, p θ) / c := by
  rw [le_div_iff₀' hc]
  exact (mul_everReaches_le hp hq A c n).trans (sum_le_sum fun θ _ =>
    mul_le_of_le_one_right (hp θ) (everReaches_le_one hq A c n θ))

/-- **A false hypothesis is seldom ever adopted.**  Divided by the prior probability that the
hypothesis is false, this bounds the probability of ever adopting it when it is false by
`ε / (1 − ε)` times its prior odds. -/
theorem ever_adopt_false_le (hp : ∀ θ, 0 ≤ p θ) (hq : ∀ θ h, IsPMF (q θ h)) (A : Finset Θ) {ε : K}
    (h0 : 0 ≤ ε) (h1 : ε < 1) (n : ℕ) :
    ∑ θ ∈ Aᶜ, p θ * everReaches p q A (1 - ε) n θ ≤ ε / (1 - ε) * ∑ θ ∈ A, p θ := by
  have h2 := mul_everReaches_le hp hq A (1 - ε) n
  rw [← sum_add_sum_compl A] at h2
  have h3 : ∑ θ ∈ A, p θ * everReaches p q A (1 - ε) n θ ≤ ∑ θ ∈ A, p θ :=
    sum_le_sum fun θ _ => mul_le_of_le_one_right (hp θ) (everReaches_le_one hq A _ n θ)
  rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr h1)]
  linarith [mul_le_mul_of_nonneg_left h3 h0]

end BayesianStatistics.Finite
