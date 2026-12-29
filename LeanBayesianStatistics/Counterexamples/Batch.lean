/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Counterexamples.Design

/-!
# Two mistakes with batches

The parameter is a pair of fair coins; every experiment is free of error.

* `ranking_info`: **ranking experiments one by one and taking the top of the list** can fill a
  batch with copies.  Three experiments are equally good alone.  Two of them are copies and teach
  one bit together; the third in place of a copy gives two bits.  Greedy selection
  (`Design.expectedInfo_greedy_bound`) looks at what is already in the batch and avoids this.
* `batch_info`, `adaptive_info`: **a batch cannot react**.  With two out of three questions,
  every batch teaches one and a half bits.  Seeing the first answer before choosing the
  second question gives two bits.
-/

namespace BayesianStatistics.Counterexamples

open Finset BayesianStatistics.Finite BayesianStatistics.Design

/-- What an experiment without error teaches about the parameter is the entropy of its result. -/
theorem mutualInfo_id {Ω γ : Type*} [Fintype Ω] {P : Ω → ℝ} (R : Ω → γ) :
    mutualInfo P id R = entropy P R := by
  unfold mutualInfo
  rw [entropy_congr (X := fun ω => (id ω, R ω)) (X' := id) (by simp +contextual)]
  ring

/-- Experiments `0` and `1` both read the first coin, experiment `2` reads the second. -/
def reader (i : Fin 3) (ω : Bool × Bool) : Bool := if i = 2 then ω.2 else ω.1

theorem log_half : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]

theorem log_quarter : Real.log (1 / 4) = -(2 * Real.log 2) := by
  rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

/-- Alone, all three are worth one bit. -/
theorem reader_single (i : Fin 3) : mutualInfo coins id (results reader {i}) = Real.log 2 := by
  have h : ∀ ω, cell coins (results reader {i}) ω = 1 / 2 := by
    rintro ⟨a, b⟩
    fin_cases i <;> cases a <;> cases b <;>
      simp [cell, Fintype.sum_prod_type, results_eq_iff, reader, coins] <;> norm_num
  rw [mutualInfo_id, entropy]
  simp only [h, log_half, ← sum_mul, isPMF_coins.2]
  ring

/-- **The top of the list can be two copies**: one bit instead of two, although every experiment
alone is as good as any other. -/
theorem ranking_info : mutualInfo coins id (results reader {0, 1}) = Real.log 2 ∧
    mutualInfo coins id (results reader {0, 2}) = 2 * Real.log 2 := by
  constructor
  · rw [← reader_single 0, mutualInfo_id, mutualInfo_id]
    exact entropy_congr fun ω ω' => by simp [results_eq_iff, reader]
  · have h : ∀ ω, cell coins (results reader {0, 2}) ω = 1 / 4 := by
      rintro ⟨a, b⟩
      cases a <;> cases b <;>
        simp [cell, Fintype.sum_prod_type, results_eq_iff, reader, coins]
    rw [mutualInfo_id, entropy]
    simp only [h, log_quarter, ← sum_mul, isPMF_coins.2]
    ring

/-- Question `0` asks for the first coin, `1` whether both show heads, `2` whether only the second
does. -/
def question (i : Fin 3) (ω : Bool × Bool) : Bool :=
  if i = 0 then ω.1 else if i = 1 then ω.1 && ω.2 else !ω.1 && ω.2

/-- Ask question `0` first, then `1` or `2` depending on the answer. -/
def adaptiveAnswers (ω : Bool × Bool) : Bool × Bool :=
  (question 0 ω, if question 0 ω then question 1 ω else question 2 ω)

/-- **Every batch of two questions teaches one and a half bits.** -/
theorem batch_info {S : Finset (Fin 3)} (hS : #S = 2) :
    mutualInfo coins id (results question S) = 3 / 2 * Real.log 2 := by
  have h : S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} := by revert S; decide
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [mutualInfo_id, entropy]
  rcases h with rfl | rfl | rfl <;>
    simp [Fintype.sum_prod_type, cell, results_eq_iff, question, coins] <;>
    norm_num [log_half, log_quarter, h4] <;> ring

/-- **Two questions one after the other teach two bits.** -/
theorem adaptive_info : mutualInfo coins id adaptiveAnswers = 2 * Real.log 2 := by
  have h : ∀ ω, cell coins adaptiveAnswers ω = 1 / 4 := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;>
      simp [cell, Fintype.sum_prod_type, adaptiveAnswers, question, coins]
  rw [mutualInfo_id, entropy]
  simp only [h, log_quarter, ← sum_mul, isPMF_coins.2]
  ring

end BayesianStatistics.Counterexamples
