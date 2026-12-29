/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Design.ExpectedInformation

/-!
# Information about a hypothesis is not submodular

The parameter is a pair of fair coins and experiment `i` reads coin `i` without error.  The
hypothesis is that the coins differ.

* Each experiment alone teaches nothing about the hypothesis (`info_single`).
* Both together settle it (`info_both`).
* So the information about a hypothesis is not submodular (`info_not_isSubmodular`), and the
  guarantees for greedy selection do not apply to it: a program that ranks experiments by what
  each teaches about the hypothesis sees no reason to run either.

The information about the parameter itself is submodular
(`Design.expectedInfo_isSubmodular`), and it bounds the information about every hypothesis
(`Design.mutualInfo_comp_left_le`).
-/

namespace BayesianStatistics.Counterexamples

open Finset BayesianStatistics.Finite BayesianStatistics.Design

/-- Two fair coins. -/
noncomputable def coins : Bool × Bool → ℝ := fun _ => 1 / 4

/-- Experiment `i` reads one of the coins. -/
def readCoin (i : Bool) (ω : Bool × Bool) : Bool := if i then ω.1 else ω.2

/-- The hypothesis: the coins differ. -/
def differ (ω : Bool × Bool) : Bool := xor ω.1 ω.2

theorem isPMF_coins : IsPMF coins :=
  ⟨fun _ => by norm_num [coins], by norm_num [coins]⟩

/-- **One coin alone says nothing** about whether the coins differ. -/
theorem info_single (i : Bool) :
    mutualInfo coins differ (results readCoin {i}) = 0 := by
  rw [← condMutualInfo_const isPMF_coins ()]
  refine condMutualInfo_eq_zero isPMF_coins fun ω _ => ?_
  rcases ω with ⟨a, b⟩
  cases i <;> cases a <;> cases b <;>
    simp [cell, Fintype.sum_prod_type, results_eq_iff, differ, readCoin, coins] <;> norm_num

/-- **Both coins settle the question**: one full bit. -/
theorem info_both : mutualInfo coins differ (results readCoin {true, false}) = Real.log 2 := by
  have h1 : entropy coins differ = Real.log 2 := by
    simp [entropy, cell, Fintype.sum_prod_type, differ, coins]
    norm_num
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    ring
  have h2 : entropy coins (fun ω => (differ ω, results readCoin {true, false} ω)) =
      entropy coins (results readCoin {true, false}) :=
    entropy_congr fun ω ω' => by
      simp only [Prod.mk.injEq, results_eq_iff]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      have ha : ω'.1 = ω.1 := by simpa [readCoin] using h true (by simp)
      have hb : ω'.2 = ω.2 := by simpa [readCoin] using h false (by simp)
      simp [differ, ha, hb]
  unfold mutualInfo
  rw [h1, h2]
  ring

/-- **Information about a hypothesis need not have diminishing returns.** -/
theorem info_not_isSubmodular :
    ¬ IsSubmodular fun S => mutualInfo coins differ (results readCoin S) := by
  intro h
  have h1 := h (empty_subset {false}) true (by simp)
  simp only [insert_empty_eq] at h1
  rw [info_both, info_single, info_single, mutualInfo_results_empty isPMF_coins] at h1
  have := Real.log_pos (one_lt_two : (1 : ℝ) < 2)
  linarith

end BayesianStatistics.Counterexamples
