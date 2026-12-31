/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Finite.Monitoring

/-!
# A hypothesis whose meaning changes during the study

`Finite.stopped_belief` and `Finite.ever_convinced_le` are about one fixed set of parameter
values.  A program can break this without notice, for example when the claim "items with this
feature succeed" is evaluated on an imagined item before the first real item exists, and on the
real items afterwards.

Here the results are tosses of a fair coin and teach nothing about the parameter.  Before the
first result the claim is `{true}`, with probability `1/20`.  From then on it is `{false}`.

* `posterior_unchanged`: nothing is learned.
* `belief_jumps`: the belief in the claim still rises from `1/20` to `19/20`.
* `moving_claim_always_convinces`: a threshold of `9/10` is passed with certainty, against the
  bound `(1/20) / (9/10) = 1/18` for a fixed claim (`fixed_claim_bound`).
* `original_claim_false`: whoever adopts the claim then and reads it as it was first written is
  wrong with probability `19/20`.

`Finite.stopped_adopt_error` is not contradicted: the claim *as it reads at the time of adoption*
is reliable.  What fails is comparing beliefs over time and keeping the first wording.
-/

namespace BayesianStatistics.Counterexamples

open Finset BayesianStatistics.Finite

/-- The parameter is `true` with probability `1/20`. -/
def rarePrior (θ : Bool) : ℚ := if θ then 1 / 20 else 19 / 20

/-- Results that do not depend on the parameter. -/
def fairToss (_ : Bool) (_ : List Bool) (_ : Bool) : ℚ := 1 / 2

/-- The claim before and after the first result. -/
def movingClaim : List Bool → Finset Bool
  | [] => {true}
  | _ :: _ => {false}

theorem historyLik_fairToss (θ : Bool) (h : List Bool) :
    historyLik (fairToss θ) h = (1 / 2) ^ h.length := by
  induction h with
  | nil => simp [historyLik]
  | cons y h ih => rw [historyLik, ih, List.length_cons, pow_succ, fairToss]

theorem posterior_unchanged (h : List Bool) :
    posterior rarePrior (fun θ => historyLik (fairToss θ) h) = rarePrior := by
  have : (0 : ℚ) < (1 / 2) ^ h.length := by positivity
  funext θ
  simp only [posterior_apply, evidence_eq_sum, historyLik_fairToss, Fintype.sum_bool, rarePrior]
  cases θ <;> simp <;> field_simp <;> norm_num

theorem beliefAfter_eq (h : List Bool) (A : Finset Bool) :
    beliefAfter rarePrior fairToss h A = ∑ θ ∈ A, rarePrior θ := by
  rw [beliefAfter, belief, posterior_unchanged]

/-- **The belief moves although nothing is learned.** -/
theorem belief_jumps (y : Bool) (h : List Bool) :
    beliefAfter rarePrior fairToss [] (movingClaim []) = 1 / 20 ∧
      beliefAfter rarePrior fairToss (y :: h) (movingClaim (y :: h)) = 19 / 20 := by
  simp [beliefAfter_eq, movingClaim, rarePrior]

/-- The rule: stop and adopt as soon as the belief in the claim, as it reads now, is `9/10`. -/
def looksConvincing (h : List Bool) : Prop :=
  9 / 10 ≤ beliefAfter rarePrior fairToss h (movingClaim h)

instance : DecidablePred looksConvincing := fun _ => inferInstanceAs (Decidable (_ ≤ _))

theorem not_looksConvincing_nil : ¬looksConvincing [] := by
  rw [looksConvincing, beliefAfter_eq]; norm_num [movingClaim, rarePrior]

theorem looksConvincing_cons (y : Bool) (h : List Bool) : looksConvincing (y :: h) := by
  rw [looksConvincing, (belief_jumps y h).2]; norm_num

theorem stopped_moving (F : List Bool → ℚ) (θ : Bool) (n : ℕ) :
    stopped (fairToss θ) looksConvincing F (n + 1) [] = (F [true] + F [false]) / 2 := by
  have h : ∀ y, stopped (fairToss θ) looksConvincing F n [y] = F [y] := fun y => by
    cases n <;> simp [stopped, looksConvincing_cons]
  rw [stopped, ite_eq_right not_looksConvincing_nil]
  simp only [h, Fintype.sum_bool, fairToss]
  ring

/-- **A moving claim always convinces.** -/
theorem moving_claim_always_convinces (n : ℕ) :
    ∑ θ, rarePrior θ * stopped (fairToss θ) looksConvincing
      (fun h => if looksConvincing h then 1 else 0) (n + 1) [] = 1 := by
  simp only [stopped_moving, looksConvincing_cons]
  norm_num [rarePrior]

/-- The claim in its first wording convinces with probability at most `1/18`. -/
theorem fixed_claim_bound (n : ℕ) :
    ∑ θ, rarePrior θ * everReaches rarePrior fairToss {true} (9 / 10) n θ ≤ 1 / 18 := by
  refine (ever_convinced_le (fun θ => ?_) (fun θ h => ⟨fun y => ?_, ?_⟩) {true}
    (by norm_num) n).trans_eq ?_
  · cases θ <;> norm_num [rarePrior]
  · norm_num [fairToss]
  · norm_num [fairToss]
  · norm_num [rarePrior]

/-- **Reading the adopted claim in its first wording is wrong 19 times out of 20.** -/
theorem original_claim_false (n : ℕ) :
    ∑ θ, rarePrior θ * stopped (fairToss θ) looksConvincing
      (fun h => if looksConvincing h ∧ θ ∉ movingClaim [] then 1 else 0) (n + 1) [] = 19 / 20 := by
  simp only [stopped_moving, looksConvincing_cons, movingClaim]
  norm_num [rarePrior]

end BayesianStatistics.Counterexamples
