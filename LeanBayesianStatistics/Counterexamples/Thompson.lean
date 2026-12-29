/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Design.Thompson

/-!
# Playing the arm that is most probably the best

Thompson sampling plays each arm with the probability that it is the best.  A tempting shortcut
is to compute these probabilities and always play the arm at the top of the list.

Here one arm is known to succeed half of the time.  The other succeeds with probability `9/10` or
never, and the second case is a little more probable.  The known arm is then the most probable
best arm, playing it teaches nothing, and so it is played forever: the loss is `4/25` in every
round (`favourite_regret`).  For Thompson sampling the loss per round vanishes
(`Design.thompson_regret_le`).
-/

namespace BayesianStatistics.Counterexamples

open Finset BayesianStatistics.Finite BayesianStatistics.Design

/-- The parameter says whether the uncertain arm is good. -/
noncomputable def goodPrior (good : Bool) : ℝ := if good then 2 / 5 else 3 / 5

/-- The arm `true` is known, the arm `false` is uncertain.  The result `true` is a success. -/
noncomputable def twoArms (known good success : Bool) : ℝ :=
  if known then 1 / 2 else if good then (if success then 9 / 10 else 1 / 10)
    else if success then 0 else 1

/-- A success is worth one. -/
def worth (success : Bool) : ℝ := if success then 1 else 0

/-- The best arms for each parameter. -/
noncomputable def bestArm (good : Bool) : Bool → ℝ := shareTies fun a => armMean twoArms worth a good

/-- The rule that always plays the arm that is most probably the best. -/
noncomputable def favourite (p : Bool → ℝ) : Bool → ℝ := shareTies (drawProb p bestArm)

theorem bestArm_eq (good : Bool) : bestArm good = fun a => if a = !good then 1 else 0 :=
  shareTies_eq_of_lt fun b hb => by
    cases good <;> cases b <;> simp_all [armMean, twoArms, worth]; norm_num

theorem favourite_goodPrior : favourite goodPrior = fun a => if a = true then 1 else 0 :=
  shareTies_eq_of_lt fun b hb => by
    cases b <;> simp_all [drawProb, bestArm_eq, goodPrior]; norm_num

/-- The known arm teaches nothing. -/
theorem updated_known (y : Bool) : updated goodPrior (twoArms true) y = goodPrior := by
  funext good
  cases good <;> simp [updated, posterior_apply, evidence_eq_sum, twoArms, goodPrior] <;> norm_num

/-- **Always playing the most probable best arm can lose the same amount in every round.** -/
theorem favourite_regret (n : ℕ) :
    cumRegret favourite bestArm twoArms worth n goodPrior = n * (4 / 25) := by
  induction n with
  | zero => simp [cumRegret]
  | succ n ih =>
    rw [cumRegret, favourite_goodPrior]
    have h : ∑ y, predicted goodPrior (twoArms true) y = 1 := by
      simp [predicted, evidence_eq_sum, twoArms, goodPrior]; norm_num
    have hr : regret (fun a => if a = true then 1 else 0) bestArm twoArms worth goodPrior =
        4 / 25 := by
      simp [regret, bestArm_eq, armMean, twoArms, worth, goodPrior]; norm_num
    rw [hr]
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, updated_known, ih,
      ← sum_mul, h]
    push_cast
    ring

end BayesianStatistics.Counterexamples
