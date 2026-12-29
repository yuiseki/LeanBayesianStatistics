/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Design.Entropy
import LeanBayesianStatistics.Design.Submodular

/-!
# Bayesian optimal experimental design with finitely many experiments

A parameter has prior `p`, and experiment `i` returns `y` with probability `L i θ y`.  The
results are independent given the parameter (`jointLaw`).  The value of a set `S` of
experiments is the mutual information between the parameter and the results of `S`
(`expectedInfo`).

* `mutualInfo_eq_entropy_sub`: for one experiment this is the entropy of the predicted result
  minus the expected entropy of the result given the parameter, the formula used in programs.
* `expectedInfo_monotone`, `expectedInfo_isSubmodular`: more experiments teach more, with
  diminishing returns.
* `expectedInfo_greedy_bound`: choosing `k` experiments one at a time reaches at least
  `1 − 1/e` of the best `k`.
* `atLeastOne`: the probability that at least one of the chosen experiments succeeds, with the
  uncertainty of the parameter shared between them.  It is monotone and submodular as well.
* `constrained_greedy_bound`: hence greedy selection for information plus a weight on success,
  under limits per kind or any other matroid constraint, reaches at least half of the best.

The question must be the parameter itself.  For a function of the parameter, such as the truth
of one hypothesis, monotonicity survives (`mutualInfo_results_monotone`) and submodularity does
not (`Counterexamples/Design.lean`).
-/

namespace BayesianStatistics.Design

open Finset BayesianStatistics.Finite

/-! ## Results of a set of experiments -/

section Results

variable {Ω ι τ β : Type*} [Fintype Ω] [DecidableEq ι] {P : Ω → ℝ} {Y : ι → Ω → β} {T : Ω → τ}

/-- The results of the experiments in `S`; the others are not seen. -/
def results (Y : ι → Ω → β) (S : Finset ι) (ω : Ω) (i : ι) : Option β :=
  if i ∈ S then some (Y i ω) else none

omit [Fintype Ω] in
theorem results_eq_iff {S : Finset ι} {ω ω' : Ω} :
    results Y S ω' = results Y S ω ↔ ∀ i ∈ S, Y i ω' = Y i ω := by
  simp only [funext_iff, results]
  refine forall_congr' fun i => ?_
  split_ifs with h <;> simp [h]

/-- More experiments never teach less, for any question `T`. -/
theorem mutualInfo_results_monotone (hP : IsPMF P) (Y : ι → Ω → β) (T : Ω → τ) :
    Monotone fun S => mutualInfo P T (results Y S) := by
  intro S S' h
  have e : results Y S = fun ω => (fun (y : ι → Option β) i => if i ∈ S then y i else none)
      (results Y S' ω) := by
    funext ω i
    by_cases hi : i ∈ S
    · simp [results, hi, h hi]
    · simp [results, hi]
  exact (congrArg (mutualInfo P T) e).trans_le
    (mutualInfo_comp_right_le (X := T) (Y := results Y S') hP
      fun (y : ι → Option β) i => if i ∈ S then y i else none)

theorem mutualInfo_results_empty (hP : IsPMF P) (Y : ι → Ω → β) (T : Ω → τ) :
    mutualInfo P T (results Y ∅) = 0 := by
  have e : results Y ∅ = fun _ => fun _ : ι => (none : Option β) := by
    funext ω i; simp [results]
  unfold mutualInfo
  rw [e, entropy_const hP, entropy_congr (X := fun ω => (T ω, fun _ : ι => (none : Option β)))
    (X' := T) (by simp)]
  ring

/-- The value of one more experiment is the entropy of its result given the earlier results,
minus the part of that entropy that is pure noise. -/
theorem mutualInfo_results_insert (hP : IsPMF P) {S : Finset ι} {i : ι}
    (h : CondIndepOn P (Y i) (results Y S) T) :
    mutualInfo P T (results Y (insert i S)) - mutualInfo P T (results Y S) =
      (entropy P (fun ω => (Y i ω, results Y S ω)) - entropy P (results Y S)) -
        (entropy P (fun ω => (Y i ω, T ω)) - entropy P T) := by
  have h0 := condMutualInfo_eq_zero hP h
  unfold condMutualInfo at h0
  unfold mutualInfo
  rw [entropy_congr (X := results Y (insert i S)) (X' := fun ω => (Y i ω, results Y S ω))
      (fun ω ω' => by simp [results_eq_iff]),
    entropy_congr (X := fun ω => (T ω, results Y (insert i S) ω))
      (X' := fun ω => (Y i ω, results Y S ω, T ω))
      (fun ω ω' => by simp only [Prod.mk.injEq, results_eq_iff, forall_mem_insert]; tauto),
    entropy_congr (X := fun ω => (T ω, results Y S ω)) (X' := fun ω => (results Y S ω, T ω))
      (fun ω ω' => by simp only [Prod.mk.injEq]; tauto)]
  linarith

/-- **Diminishing returns.**  If the results are conditionally independent given `T`, the
information about `T` is submodular in the set of experiments. -/
theorem mutualInfo_results_isSubmodular (hP : IsPMF P)
    (h : ∀ S : Finset ι, ∀ i ∉ S, CondIndepOn P (Y i) (results Y S) T) :
    IsSubmodular fun S => mutualInfo P T (results Y S) := by
  intro S S' hS i hi
  dsimp only
  rw [mutualInfo_results_insert hP (h S' i hi),
    mutualInfo_results_insert hP (h S i fun h => hi (hS h))]
  have h1 := entropy_submodular hP (Y i) (results Y S') (results Y S)
  rw [entropy_congr (X := fun ω => (Y i ω, results Y S' ω, results Y S ω))
      (X' := fun ω => (Y i ω, results Y S' ω)) (fun ω ω' => by
        simp only [Prod.mk.injEq, results_eq_iff]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun j hj => h.2 j (hS hj)⟩⟩),
    entropy_congr (X := fun ω => (results Y S' ω, results Y S ω)) (X' := results Y S')
      (fun ω ω' => by
        simp only [Prod.mk.injEq, results_eq_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => h j (hS hj)⟩⟩)] at h1
  linarith

end Results

/-! ## The model: prior and conditionally independent experiments -/

section Model

variable {Θ ι β : Type*} [Fintype Θ] [Fintype ι] [DecidableEq ι] [Fintype β]
  {p : Θ → ℝ} {L : ι → Θ → β → ℝ}

/-- The joint law of the parameter and the results of all experiments. -/
def jointLaw (p : Θ → ℝ) (L : ι → Θ → β → ℝ) (ω : Θ × (ι → β)) : ℝ :=
  p ω.1 * ∏ i, L i ω.1 (ω.2 i)

theorem isPMF_jointLaw (hp : IsPMF p) (hL : ∀ i θ, IsPMF (L i θ)) : IsPMF (jointLaw p L) := by
  refine ⟨fun ω => mul_nonneg (hp.1 _) (prod_nonneg fun i _ => (hL i _).1 _), ?_⟩
  simp only [jointLaw, Fintype.sum_prod_type, ← mul_sum]
  rw [← hp.2]
  refine sum_congr rfl fun θ _ => ?_
  rw [← Fintype.prod_sum fun i b => L i θ b, prod_congr rfl fun i _ => (hL i θ).2, prod_const_one,
    mul_one]

/-- The result of experiment `i`. -/
def outcome (i : ι) (ω : Θ × (ι → β)) : β := ω.2 i

/-- The probability of a parameter together with the results of `S`. -/
theorem cell_results (hL : ∀ i θ, IsPMF (L i θ)) (S : Finset ι) (ω : Θ × (ι → β)) :
    cell (jointLaw p L) (fun ω => (results outcome S ω, ω.1)) ω =
      p ω.1 * ∏ i ∈ S, L i ω.1 (ω.2 i) := by
  classical
  have h1 : ∀ ω' : Θ × (ι → β),
      (if (results outcome S ω', ω'.1) = (results outcome S ω, ω.1) then jointLaw p L ω' else 0) =
      if ω'.1 = ω.1 then
        p ω'.1 * ∏ i, (if i ∈ S → ω'.2 i = ω.2 i then L i ω'.1 (ω'.2 i) else 0) else 0 := by
    intro ω'
    simp only [Prod.mk.injEq, results_eq_iff, outcome]
    by_cases hθ : ω'.1 = ω.1
    · by_cases hS : ∀ i ∈ S, ω'.2 i = ω.2 i
      · simp only [hθ, and_true, ite_true, jointLaw]
        rw [ite_eq_left hS]
        exact congrArg _ (prod_congr rfl fun i _ => (ite_eq_left (hS i)).symm)
      · rw [ite_eq_right fun h => hS h.1, ite_eq_left hθ]
        push Not at hS
        obtain ⟨i, hi, hne⟩ := hS
        rw [prod_eq_zero (mem_univ i) (ite_eq_right fun h => hne (h hi)), mul_zero]
    · simp [hθ]
  have h2 : cell (jointLaw p L) (fun ω => (results outcome S ω, ω.1)) ω =
      ∑ ω' : Θ × (ι → β), if ω'.1 = ω.1 then
        p ω'.1 * ∏ i, (if i ∈ S → ω'.2 i = ω.2 i then L i ω'.1 (ω'.2 i) else 0) else 0 :=
    sum_congr rfl fun ω' _ => by rw [← h1 ω']; congr
  rw [h2, Fintype.sum_prod_type]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true, ← mul_sum]
  congr 1
  rw [← Fintype.prod_sum fun i b => if i ∈ S → b = ω.2 i then L i ω.1 b else 0,
    ← prod_subset (subset_univ S)]
  · exact prod_congr rfl fun i hi => by simp [hi]
  · intro i _ hi
    simp [hi, (hL i ω.1).2]

theorem condIndepOn_jointLaw (hL : ∀ i θ, IsPMF (L i θ)) (S : Finset ι) {i : ι} (hi : i ∉ S) :
    CondIndepOn (jointLaw p L) (outcome i) (results outcome S) Prod.fst := by
  intro ω _
  rw [cell_congr (X := fun ω => (outcome i ω, results outcome S ω, ω.1))
      (X' := fun ω => (results outcome (insert i S) ω, ω.1))
      (fun ω' => by simp only [Prod.mk.injEq, results_eq_iff, forall_mem_insert]; tauto),
    cell_congr (X := Prod.fst) (X' := fun ω => (results outcome ∅ ω, ω.1))
      (fun ω' => by simp [results_eq_iff]),
    cell_congr (X := fun ω => (outcome i ω, ω.1)) (X' := fun ω => (results outcome {i} ω, ω.1))
      (fun ω' => by simp [results_eq_iff]),
    cell_results hL, cell_results hL, cell_results hL, cell_results hL, prod_insert hi]
  simp only [prod_empty, prod_singleton]
  ring

/-- **Expected information** of a set of experiments about the parameter. -/
noncomputable def expectedInfo (p : Θ → ℝ) (L : ι → Θ → β → ℝ) (S : Finset ι) : ℝ :=
  mutualInfo (jointLaw p L) Prod.fst (results outcome S)

theorem expectedInfo_empty (hp : IsPMF p) (hL : ∀ i θ, IsPMF (L i θ)) :
    expectedInfo p L ∅ = 0 :=
  mutualInfo_results_empty (isPMF_jointLaw hp hL) _ _

theorem expectedInfo_monotone (hp : IsPMF p) (hL : ∀ i θ, IsPMF (L i θ)) :
    Monotone (expectedInfo p L) :=
  mutualInfo_results_monotone (isPMF_jointLaw hp hL) _ _

/-- **Expected information has diminishing returns.** -/
theorem expectedInfo_isSubmodular (hp : IsPMF p) (hL : ∀ i θ, IsPMF (L i θ)) :
    IsSubmodular (expectedInfo p L) :=
  mutualInfo_results_isSubmodular (isPMF_jointLaw hp hL) fun S _ hi => condIndepOn_jointLaw hL S hi

/-- **Choosing experiments one at a time is nearly optimal.** -/
theorem expectedInfo_greedy_bound (hp : IsPMF p) (hL : ∀ i θ, IsPMF (L i θ)) {G O : Finset ι}
    (hG : Greedy (expectedInfo p L) (fun _ => True) G) (hpos : 0 < #G) (hO : #O ≤ #G) :
    (1 - Real.exp (-1)) * expectedInfo p L O ≤ expectedInfo p L G :=
  hG.one_sub_exp_bound (expectedInfo_isSubmodular hp hL) (expectedInfo_monotone hp hL)
    (expectedInfo_empty hp hL) hpos hO

end Model

/-! ## At least one success -/

section Success

variable {Θ ι : Type*} [Fintype Θ] [DecidableEq ι] {p : Θ → ℝ} {s : ι → Θ → ℝ}

/-- The probability that at least one experiment of `S` succeeds, when experiment `i` succeeds
with probability `s i θ`, independently given `θ`. -/
def atLeastOne (p : Θ → ℝ) (s : ι → Θ → ℝ) (S : Finset ι) : ℝ :=
  1 - ∑ θ, p θ * ∏ i ∈ S, (1 - s i θ)

omit [DecidableEq ι] in
theorem atLeastOne_empty (hp : IsPMF p) : atLeastOne p s ∅ = 0 := by
  simp [atLeastOne, hp.2]

theorem atLeastOne_insert (S : Finset ι) {i : ι} (hi : i ∉ S) :
    atLeastOne p s (insert i S) - atLeastOne p s S =
      ∑ θ, p θ * (s i θ * ∏ j ∈ S, (1 - s j θ)) := by
  simp only [atLeastOne, prod_insert hi]
  rw [sub_sub_sub_cancel_left, ← sum_sub_distrib]
  exact sum_congr rfl fun θ _ => by ring

omit [DecidableEq ι] in
theorem atLeastOne_monotone (hp : IsPMF p) (h0 : ∀ i θ, 0 ≤ s i θ) (h1 : ∀ i θ, s i θ ≤ 1) :
    Monotone (atLeastOne p s) := by
  intro S S' h
  refine sub_le_sub_left (sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hp.1 θ)) _
  exact prod_le_prod_of_subset_of_le_one₀ h (fun i _ => sub_nonneg.mpr (h1 i θ))
    fun i _ _ => sub_le_self _ (h0 i θ)

/-- **The chance of at least one success has diminishing returns.** -/
theorem atLeastOne_isSubmodular (hp : IsPMF p) (h0 : ∀ i θ, 0 ≤ s i θ)
    (h1 : ∀ i θ, s i θ ≤ 1) : IsSubmodular (atLeastOne p s) := by
  intro S S' h i hi
  rw [atLeastOne_insert S' hi, atLeastOne_insert S fun h' => hi (h h')]
  refine sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (h0 i θ)) (hp.1 θ)
  exact prod_le_prod_of_subset_of_le_one₀ h (fun i _ => sub_nonneg.mpr (h1 i θ))
    fun i _ _ => sub_le_self _ (h0 i θ)

end Success

/-- **Constrained Bayesian experimental design.**  Select greedily for the expected information
plus `w` times the probability of at least one success, under a matroid constraint such as
`capMatroid`, until nothing can be added.  The result is worth at least half of any feasible
choice. -/
theorem constrained_greedy_bound {Θ ι β : Type*} [Fintype Θ] [Fintype ι] [DecidableEq ι]
    [Fintype β] {p : Θ → ℝ} {L : ι → Θ → β → ℝ} {s : ι → Θ → ℝ} (hp : IsPMF p)
    (hL : ∀ i θ, IsPMF (L i θ)) (h0 : ∀ i θ, 0 ≤ s i θ) (h1 : ∀ i θ, s i θ ≤ 1) {w : ℝ}
    (hw : 0 ≤ w) {M : Matroid ι} {G O : Finset ι}
    (hG : Greedy (fun S => expectedInfo p L S + w * atLeastOne p s S) (fun S => M.Indep ↑S) G)
    (hmax : ∀ i ∉ G, ¬ M.Indep ↑(insert i G)) (hO : M.Indep ↑O) :
    expectedInfo p L O + w * atLeastOne p s O ≤
      2 * (expectedInfo p L G + w * atLeastOne p s G) :=
  hG.matroid_bound
    ((expectedInfo_isSubmodular hp hL).add ((atLeastOne_isSubmodular hp h0 h1).const_mul hw))
    (fun _ _ h => add_le_add (expectedInfo_monotone hp hL h)
      (mul_le_mul_of_nonneg_left (atLeastOne_monotone hp h0 h1 h) hw))
    (by simp [expectedInfo_empty hp hL, atLeastOne_empty hp]) hmax hO

/-! ## The formula for one experiment -/

/-- **Information of one experiment** with prior `p` and likelihood `L`: the entropy of the
predicted result minus the expected entropy of the result given the parameter. -/
theorem mutualInfo_eq_entropy_sub {Θ β : Type*} [Fintype Θ] [Fintype β] {p : Θ → ℝ}
    {L : Θ → β → ℝ} (hL : ∀ θ, IsPMF (L θ)) :
    mutualInfo (fun ω : Θ × β => p ω.1 * L ω.1 ω.2) Prod.fst Prod.snd =
      ∑ y, Real.negMulLog (∑ θ, p θ * L θ y) - ∑ θ, p θ * ∑ y, Real.negMulLog (L θ y) := by
  classical
  have c1 : ∀ ω : Θ × β, cell (fun ω : Θ × β => p ω.1 * L ω.1 ω.2) Prod.fst ω = p ω.1 := by
    intro ω
    simp only [cell, Fintype.sum_prod_type, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ,
      ite_true, ← mul_sum, (hL _).2, mul_one]
  have c2 : ∀ ω : Θ × β, cell (fun ω : Θ × β => p ω.1 * L ω.1 ω.2) Prod.snd ω =
      ∑ θ, p θ * L θ ω.2 := by
    intro ω
    simp only [cell, Fintype.sum_prod_type, sum_ite_eq', mem_univ, ite_true]
  have c3 : ∀ ω : Θ × β, cell (fun ω : Θ × β => p ω.1 * L ω.1 ω.2) (fun ω => (ω.1, ω.2)) ω =
      p ω.1 * L ω.1 ω.2 := by
    intro ω
    simp only [cell, Prod.mk.eta, sum_ite_eq', mem_univ, ite_true]
  have e2 : entropy (fun ω : Θ × β => p ω.1 * L ω.1 ω.2) Prod.snd =
      ∑ y, Real.negMulLog (∑ θ, p θ * L θ y) := by
    simp only [entropy, c2, Fintype.sum_prod_type]
    rw [sum_comm, ← sum_neg_distrib]
    exact sum_congr rfl fun y _ => by rw [← sum_mul, Real.negMulLog]; ring
  have e3 : entropy (fun ω : Θ × β => p ω.1 * L ω.1 ω.2) (fun ω => (ω.1, ω.2)) =
      entropy (fun ω : Θ × β => p ω.1 * L ω.1 ω.2) Prod.fst +
        ∑ θ, p θ * ∑ y, Real.negMulLog (L θ y) := by
    simp only [entropy, c1, c3, Fintype.sum_prod_type, ← sum_neg_distrib, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun θ _ => sum_congr rfl fun y _ => ?_
    have := Real.negMulLog_mul (p θ) (L θ y)
    simp only [Real.negMulLog] at this ⊢
    linarith
  unfold mutualInfo
  rw [e2, e3]
  ring

end BayesianStatistics.Design
