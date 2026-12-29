/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Greedy selection for monotone submodular objectives

`f : Finset ι → ℝ` is the value of a set of experiments.  It is *submodular* if adding an
experiment helps less when more has already been chosen.

* `Greedy f Feasible G`: `G` was built by adding, one at a time, a feasible element of largest
  value.
* `Greedy.card_bound`, `Greedy.one_sub_exp_bound`: without constraints, `k` greedy steps reach
  at least `1 − 1/e` of the best value of `k` elements (Nemhauser, Wolsey, Fisher 1978).
* `Greedy.matroid_bound`: under a matroid constraint a maximal greedy set reaches at least half
  of the best value (Fisher, Nemhauser, Wolsey 1978).
* `capMatroid`: the matroid of sets with at most `cap k` elements of each kind `k`, for example
  a daily limit per theme.
* `isMaxOn_constrained_of_penalty`, `penalty_constraint_mono`: replacing a constraint `c ≤ g S`
  by a weight on `g`.

The bounds need submodularity.  `Counterexamples/Design.lean` shows a natural objective without
it, for which greedy selection sees no value in either of two experiments that together settle
the question.
-/

namespace BayesianStatistics.Design

open Finset

variable {ι : Type*} [DecidableEq ι] {f g : Finset ι → ℝ}

/-- Adding `i` to a larger set helps less. -/
def IsSubmodular (f : Finset ι → ℝ) : Prop :=
  ∀ ⦃S T : Finset ι⦄, S ⊆ T → ∀ i ∉ T, f (insert i T) - f T ≤ f (insert i S) - f S

theorem IsSubmodular.add (hf : IsSubmodular f) (hg : IsSubmodular g) :
    IsSubmodular fun S => f S + g S := fun S T h i hi => by
  have := hf h i hi; have := hg h i hi; dsimp only; linarith

theorem IsSubmodular.const_mul (hf : IsSubmodular f) {c : ℝ} (hc : 0 ≤ c) :
    IsSubmodular fun S => c * f S := fun S T h i hi => by
  have := mul_le_mul_of_nonneg_left (hf h i hi) hc; dsimp only; linarith

/-- The value of adding a set is at most the sum of the values of adding its elements. -/
theorem IsSubmodular.union_sub_le (hf : IsSubmodular f) (hm : Monotone f) (G R : Finset ι) :
    f (G ∪ R) - f G ≤ ∑ r ∈ R, (f (insert r G) - f G) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert r R hr ih =>
    rw [sum_insert hr, union_insert]
    by_cases h : r ∈ G ∪ R
    · rw [insert_eq_of_mem h]
      have := hm (subset_insert r G)
      linarith
    · have := hf (subset_union_left : G ⊆ G ∪ R) r h
      linarith

/-- `G` is the result of greedy selection among the feasible sets. -/
inductive Greedy (f : Finset ι → ℝ) (Feasible : Finset ι → Prop) : Finset ι → Prop
  | empty : Greedy f Feasible ∅
  | step {G : Finset ι} {i : ι} : Greedy f Feasible G → i ∉ G → Feasible (insert i G) →
      (∀ j ∉ G, Feasible (insert j G) → f (insert j G) ≤ f (insert i G)) →
      Greedy f Feasible (insert i G)

/-- **Greedy selection without constraints**: the remaining gap to any set of at most `k`
elements shrinks by the factor `1 − 1/k` at each step. -/
theorem Greedy.card_bound (hf : IsSubmodular f) (hm : Monotone f) {G : Finset ι}
    (hG : Greedy f (fun _ => True) G) {O : Finset ι} {k : ℕ} (hk : 0 < k) (hO : #O ≤ k) :
    f O - f G ≤ (1 - 1 / (k : ℝ)) ^ #G * (f O - f ∅) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hq : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hk']; exact_mod_cast hk
  induction hG with
  | empty => simp
  | @step G i _ hi _ hbest ih =>
    have hgain : 0 ≤ f (insert i G) - f G := sub_nonneg.mpr (hm (subset_insert i G))
    have h1 : f O - f G ≤ k * (f (insert i G) - f G) := by
      calc f O - f G ≤ f (G ∪ O) - f G := sub_le_sub_right (hm subset_union_right) _
        _ ≤ ∑ r ∈ O, (f (insert r G) - f G) := hf.union_sub_le hm G O
        _ ≤ ∑ _r ∈ O, (f (insert i G) - f G) := sum_le_sum fun r _ => by
            by_cases hr : r ∈ G
            · rw [insert_eq_of_mem hr, sub_self]; exact hgain
            · exact sub_le_sub_right (hbest r hr trivial) _
        _ = #O * (f (insert i G) - f G) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ k * (f (insert i G) - f G) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hO) hgain
    have h2 : f O - f (insert i G) ≤ (1 - 1 / (k : ℝ)) * (f O - f G) := by
      have := (div_le_iff₀' hk').mpr h1
      rw [sub_mul, one_mul, one_div_mul_eq_div]
      linarith
    rw [card_insert_of_notMem hi, pow_succ']
    calc _ ≤ (1 - 1 / (k : ℝ)) * (f O - f G) := h2
      _ ≤ (1 - 1 / (k : ℝ)) * ((1 - 1 / (k : ℝ)) ^ #G * (f O - f ∅)) :=
          mul_le_mul_of_nonneg_left ih hq
      _ = _ := by ring

/-- **The `1 − 1/e` guarantee** for `k` greedy choices against any `k` elements. -/
theorem Greedy.one_sub_exp_bound (hf : IsSubmodular f) (hm : Monotone f) (h0 : f ∅ = 0)
    {G O : Finset ι} (hG : Greedy f (fun _ => True) G) (hpos : 0 < #G) (hO : #O ≤ #G) :
    (1 - Real.exp (-1)) * f O ≤ f G := by
  have h := hG.card_bound hf hm hpos hO
  have hk : (0 : ℝ) < #G := Nat.cast_pos.mpr hpos
  have hO0 : 0 ≤ f O := h0 ▸ hm (empty_subset O)
  have hq : 0 ≤ 1 - 1 / (#G : ℝ) := by
    rw [sub_nonneg, div_le_one hk]; exact_mod_cast hpos
  have he : (1 - 1 / (#G : ℝ)) ^ #G ≤ Real.exp (-1) := by
    have h1 : 1 - 1 / (#G : ℝ) ≤ Real.exp (-(1 / (#G : ℝ))) := by
      have := Real.add_one_le_exp (-(1 / (#G : ℝ))); linarith
    calc _ ≤ Real.exp (-(1 / (#G : ℝ))) ^ #G := pow_le_pow_left₀ hq h1 _
      _ = Real.exp (-1) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [h0, sub_zero] at h
  nlinarith [mul_le_mul_of_nonneg_right he hO0]

/-! ## Matroid constraints -/

omit [DecidableEq ι] in
/-- Adding one element to part of an independent set costs at most one of the others. -/
theorem exists_exchange [DecidableEq ι] {M : Matroid ι} {G R : Finset ι} {i : ι}
    (hGR : Disjoint G R) (hI : M.Indep ↑(G ∪ R)) (hi : i ∉ G) (hiG : M.Indep ↑(insert i G)) :
    ∃ R' ⊆ R, i ∉ R' ∧ M.Indep ↑(insert i G ∪ R') ∧ #(R \ R') ≤ 1 := by
  classical
  -- take a largest part of `R` that can be kept
  have hne : (R.powerset.filter fun S => i ∉ S ∧ M.Indep ↑(insert i G ∪ S)).Nonempty :=
    ⟨∅, by simpa using hiG⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image _ card hne
  simp only [mem_filter, mem_powerset] at hS hmax
  refine ⟨S, hS.1, hS.2.1, hS.2.2, ?_⟩
  by_contra hcon
  push Not at hcon
  have hc1 : #(R \ S) = #R - #S := card_sdiff_of_subset hS.1
  have hd : Disjoint (insert i G) S :=
    disjoint_insert_left.mpr ⟨hS.2.1, hGR.mono_right hS.1⟩
  have hlt : #(insert i G ∪ S) < #(G ∪ R) := by
    rw [card_union_of_disjoint hd, card_union_of_disjoint hGR, card_insert_of_notMem hi]
    omega
  obtain ⟨x, hx, hxS, hxI⟩ := hS.2.2.augment_finset hI hlt
  have hxG : x ∉ G := fun h => hxS (mem_union_left _ (mem_insert_of_mem h))
  have hxR : x ∈ R := (mem_union.mp hx).resolve_left hxG
  have hxi : x ≠ i := fun h => hxS (h ▸ mem_union_left _ (mem_insert_self _ _))
  have hxS' : x ∉ S := fun h => hxS (mem_union_right _ h)
  have := hmax (insert x S) ⟨insert_subset hxR hS.1, by simp [hxi.symm, hS.2.1], by
    rw [union_insert]; simpa using hxI⟩
  rw [card_insert_of_notMem hxS'] at this
  omega

theorem Greedy.exists_rest (hf : IsSubmodular f) (hm : Monotone f) {M : Matroid ι} {G : Finset ι}
    (hG : Greedy f (fun S => M.Indep ↑S) G) {O : Finset ι} (hO : M.Indep ↑O) :
    ∃ R, Disjoint G R ∧ M.Indep ↑(G ∪ R) ∧ f O ≤ f (G ∪ R) + (f G - f ∅) := by
  induction hG with
  | empty => exact ⟨O, by simp, by simpa using hO, by simp⟩
  | @step G i _ hi hfeas hbest ih =>
    obtain ⟨R, hd, hI, hle⟩ := ih
    obtain ⟨R', hR', hiR', hI', hcard⟩ := exists_exchange hd hI hi hfeas
    refine ⟨R', disjoint_insert_left.mpr ⟨hiR', hd.mono_right hR'⟩, hI', ?_⟩
    have hmono : f (G ∪ R') ≤ f (insert i G ∪ R') :=
      hm (union_subset_union_left (subset_insert i G))
    have hgain : 0 ≤ f (insert i G) - f G := sub_nonneg.mpr (hm (subset_insert i G))
    have hloss : f (G ∪ R) ≤ f (G ∪ R') + (f (insert i G) - f G) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h | h
      · have : R = R' := (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)).antisymm hR'
        rw [this]; linarith
      · obtain ⟨r, hr⟩ := card_eq_one.mp h
        have hrm : r ∈ R \ R' := by rw [hr]; exact mem_singleton_self r
        have hrR := (mem_sdiff.mp hrm).1
        have hrG : r ∉ G := fun h => disjoint_left.mp hd h hrR
        have e : G ∪ R = insert r (G ∪ R') := by
          rw [← union_insert, ← sdiff_union_of_subset hR', hr, singleton_union]
        have h1 := hf (subset_union_left : G ⊆ G ∪ R') r
          (by simp [hrG, (mem_sdiff.mp hrm).2])
        have h2 := hbest r hrG (hI.subset (by
          rw [coe_subset]; exact insert_subset (mem_union_right _ hrR) subset_union_left))
        rw [e]; linarith
    linarith

/-- **Greedy selection under a matroid constraint** reaches at least half of the best value,
once nothing more can be added. -/
theorem Greedy.matroid_bound (hf : IsSubmodular f) (hm : Monotone f) (h0 : f ∅ = 0)
    {M : Matroid ι} {G : Finset ι} (hG : Greedy f (fun S => M.Indep ↑S) G)
    (hmax : ∀ i ∉ G, ¬ M.Indep ↑(insert i G)) {O : Finset ι} (hO : M.Indep ↑O) :
    f O ≤ 2 * f G := by
  obtain ⟨R, hd, hI, hle⟩ := hG.exists_rest hf hm hO
  have hR : R = ∅ := by
    by_contra hne
    obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.mpr hne
    exact hmax r (fun h => disjoint_left.mp hd h hr) (hI.subset (by
      rw [coe_subset]; exact insert_subset (mem_union_right _ hr) subset_union_left))
  rw [hR, union_empty, h0] at hle
  linarith

/-- The sets with at most `cap k` elements of each kind `k`. -/
def capMatroid {κ : Type*} [DecidableEq κ] [Finite ι] (kind : ι → κ) (cap : κ → ℕ) : Matroid ι :=
  (IndepMatroid.ofFinset Set.univ (fun I => ∀ k, #{i ∈ I | kind i = k} ≤ cap k)
    (by simp)
    (fun I J hJ hIJ k => (card_le_card (filter_subset_filter _ hIJ)).trans (hJ k))
    (fun I J hI hJ hlt => by
      -- some kind has more elements in `J`
      obtain ⟨k, hk⟩ : ∃ k, #{i ∈ I | kind i = k} < #{i ∈ J | kind i = k} := by
        by_contra hcon
        push Not at hcon
        have h1 : ∀ S : Finset ι, S ⊆ I ∪ J →
            #S = ∑ k ∈ (I ∪ J).image kind, #{i ∈ S | kind i = k} := fun S hS =>
          card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem _ (hS hx)
        rw [h1 I subset_union_left, h1 J subset_union_right] at hlt
        exact absurd hlt (not_lt.mpr (sum_le_sum fun k _ => hcon k))
      obtain ⟨x, hxJ, hxI⟩ := exists_mem_notMem_of_card_lt_card hk
      simp only [mem_filter, not_and] at hxJ hxI
      refine ⟨x, hxJ.1, fun h => hxI h hxJ.2, fun k' => ?_⟩
      rw [filter_insert]
      split_ifs with h
      · have : k' = k := h.symm.trans hxJ.2
        subst this
        exact (card_insert_le _ _).trans (hk.trans_le (hJ _))
      · exact hI k')
    (fun _ _ => Set.subset_univ _)).matroid

theorem capMatroid_indep_iff {κ : Type*} [DecidableEq κ] [Finite ι] {kind : ι → κ} {cap : κ → ℕ}
    {I : Finset ι} : (capMatroid kind cap).Indep ↑I ↔ ∀ k, #{i ∈ I | kind i = k} ≤ cap k := by
  simp [capMatroid]

/-! ## A weight in place of a constraint -/

omit [DecidableEq ι] in
/-- **Penalty instead of constraint.**  If `S` maximizes `f + w g` over the feasible sets, then
`S` maximizes `f` among all feasible sets that reach at least the value `g S`. -/
theorem isMaxOn_constrained_of_penalty {Feasible : Finset ι → Prop} {w : ℝ} (hw : 0 ≤ w)
    {S : Finset ι} (hS : ∀ T, Feasible T → f T + w * g T ≤ f S + w * g S) {T : Finset ι}
    (hT : Feasible T) (hg : g S ≤ g T) : f T ≤ f S := by
  have := hS T hT
  have := mul_le_mul_of_nonneg_left hg hw
  linarith

omit [DecidableEq ι] in
/-- **A larger weight never lowers the constrained quantity, nor raises the objective.** -/
theorem penalty_constraint_mono {Feasible : Finset ι → Prop} {w w' : ℝ} (hw : 0 ≤ w)
    (hww : w < w') {S S' : Finset ι} (hSf : Feasible S) (hSf' : Feasible S')
    (hS : ∀ T, Feasible T → f T + w * g T ≤ f S + w * g S)
    (hS' : ∀ T, Feasible T → f T + w' * g T ≤ f S' + w' * g S') : g S ≤ g S' ∧ f S' ≤ f S := by
  have h1 := hS S' hSf'
  have h2 := hS' S hSf
  have h3 : g S ≤ g S' := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos (sub_pos.mpr hww) (sub_pos.mpr hcon)]
  exact ⟨h3, isMaxOn_constrained_of_penalty hw hS hSf' h3⟩

end BayesianStatistics.Design
