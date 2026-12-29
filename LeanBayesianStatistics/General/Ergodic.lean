/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.General.Gibbs

/-!
# Convergence of samplers on general spaces

Two classical conditions under which a Markov chain forgets its starting point and approaches
its invariant law geometrically.

* `doeblin_convergence` (**Doeblin**): every state moves to a common law `ν` with probability at
  least `ε`.  The distance after `n` steps is at most `(1 − ε) ^ n`, uniformly in the start.
* `harris_convergence` (**Harris, Meyn and Tweedie**): the chain is pulled back to a region by a
  drift function `V`, and the condition above holds in the region only.  This is the condition
  for unbounded state spaces.  The proof follows Hairer and Mattingly (2011).

Distances are stated for the expectation of any measurable `f` with values in `[0, 1]`;
`f = indicator` gives probabilities of sets.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace BayesianStatistics.General

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} [IsMarkovKernel κ]
  {ν : Measure X} [IsProbabilityMeasure ν] {ε : ℝ}

instance isMarkovKernel_pow (n : ℕ) : IsMarkovKernel (κ ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | succ n ih => rw [pow_succ]; exact inferInstanceAs (IsMarkovKernel ((κ ^ n) ∘ₖ κ))

theorem integrable_of_mem_Icc {ρ : Measure X} [IsFiniteMeasure ρ] {f : X → ℝ}
    (hf : StronglyMeasurable f) {a b : ℝ} (h : ∀ x, f x ∈ Set.Icc a b) : Integrable f ρ :=
  .of_mem_Icc a b hf.measurable.aemeasurable (ae_of_all _ h)

/-- The expectation after `n + 1` steps, by the first step. -/
theorem integral_pow_succ {f : X → ℝ} (hf : StronglyMeasurable f)
    (h : ∀ x, f x ∈ Set.Icc 0 1) (n : ℕ) (x : X) :
    ∫ y, f y ∂(κ ^ (n + 1)) x = ∫ y, ∫ w, f w ∂(κ ^ n) y ∂κ x := by
  have e : κ ^ (n + 1) = (κ ^ n) ∘ₖ κ := pow_succ κ n
  rw [e]
  exact Kernel.integral_comp (integrable_of_mem_Icc hf h)

/-- The expectation under an invariant law is the average over the start. -/
theorem integral_invariant {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {f : X → ℝ} (hf : StronglyMeasurable f) (h : ∀ x, f x ∈ Set.Icc 0 1) (n : ℕ) :
    ∫ y, f y ∂π = ∫ x, ∫ y, f y ∂(κ ^ n) x ∂π := by
  have h1 := Kernel.integral_comp (η := κ ^ n) (κ := Kernel.const Unit π) (a := ()) (f := f)
    (integrable_of_mem_Icc hf h)
  rwa [Kernel.comp_const, (invariant_pow hπ n).def, Kernel.const_apply] at h1

theorem integral_pow_mem_Icc {f : X → ℝ} (hf : StronglyMeasurable f)
    (h : ∀ x, f x ∈ Set.Icc 0 1) (n : ℕ) (x : X) : ∫ y, f y ∂(κ ^ n) x ∈ Set.Icc 0 1 := by
  refine ⟨integral_nonneg fun y => (h y).1, ?_⟩
  calc ∫ y, f y ∂(κ ^ n) x ≤ ∫ _y, (1 : ℝ) ∂(κ ^ n) x :=
        integral_mono (integrable_of_mem_Icc hf h) (integrable_const _) fun y => (h y).2
    _ = 1 := by simp

/-- Integrals of non-negative functions under the common part of the transition. -/
theorem minorization_integral_le (hε : 0 ≤ ε) {x : X} (hκ : ENNReal.ofReal ε • ν ≤ κ x)
    {ψ : X → ℝ} (h0 : ∀ y, 0 ≤ ψ y) (hi : Integrable ψ (κ x)) :
    ε * ∫ y, ψ y ∂ν ≤ ∫ y, ψ y ∂κ x := by
  have h := integral_mono_measure hκ (ae_of_all _ h0) hi
  rwa [integral_smul_measure, ENNReal.toReal_ofReal hε, smul_eq_mul] at h

/-! ## Doeblin's condition -/

/-- One step shrinks the range of a function. -/
theorem doeblin_step (hε : 0 ≤ ε) (hκ : ∀ x, ENNReal.ofReal ε • ν ≤ κ x) {φ : X → ℝ}
    (hφ : StronglyMeasurable φ) {c δ : ℝ} (h : ∀ x, φ x ∈ Set.Icc c (c + δ)) :
    ∃ c', ∀ x, ∫ y, φ y ∂κ x ∈ Set.Icc c' (c' + (1 - ε) * δ) := by
  have hν : Integrable φ ν := integrable_of_mem_Icc hφ h
  refine ⟨c + ε * (∫ y, φ y ∂ν - c), fun x => ?_⟩
  have hi : Integrable φ (κ x) := integrable_of_mem_Icc hφ h
  have h1 := minorization_integral_le hε (hκ x) (fun y => sub_nonneg.mpr (h y).1)
    (hi.sub (integrable_const c))
  have h2 := minorization_integral_le hε (hκ x) (fun y => sub_nonneg.mpr (h y).2)
    ((integrable_const (c + δ)).sub hi)
  rw [integral_sub hν (integrable_const _), integral_sub hi (integrable_const _)] at h1
  rw [integral_sub (integrable_const _) hν, integral_sub (integrable_const _) hi] at h2
  simp only [integral_const, probReal_univ, one_smul] at h1 h2
  constructor <;> linarith

/-- **Doeblin's theorem**: with a common part of size `ε`, the chain converges to its invariant
law at the rate `(1 − ε) ^ n`, uniformly in the starting point. -/
theorem doeblin_convergence (hε : 0 ≤ ε) (hκ : ∀ x, ENNReal.ofReal ε • ν ≤ κ x)
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {f : X → ℝ}
    (hf : Measurable f) (h : ∀ x, f x ∈ Set.Icc 0 1) (n : ℕ) (x : X) :
    |∫ y, f y ∂(κ ^ n) x - ∫ y, f y ∂π| ≤ (1 - ε) ^ n := by
  have hf' := hf.stronglyMeasurable
  have hr : ∀ n, ∃ c, ∀ x, ∫ y, f y ∂(κ ^ n) x ∈ Set.Icc c (c + (1 - ε) ^ n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, fun x => ?_⟩
      simpa using integral_pow_mem_Icc (κ := κ) hf' h 0 x
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', hc'⟩ := doeblin_step hε hκ hf'.integral_kernel hc
      refine ⟨c', fun x => ?_⟩
      rw [integral_pow_succ hf' h, pow_succ']
      exact hc' x
  obtain ⟨c, hc⟩ := hr n
  have hi : Integrable (fun x => ∫ y, f y ∂(κ ^ n) x) π :=
    integrable_of_mem_Icc hf'.integral_kernel hc
  have h1 : c ≤ ∫ y, f y ∂π := by
    rw [integral_invariant hπ hf' h n]
    simpa using integral_mono (integrable_const c) hi fun x => (hc x).1
  have h2 : ∫ y, f y ∂π ≤ c + (1 - ε) ^ n := by
    rw [integral_invariant hπ hf' h n]
    simpa using integral_mono hi (integrable_const (c + (1 - ε) ^ n)) fun x => (hc x).2
  rw [abs_sub_le_iff]
  constructor <;> linarith [(hc x).1, (hc x).2]

/-- **A Gibbs sampler with a bounded conditional converges.**  If the law `R z` of the new state
has a common part for all auxiliary values `z`, the sampler converges geometrically to the
target. -/
theorem gibbs_doeblin_convergence {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace X]
    [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ] (O : Kernel X Z) [IsMarkovKernel O]
    {R : Kernel Z X} [IsMarkovKernel R] (hR : R =ᵐ[O ∘ₘ μ] posterior O μ) (hε : 0 ≤ ε)
    (hν : ∀ z, ENNReal.ofReal ε • ν ≤ R z) {f : X → ℝ} (hf : Measurable f)
    (h : ∀ x, f x ∈ Set.Icc 0 1) (n : ℕ) (x : X) :
    |∫ y, f y ∂((R ∘ₖ O) ^ n) x - ∫ y, f y ∂μ| ≤ (1 - ε) ^ n := by
  refine doeblin_convergence (κ := R ∘ₖ O) (ν := ν) hε (fun x => ?_) (gibbs_invariant O hR) hf h n x
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Kernel.comp_apply' _ _ _ hs]
  calc (ENNReal.ofReal ε • ν) s = ∫⁻ _z, (ENNReal.ofReal ε • ν) s ∂O x := by simp
    _ ≤ _ := lintegral_mono fun z => hν z s

/-! ## Harris' theorem -/

variable {V : X → ℝ} {γ K R : ℝ}

/-- A bound on all differences gives a bound around one constant. -/
theorem exists_center [Nonempty X] {φ w : X → ℝ} (h : ∀ x y, φ x - φ y ≤ w x + w y) :
    ∃ c, ∀ x, |φ x - c| ≤ w x := by
  have hb : BddAbove (Set.range fun x => φ x - w x) :=
    ⟨φ (Classical.arbitrary X) + w (Classical.arbitrary X), by
      rintro _ ⟨x, rfl⟩
      have := h x (Classical.arbitrary X)
      linarith⟩
  refine ⟨⨆ x, (φ x - w x), fun x => abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · have := le_ciSup hb x
    linarith
  · have : ⨆ y, (φ y - w y) ≤ φ x + w x := ciSup_le fun y => by linarith [h y x]
    linarith

/-- One step of the chain contracts differences that are measured with the weight `1 + β V`. -/
theorem harris_step (hV0 : ∀ x, 0 ≤ V x) (hVi : ∀ x, Integrable V (κ x))
    (hdrift : ∀ x, ∫ y, V y ∂κ x ≤ γ * V x + K) (hε : 0 ≤ ε)
    (hκ : ∀ x, V x ≤ R → ENNReal.ofReal ε • ν ≤ κ x) (hε' : 0 < ε) {β ρ m : ℝ} (hβ : 0 ≤ β)
    (hm : 0 ≤ m)
    (hfar : ∀ s, R ≤ s → 2 + β * (γ * s + 2 * K) ≤ ρ * (2 + β * s))
    (hnear : ∀ s, 0 ≤ s → 2 + β * (γ * s + 2 * K) - 2 * ε ≤ ρ * (2 + β * s))
    {φ : X → ℝ} (hφ : StronglyMeasurable φ)
    (h : ∀ x y, φ x - φ y ≤ m * (2 + β * (V x + V y))) (x y : X) :
    ∫ w, φ w ∂κ x - ∫ w, φ w ∂κ y ≤ ρ * m * (2 + β * (V x + V y)) := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨c, hc⟩ := exists_center (φ := φ) (w := fun x => m * (1 + β * V x))
    fun x y => (h x y).trans_eq (by ring)
  have hwi : ∀ x, Integrable (fun y => m * (1 + β * V y)) (κ x) := fun x =>
    ((integrable_const _).add ((hVi x).const_mul β)).const_mul m
  have hφi : ∀ x, Integrable φ (κ x) := fun x => by
    have h1 : Integrable (fun y => φ y - c) (κ x) :=
      (hwi x).mono' (hφ.aestronglyMeasurable.sub aestronglyMeasurable_const) (ae_of_all _ hc)
    exact (h1.add (integrable_const c)).congr (ae_of_all _ fun y => sub_add_cancel (φ y) c)
  have hw : ∀ x, ∫ y, m * (1 + β * V y) ∂κ x = m * (1 + β * ∫ y, V y ∂κ x) := fun x => by
    rw [integral_const_mul, integral_add (integrable_const _) ((hVi x).const_mul β),
      integral_const_mul]
    simp
  have hφc : ∀ x, ∫ y, (φ y - c) ∂κ x = ∫ y, φ y ∂κ x - c := fun x => by
    rw [integral_sub (hφi x) (integrable_const _)]; simp
  have hci : ∀ x, Integrable (fun y => φ y - c) (κ x) := fun x =>
    (hφi x).sub (integrable_const c)
  have hup : ∀ y, 0 ≤ m * (1 + β * V y) - (φ y - c) := fun y =>
    sub_nonneg.mpr (abs_le.mp (hc y)).2
  have hlo : ∀ y, 0 ≤ m * (1 + β * V y) + (φ y - c) := fun y => by
    linarith [(abs_le.mp (hc y)).1]
  have hdr : β * (∫ w, V w ∂κ x + ∫ w, V w ∂κ y) ≤ β * (γ * (V x + V y) + 2 * K) :=
    mul_le_mul_of_nonneg_left (by linarith [hdrift x, hdrift y]) hβ
  have h1 : 0 ≤ ∫ w, (m * (1 + β * V w) - (φ w - c)) ∂κ x := integral_nonneg hup
  have h2 : 0 ≤ ∫ w, (m * (1 + β * V w) + (φ w - c)) ∂κ y := integral_nonneg hlo
  have e1 : ∫ w, (m * (1 + β * V w) - (φ w - c)) ∂κ x =
      m * (1 + β * ∫ w, V w ∂κ x) - (∫ w, φ w ∂κ x - c) := by
    rw [integral_sub (hwi x) (hci x), hw, hφc]
  have e2 : ∫ w, (m * (1 + β * V w) + (φ w - c)) ∂κ y =
      m * (1 + β * ∫ w, V w ∂κ y) + (∫ w, φ w ∂κ y - c) := by
    rw [integral_add (hwi y) (hci y), hw, hφc]
  have hs : 0 ≤ V x + V y := add_nonneg (hV0 x) (hV0 y)
  rcases le_total R (V x + V y) with hR | hR
  · have h3 := mul_le_mul_of_nonneg_left (hfar _ hR) hm
    have h4 := mul_le_mul_of_nonneg_left hdr hm
    rw [e1] at h1
    rw [e2] at h2
    linarith
  · have hx := hκ x (by linarith [hV0 y])
    have hy := hκ y (by linarith [hV0 x])
    have hνi : ∀ {ψ : X → ℝ} {z : X}, ENNReal.ofReal ε • ν ≤ κ z → Integrable ψ (κ z) →
        Integrable ψ ν := fun hz hi =>
      (integrable_smul_measure (by simpa using hε') ENNReal.ofReal_ne_top).mp (hi.mono_measure hz)
    have i1 : Integrable (fun w => m * (1 + β * V w) - (φ w - c)) (κ x) := (hwi x).sub (hci x)
    have i2 : Integrable (fun w => m * (1 + β * V w) + (φ w - c)) (κ y) := (hwi y).add (hci y)
    have h3 := minorization_integral_le hε hx hup i1
    have h4 := minorization_integral_le hε hy hlo i2
    have h5 : 2 * m ≤ ∫ w, (m * (1 + β * V w) - (φ w - c)) ∂ν +
        ∫ w, (m * (1 + β * V w) + (φ w - c)) ∂ν := by
      rw [← integral_add (hνi hx i1) (hνi hy i2)]
      have : ∫ _w, 2 * m ∂ν ≤ ∫ w, ((m * (1 + β * V w) - (φ w - c)) +
          (m * (1 + β * V w) + (φ w - c))) ∂ν :=
        integral_mono (integrable_const _) ((hνi hx i1).add (hνi hy i2)) fun w => by
          have := mul_nonneg hm (mul_nonneg hβ (hV0 w))
          dsimp only
          linarith
      simpa using this
    have h6 := mul_le_mul_of_nonneg_left h5 hε
    have h7 := mul_le_mul_of_nonneg_left (hnear _ hs) hm
    have h8 := mul_le_mul_of_nonneg_left hdr hm
    rw [e1] at h3
    rw [e2] at h4
    linarith

/-- Constants that make `harris_step` a contraction. -/
theorem exists_harris_constants (hγ : γ < 1) (hK : 0 ≤ K)
    (hR : 2 * K < (1 - γ) * R) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ β ρ : ℝ, 0 < β ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ s, R ≤ s → 2 + β * (γ * s + 2 * K) ≤ ρ * (2 + β * s)) ∧
      ∀ s, 0 ≤ s → 2 + β * (γ * s + 2 * K) - 2 * ε ≤ ρ * (2 + β * s) := by
  have hg : 0 < 1 - γ := sub_pos.mpr hγ
  have hR0 : 0 < R := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg hg.le (neg_nonneg.mpr hcon)]
  set β := ε / (2 * (K + 1)) with hβd
  have hβ : 0 < β := by positivity
  have hβK : 2 * (β * K) ≤ ε := by
    have : β * (2 * (K + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hd : 0 < (1 - γ) * R - 2 * K := sub_pos.mpr hR
  have hq : 0 < 2 + β * R := by positivity
  set t := min (min (ε / 2) (1 - γ)) (β * ((1 - γ) * R - 2 * K) / (2 + β * R)) with htd
  have ht : 0 < t := lt_min (lt_min (by positivity) hg) (by positivity)
  have t1 : t ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : t ≤ 1 - γ := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : t * (2 + β * R) ≤ β * ((1 - γ) * R - 2 * K) :=
    (le_div_iff₀ hq).mp (min_le_right _ _)
  refine ⟨β, 1 - t, hβ, by linarith, by linarith, fun s hs => ?_, fun s hs => ?_⟩
  · have h1 := mul_nonneg (mul_nonneg hβ.le (sub_nonneg.mpr hs)) (sub_nonneg.mpr t2)
    nlinarith
  · have h1 := mul_nonneg (mul_nonneg hβ.le hs) (sub_nonneg.mpr t2)
    nlinarith

/-- **Harris' theorem.**  Assume

* a drift: `V ≥ 0` satisfies `E[V(next)] ≤ γ V + K` with `γ < 1`, and
* a common part `ε ν` of all transitions from the region `V ≤ R`, where `R > 2 K / (1 − γ)`.

Then the chain approaches its invariant law geometrically, at a rate `ρ` that does not depend
on the start; the start only enters through `V x`. -/
theorem harris_convergence (hV0 : ∀ x, 0 ≤ V x)
    (hVi : ∀ x, Integrable V (κ x)) (hγ : γ < 1) (hK : 0 ≤ K)
    (hdrift : ∀ x, ∫ y, V y ∂κ x ≤ γ * V x + K) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hR : 2 * K < (1 - γ) * R) (hκ : ∀ x, V x ≤ R → ENNReal.ofReal ε • ν ≤ κ x)
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hVπ : Integrable V π) :
    ∃ β ρ : ℝ, 0 < β ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ f : X → ℝ, Measurable f →
      (∀ x, f x ∈ Set.Icc 0 1) → ∀ n x, |∫ y, f y ∂(κ ^ n) x - ∫ y, f y ∂π| ≤
        ρ ^ n * (2 + β * (V x + ∫ y, V y ∂π)) := by
  obtain ⟨β, ρ, hβ, hρ0, hρ, hfar, hnear⟩ := exists_harris_constants hγ hK hR hε hε1
  refine ⟨β, ρ, hβ, hρ0, hρ, fun f hf h n x => ?_⟩
  have hf' := hf.stronglyMeasurable
  have hr : ∀ n x y, ∫ w, f w ∂(κ ^ n) x - ∫ w, f w ∂(κ ^ n) y ≤
      ρ ^ n * (2 + β * (V x + V y)) := by
    intro n
    induction n with
    | zero =>
      intro x y
      have h1 := (integral_pow_mem_Icc (κ := κ) hf' h 0 x).2
      have h2 := (integral_pow_mem_Icc (κ := κ) hf' h 0 y).1
      have := mul_nonneg hβ.le (add_nonneg (hV0 x) (hV0 y))
      rw [_root_.pow_zero ρ]
      linarith
    | succ n ih =>
      intro x y
      rw [integral_pow_succ hf' h, integral_pow_succ hf' h, pow_succ']
      exact harris_step hV0 hVi hdrift hε.le hκ hε hβ.le (pow_nonneg hρ0 n) hfar hnear
        hf'.integral_kernel ih x y
  have hi : Integrable (fun x => ∫ y, f y ∂(κ ^ n) x) π :=
    integrable_of_mem_Icc hf'.integral_kernel (integral_pow_mem_Icc hf' h n)
  have hv : Integrable (fun y => V x + V y) π := (integrable_const _).add hVπ
  have hb : Integrable (fun y => ρ ^ n * (2 + β * (V x + V y))) π :=
    ((integrable_const _).add (hv.const_mul β)).const_mul _
  have eb : ∫ y, ρ ^ n * (2 + β * (V x + V y)) ∂π =
      ρ ^ n * (2 + β * (V x + ∫ y, V y ∂π)) := by
    rw [integral_const_mul, integral_add (integrable_const _) (hv.const_mul β), integral_const_mul,
      integral_add (integrable_const _) hVπ]
    simp
  rw [integral_invariant hπ hf' h n, abs_sub_le_iff, ← eb]
  constructor
  · have hd : Integrable (fun y => ∫ w, f w ∂(κ ^ n) x - ∫ w, f w ∂(κ ^ n) y) π :=
      (integrable_const _).sub hi
    have := integral_mono hd hb fun y => hr n x y
    rw [integral_sub (integrable_const _) hi] at this
    simpa using this
  · have hd : Integrable (fun y => ∫ w, f w ∂(κ ^ n) y - ∫ w, f w ∂(κ ^ n) x) π :=
      hi.sub (integrable_const _)
    have := integral_mono hd hb fun y =>
      (hr n y x).trans_eq (by rw [add_comm (V y)])
    rw [integral_sub hi (integrable_const _)] at this
    simpa using this

/-- Harris' theorem as a limit: from every start, the probability of every measurable set
converges to its probability under the invariant law. -/
theorem harris_tendsto (hV0 : ∀ x, 0 ≤ V x)
    (hVi : ∀ x, Integrable V (κ x)) (hγ : γ < 1) (hK : 0 ≤ K)
    (hdrift : ∀ x, ∫ y, V y ∂κ x ≤ γ * V x + K) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hR : 2 * K < (1 - γ) * R) (hκ : ∀ x, V x ≤ R → ENNReal.ofReal ε • ν ≤ κ x)
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hVπ : Integrable V π)
    {s : Set X} (hs : MeasurableSet s) (x : X) :
    Tendsto (fun n => ((κ ^ n) x).real s) atTop (𝓝 (π.real s)) := by
  obtain ⟨β, ρ, -, hρ0, hρ, hb⟩ :=
    harris_convergence hV0 hVi hγ hK hdrift hε hε1 hR hκ hπ hVπ
  have h1 := hb (s.indicator 1) (measurable_one.indicator hs) fun y => by
    by_cases hy : y ∈ s <;> simp [hy]
  simp only [integral_indicator_one hs] at h1
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => h1 n x) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).mul_const _

end BayesianStatistics.General
