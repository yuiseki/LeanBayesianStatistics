/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.General.Posterior

/-!
# Gibbs sampling and data augmentation on general spaces

One step of a Gibbs sampler looks at some function `z` of the current state `x` and draws a new
state from the conditional law of the state given `z`.

* For **data augmentation**, `z` is drawn from a kernel `O`, for example latent values that
  complete censored observations.
* For the update of **one block**, `z = g x` is everything except the block.

Both are the kernel `R ∘ₖ O`, where `R` is the posterior of the state given `z`.  In a program
`R` is a closed form, that is, some version of the posterior; the theorems accept any version.

* `gibbs_isReversible`, `gibbs_invariant`: a step is reversible, so it keeps the target law.
* `blockGibbs_invariant`, `blockGibbs_keeps`: the update of one block keeps the target law and
  almost surely does not change the rest.
* `scan_invariant`: running through any list of steps keeps the target law.  The steps can be
  of different kinds.

Invariance does not say that the sampler converges; see `General/Ergodic.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BayesianStatistics.General

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- **A Gibbs step satisfies detailed balance.**  `O` produces the auxiliary value from the
state, and `R` is any version of the posterior of the state given that value. -/
theorem gibbs_isReversible (O : Kernel X Z) [IsMarkovKernel O] {R : Kernel Z X} [IsMarkovKernel R]
    (hR : R =ᵐ[O ∘ₘ μ] posterior O μ) : (R ∘ₖ O).IsReversible μ := by
  have key : ∀ A B, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in A, (R ∘ₖ O) x B ∂μ = ∫⁻ z, R z A * R z B ∂(O ∘ₘ μ) := by
    intro A B hA hB
    have hRB : Measurable fun z => R z B := R.measurable_coe hB
    have h1 : ∫⁻ x in A, (R ∘ₖ O) x B ∂μ =
        ∫⁻ q, (A.indicator 1 q.1 : ℝ≥0∞) * R q.2 B ∂(μ ⊗ₘ O) := by
      rw [Measure.lintegral_compProd (by fun_prop (disch := assumption)), ← lintegral_indicator hA]
      refine lintegral_congr fun x => ?_
      dsimp only
      rw [lintegral_const_mul _ hRB]
      by_cases hx : x ∈ A <;> simp [hx, Kernel.comp_apply' _ _ _ hB]
    have h2 : (μ ⊗ₘ O) = ((O ∘ₘ μ) ⊗ₘ R).map Prod.swap := by
      rw [Measure.compProd_congr hR, compProd_posterior_eq_map_swap,
        Measure.map_map measurable_swap measurable_swap]
      simp
    rw [h1, h2, lintegral_map (by fun_prop (disch := assumption)) measurable_swap,
      Measure.lintegral_compProd (by fun_prop (disch := assumption))]
    refine lintegral_congr fun z => ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [lintegral_mul_const _ (by fun_prop (disch := assumption)), lintegral_indicator_one hA]
  intro A B hA hB
  rw [key A B hA hB, key B A hB hA]
  exact lintegral_congr fun z => mul_comm _ _

/-- **A Gibbs step keeps the target law.** -/
theorem gibbs_invariant (O : Kernel X Z) [IsMarkovKernel O] {R : Kernel Z X} [IsMarkovKernel R]
    (hR : R =ᵐ[O ∘ₘ μ] posterior O μ) : (R ∘ₖ O).Invariant μ :=
  (gibbs_isReversible O hR).invariant

/-- **The update of one block keeps the target law.**  `g x` is the part of the state that is
not updated, and `R z` is the conditional law of the whole state given `g x = z`. -/
theorem blockGibbs_invariant {g : X → Z} (hg : Measurable g) {R : Kernel Z X} [IsMarkovKernel R]
    (hR : R =ᵐ[μ.map g] posterior (Kernel.deterministic g hg) μ) :
    (R ∘ₖ Kernel.deterministic g hg).Invariant μ :=
  gibbs_invariant _ (by rwa [Measure.deterministic_comp_eq_map])

/-- **The update of one block does not change the rest**: from almost every state, the new state
almost surely has the same value of `g`. -/
theorem blockGibbs_keeps [MeasurableSpace.CountablyGenerated Z] [MeasurableSingletonClass Z]
    {g : X → Z} (hg : Measurable g)
    {R : Kernel Z X} [IsMarkovKernel R]
    (hR : R =ᵐ[μ.map g] posterior (Kernel.deterministic g hg) μ) :
    ∀ᵐ x ∂μ, ∀ᵐ x' ∂(R ∘ₖ Kernel.deterministic g hg) x, g x' = g x := by
  have h1 := ae_of_ae_map hg.aemeasurable hR
  have h2 := ae_of_ae_map hg.aemeasurable (deterministic_comp_posterior (μ := μ) hg)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply, hx1]
  have h3 : (posterior (Kernel.deterministic g hg) μ (g x)).map g = Measure.dirac (g x) := by
    rw [← Measure.deterministic_comp_eq_map hg, ← Kernel.comp_apply, hx2, Kernel.id_apply]
  have h4 : ∀ᵐ z ∂(posterior (Kernel.deterministic g hg) μ (g x)).map g, z = g x := by
    rw [h3, ae_dirac_eq]; rfl
  exact ae_of_ae_map hg.aemeasurable h4

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
/-- **Any sequence of correct steps is correct**, for example a scan through all blocks. -/
theorem scan_invariant {steps : List (Kernel X X)} (h : ∀ κ ∈ steps, κ.Invariant μ) :
    steps.prod.Invariant μ := by
  induction steps with
  | nil =>
    rw [List.prod_nil]
    exact Measure.id_comp
  | cons κ l ih =>
    rw [List.prod_cons]
    exact (h κ (by simp)).comp (ih fun η hη => h η (by simp [hη]))

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
/-- Repeating a correct step is correct. -/
theorem invariant_pow {κ : Kernel X X} (h : κ.Invariant μ) (n : ℕ) : (κ ^ n).Invariant μ := by
  rw [← List.prod_replicate]
  exact scan_invariant fun η hη => (List.eq_of_mem_replicate hη) ▸ h

end BayesianStatistics.General
