/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from LeanStateEstimation/Bayesian.lean and its Goal.lean.
-/
import Mathlib

/-!
# The posterior kernel on general spaces

Mathlib's `ProbabilityTheory.posterior O μ` is the Bayesian inverse of the experiment `O`
for the prior `μ`: a Markov kernel from observations to states, defined up to null sets of
the law of the observations.

* `posterior_atom`: at an observation of positive probability the elementary Bayes
  formula holds, for every state space.
* `posterior_of_leftInverse`: a deterministic observation with a measurable left inverse
  gives a point mass.
-/

open MeasureTheory ProbabilityTheory Filter MeasurableSpace
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace BayesianStatistics.General

/-- A deterministic observation with a measurable left inverse yields the
Dirac law at that inverse, for almost every observation under the prior. -/
theorem posterior_of_leftInverse {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (h : X → Y) (d : Y → X) (hh : Measurable h) (hd : Measurable d)
    (hinv : Function.LeftInverse d h) :
    posterior (Kernel.deterministic h hh) μ =ᵐ[μ.map h] Kernel.deterministic d hd := by
  have hκ : (Kernel.deterministic h hh) ∘ₘ μ = μ.map h :=
    Measure.deterministic_comp_eq_map hh
  have key : ((Kernel.deterministic h hh) ∘ₘ μ) ⊗ₘ Kernel.deterministic d hd =
      (μ ⊗ₘ Kernel.deterministic h hh).map Prod.swap := by
    rw [hκ, Measure.compProd_deterministic, Measure.compProd_deterministic,
      Measure.map_map (by fun_prop) hh, Measure.map_map measurable_swap (by fun_prop)]
    congr 1
    funext x
    simp [hinv x]
  have h1 := ae_eq_posterior_of_compProd_eq key
  rw [hκ] at h1
  exact h1.symm

/-- A positive-mass observed atom obeys the elementary Bayes formula; the
state space need not be discrete and the observation space need not be finite. -/
theorem posterior_atom {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (O : Kernel X Y) [IsMarkovKernel O]
    (y : Y) (hy : (O ∘ₘ μ) {y} ≠ 0) (s : Set X) (hs : MeasurableSet s) :
    posterior O μ y s = ((O ∘ₘ μ) {y})⁻¹ * ∫⁻ x in s, O x {y} ∂μ := by
  have hfst : ((μ ⊗ₘ O).map Prod.swap).fst = O ∘ₘ μ := by
    rw [Measure.fst_map_swap, Measure.snd_compProd]
  have h1 := Measure.IsCondKernel.apply_of_ne_zero ((μ ⊗ₘ O).map Prod.swap)
    ((μ ⊗ₘ O).map Prod.swap).condKernel (x := y) (by rw [hfst]; exact hy) s
  rw [hfst] at h1
  have h2 : ((μ ⊗ₘ O).map Prod.swap) ({y} ×ˢ s) = ∫⁻ x in s, O x {y} ∂μ := by
    rw [Measure.map_apply measurable_swap ((measurableSet_singleton y).prod hs),
      Set.preimage_swap_prod,
      Measure.compProd_apply_prod hs (measurableSet_singleton y)]
  rw [h2] at h1
  exact h1

end BayesianStatistics.General
