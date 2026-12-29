/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics

/-!
# Examples of use

Short uses of each part of the library, as a starting point and as a check that the
statements can be applied from outside.
-/

namespace BayesianStatistics.Examples

open MeasureTheory ProbabilityTheory Matrix

/-- A test for a rare condition: prevalence `1/100`, sensitivity `9/10`, false positive
rate `1/10`. -/
def prevalence : Bool → ℚ := fun ill => if ill then 1 / 100 else 99 / 100

/-- The likelihood of a positive result. -/
def positive : Bool → ℚ := fun ill => if ill then 9 / 10 else 1 / 10

/-- After one positive result the condition is still improbable. Computed exactly. -/
example : Finite.posterior prevalence positive true = 1 / 12 := by decide +kernel

/-- Two independent positive results, in one step or in two. -/
example : Finite.posterior (Finite.posterior prevalence positive) positive =
    Finite.posterior prevalence (positive * positive) :=
  Finite.posterior_posterior (by decide +kernel) positive

/-- Mathlib's posterior kernel on a finite state space, computed by the finite formula. -/
example {X Y : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (O : Kernel X Y) [IsMarkovKernel O] {y : Y} (hy : (O ∘ₘ μ) {y} ≠ 0) (x : X) :
    (posterior O μ y).real {x} =
      Finite.posterior (fun x => μ.real {x}) (fun x => (O x).real {y}) x :=
  Finite.posterior_real_singleton μ O hy x

/-- Bayesian linear regression with prior `N(0, 1)` and unit noise. -/
example {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι ℝ) :
    posterior (Gaussian.linearObservation A 1) (multivariateGaussian 0 1)
      =ᵐ[Gaussian.linearObservation A 1 ∘ₘ multivariateGaussian 0 1]
      fun y => multivariateGaussian (Gaussian.linMap (Aᵀ * (A * Aᵀ + 1)⁻¹) y)
        (1 - Aᵀ * (A * Aᵀ + 1)⁻¹ * A) := by
  simpa using Gaussian.posterior_linearObservation_of_posDef 0 A PosSemidef.one PosDef.one

end BayesianStatistics.Examples
