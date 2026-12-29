/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Finite.Filter
import LeanBayesianStatistics.General.Filtering

/-!
# The finite theory is the measure-theoretic theory on a finite space

`Finite.posterior` is an explicit formula over an ordered field, while Mathlib's
`ProbabilityTheory.posterior` is a kernel defined up to null sets.  On a finite state
space with real probabilities they agree at every observation of positive probability, so
a theorem proved on one side can be used on the other.

* `isPMF_real_singleton`: point masses of a probability measure form an `IsPMF`.
* `evidence_eq_real`: the evidence is the probability of the observation.
* `posterior_real_singleton`: the two posteriors agree.
* `predict_real_singleton`, `filterStep_real_singleton`: the same for one step of the
  Bayes filter.

The observation space is arbitrary; only the state space is finite.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BayesianStatistics.Finite

variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y]

/-- The point masses of a probability measure on a finite space. -/
theorem isPMF_real_singleton (μ : Measure X) [IsProbabilityMeasure μ] :
    IsPMF fun x => μ.real {x} :=
  ⟨fun _ => measureReal_nonneg, by simp⟩

/-- The law of the observation at a point, as a finite sum over the states. -/
theorem comp_real_apply (μ : Measure X) [IsProbabilityMeasure μ] (O : Kernel X Y)
    [IsMarkovKernel O] {s : Set Y} (hs : MeasurableSet s) :
    (O ∘ₘ μ).real s = ∑ x, μ.real {x} * (O x).real s := by
  rw [measureReal_def, Measure.bind_apply hs O.aemeasurable, lintegral_fintype,
    ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun x _ => by rw [ENNReal.toReal_mul, mul_comm]; rfl

variable [MeasurableSingletonClass Y]

/-- **The evidence is the probability of the observation.** -/
theorem evidence_eq_real (μ : Measure X) [IsProbabilityMeasure μ] (O : Kernel X Y)
    [IsMarkovKernel O] (y : Y) :
    evidence (fun x => μ.real {x}) (fun x => (O x).real {y}) = (O ∘ₘ μ).real {y} :=
  (comp_real_apply μ O (measurableSet_singleton y)).symm

/-- **The finite posterior is Mathlib's `posterior`** at every observation of positive
probability. -/
theorem posterior_real_singleton [Nonempty X] (μ : Measure X) [IsProbabilityMeasure μ]
    (O : Kernel X Y) [IsMarkovKernel O] {y : Y} (hy : (O ∘ₘ μ) {y} ≠ 0) (x : X) :
    (ProbabilityTheory.posterior O μ y).real {x} =
      posterior (fun x => μ.real {x}) (fun x => (O x).real {y}) x := by
  rw [measureReal_def, General.posterior_atom μ O y hy _ (measurableSet_singleton x),
    lintegral_singleton, posterior_apply, evidence_eq_real, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp only [measureReal_def]
  ring

/-! ### One step of the Bayes filter -/

variable {H : Type*} [MeasurableSpace H]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- Prediction with kernels is multiplication by the transition matrix. -/
theorem predict_real_singleton (B : Kernel H X) (T : Kernel X X) [IsMarkovKernel B]
    [IsMarkovKernel T] (h : H) :
    (fun x => (General.predict B T h).real {x}) =
      predict (Matrix.of fun x x' => (T x).real {x'}) (fun x => (B h).real {x}) := by
  funext x'
  rw [General.predict, Kernel.comp_apply, comp_real_apply _ _ (measurableSet_singleton x')]
  rfl

/-- **The finite Bayes filter is the general one** at every observation of positive
predicted probability. -/
theorem filterStep_real_singleton [Nonempty X]
    [MeasurableSpace.CountableOrCountablyGenerated H Y] (B : Kernel H X) (T : Kernel X X)
    (O : Kernel X Y) [IsMarkovKernel B] [IsMarkovKernel T] [IsMarkovKernel O] {h : H} {y : Y}
    (hy : General.nextObservation B T O h {y} ≠ 0) (x : X) :
    (General.filterStep B T O (h, y)).real {x} =
      filterStep (Matrix.of fun x x' => (T x).real {x'}) (fun x => (B h).real {x})
        (fun x => (O x).real {y}) x := by
  have h1 : General.filterStep B T O (h, y) =
      ProbabilityTheory.posterior O (General.predict B T h) y := by
    by_contra hne
    refine hy (measure_mono_null ?_ (ae_iff.mp (General.filterStep_ae_posterior B T O h)))
    rintro _ rfl
    exact hne
  rw [General.nextObservation, Kernel.comp_apply] at hy
  rw [h1, posterior_real_singleton _ _ hy, filterStep, ← predict_real_singleton]

end BayesianStatistics.Finite
