/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from LeanStateEstimation/Filtering.lean and its Goal.lean.
-/
import LeanBayesianStatistics.General.Posterior

/-!
# Bayesian filtering on general spaces

`B : Kernel H X` is the belief about the state given the history, `T` the transition and
`O` the observation kernel.  `filterStep B T O : Kernel (H × Y) X` is the updated belief,
jointly measurable in the history and the new observation.

* `filterStep_disintegrates`, `filterStep_joint_law`: predicting the next observation and
  then drawing the updated state gives the joint law of the model.
* `filterStep_ae_posterior`: for every history the update is Mathlib's `posterior` for the
  predicted law as prior.
* `filterStep_average`: the updated belief averaged over the next observation is the
  predicted law.
-/

open MeasureTheory ProbabilityTheory Filter MeasurableSpace
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace BayesianStatistics.General

noncomputable section

section Filtering
variable {H X Y : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]

/-- The predicted state law, given the history. -/
def predict (B : Kernel H X) (T : Kernel X X) : Kernel H X := T ∘ₖ B

/-- The joint conditional law of next observation and next state, given history. -/
def stepJoint (B : Kernel H X) (T : Kernel X X) (O : Kernel X Y) : Kernel H (Y × X) :=
  ((predict B T) ⊗ₖ (O.comap Prod.snd measurable_snd)).map Prod.swap

/-- The predicted law of the next observation, given the history. -/
def nextObservation (B : Kernel H X) (T : Kernel X X) (O : Kernel X Y) : Kernel H Y :=
  O ∘ₖ predict B T

/-- Prediction by Markov kernels is Markov. -/
instance instIsMarkovKernelPredict (B : Kernel H X) (T : Kernel X X)
    [IsMarkovKernel B] [IsMarkovKernel T] : IsMarkovKernel (predict B T) := by
  unfold predict
  infer_instance

/-- The joint step law is Markov. -/
instance instIsMarkovKernelStepJoint (B : Kernel H X) (T : Kernel X X) (O : Kernel X Y)
    [IsMarkovKernel B] [IsMarkovKernel T] [IsMarkovKernel O] :
    IsMarkovKernel (stepJoint B T O) := by
  unfold stepJoint
  exact Kernel.IsMarkovKernel.map _ measurable_swap

/-- A jointly measurable Bayesian update, not a pointwise choice of posteriors. -/
def filterStep [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace.CountableOrCountablyGenerated H Y]
    (B : Kernel H X) (T : Kernel X X) (O : Kernel X Y)
    [IsMarkovKernel B] [IsMarkovKernel T] [IsMarkovKernel O] : Kernel (H × Y) X :=
  (stepJoint B T O).condKernel

variable (B : Kernel H X) (T : Kernel X X) (O : Kernel X Y)
  [IsMarkovKernel B] [IsMarkovKernel T] [IsMarkovKernel O]

/-- Fixing a history recovers the usual generative law of state and observation. -/
theorem stepJoint_apply (h : H) :
    stepJoint B T O h = ((predict B T h) ⊗ₘ O).map Prod.swap := by
  unfold stepJoint
  rw [Kernel.map_apply _ measurable_swap]
  congr 1
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  rfl

/-- The predicted observation distribution is the first marginal of the joint law. -/
theorem stepJoint_fst : (stepJoint B T O).fst = nextObservation B T O := by
  ext h : 1
  rw [Kernel.fst_apply, stepJoint_apply]
  change ((predict B T h ⊗ₘ O).map Prod.swap).fst = _
  rw [Measure.fst_map_swap, Measure.snd_compProd]
  unfold nextObservation
  rw [Kernel.comp_apply]

variable [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace.CountableOrCountablyGenerated H Y]

/-- The updated belief disintegrates the jointly generated observation-state law. -/
theorem filterStep_disintegrates :
    nextObservation B T O ⊗ₖ filterStep B T O = stepJoint B T O := by
  rw [← stepJoint_fst B T O]
  exact Kernel.disintegrate (stepJoint B T O) (stepJoint B T O).condKernel

/-- The jointly measurable update agrees with ordinary Bayesian inversion for
every fixed history, a.e. under that history's predicted observation law. -/
theorem filterStep_ae_posterior (h : H) :
    (fun y => filterStep B T O (h, y)) =ᵐ[nextObservation B T O h]
      (posterior O (predict B T h)) := by
  have h1 := Kernel.condKernel_apply_eq_condKernel (stepJoint B T O) h
  rw [stepJoint_fst B T O] at h1
  have h2 : ((stepJoint B T O h).condKernel : Y → Measure X) =
      (posterior O (predict B T h) : Y → Measure X) := by
    unfold posterior
    congr 2
    exact stepJoint_apply B T O h
  rw [h2] at h1
  exact h1

/-- For an arbitrary prior law of histories, sequentially generating the new
observation then the updated state reproduces the full joint law. -/
theorem filterStep_joint_law (ν : Measure H) [IsProbabilityMeasure ν] :
    (ν ⊗ₘ stepJoint B T O).map MeasurableEquiv.prodAssoc.symm =
      (ν ⊗ₘ nextObservation B T O) ⊗ₘ filterStep B T O := by
  conv_lhs => rw [← filterStep_disintegrates B T O]
  exact Measure.compProd_assoc

/-- Averaging the updated belief over the newly observed data recovers the
predicted state law. This is the calibration / total probability identity. -/
theorem filterStep_average (h : H) :
    (Kernel.comap (filterStep B T O) (fun y : Y => (h, y)) measurable_prodMk_left)
        ∘ₘ nextObservation B T O h = predict B T h := by
  have hae := filterStep_ae_posterior B T O h
  have h1 : (Kernel.comap (filterStep B T O) (fun y : Y => (h, y)) measurable_prodMk_left)
        ∘ₘ nextObservation B T O h =
      (posterior O (predict B T h)) ∘ₘ nextObservation B T O h :=
    Measure.comp_congr (by
      filter_upwards [hae] with y hy
      rw [Kernel.comap_apply]
      exact hy)
  rw [h1]
  have h2 : nextObservation B T O h = O ∘ₘ predict B T h := by
    unfold nextObservation
    rw [Kernel.comp_apply]
  rw [h2]
  exact posterior_comp_self

end Filtering

end

end BayesianStatistics.General
