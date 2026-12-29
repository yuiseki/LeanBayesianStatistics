/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from LeanSpatialStatistics/RandomField/ConditionalLaw.lean and Markov.lean.
-/
import Mathlib

/-!
# Conditional laws of `g(Y) + R` with `R` independent of `Y`

* `condDistrib_add_eq`: the conditional law of `g(Y) + R` given `Y = y` is the law of `R`
  translated by `g y`.
* `condIndepFun_add_iff`: `g(Y) + R₁` and `h(Y) + R₂` are conditionally independent given
  `Y` iff `R₁` and `R₂` are independent, when `(R₁, R₂)` is independent of `Y`.

No distribution is assumed for `Y` or `R`.  The Gaussian conditional laws are the case in
which `g` is linear and `R` is Gaussian.
-/

open MeasureTheory ProbabilityTheory

namespace BayesianStatistics.General

section Shift

variable {Ω β E : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace E]
  [AddCommGroup E] [MeasurableAdd₂ E]

/-- The kernel `y ↦ law of g y + r`, `r ~ ν`. -/
noncomputable def shiftKernel (ν : Measure E) [SFinite ν] (g : β → E) (hg : Measurable g) :
    Kernel β E :=
  (Kernel.deterministic g hg ×ₖ Kernel.const β ν).map (fun p => p.1 + p.2)

theorem shiftKernel_apply (ν : Measure E) [SFinite ν] {g : β → E} (hg : Measurable g) (y : β) :
    shiftKernel ν g hg y = ν.map (fun r => g y + r) := by
  rw [shiftKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

instance (ν : Measure E) [IsProbabilityMeasure ν] (g : β → E) (hg : Measurable g) :
    IsMarkovKernel (shiftKernel ν g hg) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem compProd_shiftKernel (μ : Measure β) [SFinite μ] (ν : Measure E) [IsProbabilityMeasure ν]
    {g : β → E} (hg : Measurable g) :
    μ ⊗ₘ shiftKernel ν g hg = (μ.prod ν).map (fun p => (p.1, g p.1 + p.2)) := by
  have hT : Measurable (fun p : β × E => (p.1, g p.1 + p.2)) := by fun_prop
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hT hs, Measure.prod_apply (hT hs)]
  refine lintegral_congr fun y => ?_
  rw [shiftKernel_apply, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

variable {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β} {R : Ω → E} {g : β → E}

theorem map_prodMk_add (hY : AEMeasurable Y P) (hR : AEMeasurable R P) (hg : Measurable g)
    (h : IndepFun R Y P) :
    P.map (fun ω => (Y ω, g (Y ω) + R ω)) = P.map Y ⊗ₘ shiftKernel (P.map R) g hg := by
  rw [compProd_shiftKernel, ← (indepFun_iff_map_prod_eq_prod_map_map hY hR).mp h.symm,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hY.prodMk hR)]
  rfl

/-- **The conditional law of `g(Y) + R` given `Y`, for `R` independent of `Y`**,
is the law of `R` translated by `g y`. -/
theorem condDistrib_add_eq [StandardBorelSpace E] (hY : AEMeasurable Y P)
    (hR : AEMeasurable R P) (hg : Measurable g) (h : IndepFun R Y P) :
    condDistrib (fun ω => g (Y ω) + R ω) Y P =ᵐ[P.map Y]
      fun y => (P.map R).map (fun r => g y + r) := by
  have h1 := condDistrib_ae_eq_of_measure_eq_compProd hY
    (Y := fun ω => g (Y ω) + R ω) ((hg.comp_aemeasurable hY).add hR) (map_prodMk_add hY hR hg h)
  filter_upwards [h1] with y hy
  rw [hy, shiftKernel_apply]

end Shift

/-! ## Conditional independence after removing the observed part -/

section CondIndep

variable {Ω β E F : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace β]
  [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableNeg E] [StandardBorelSpace E]
  [MeasurableSpace F] [AddCommGroup F] [MeasurableAdd₂ F] [MeasurableNeg F] [StandardBorelSpace F]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β} {R₁ : Ω → E} {R₂ : Ω → F}
  {g : β → E} {h : β → F}

omit [MeasurableNeg E] [StandardBorelSpace E] [MeasurableNeg F] [StandardBorelSpace F] in
/-- Addition on a product is measurable (missing from Mathlib v4.35.0). -/
instance instMeasurableAdd₂Prod : MeasurableAdd₂ (E × F) where
  measurable_add := by
    change Measurable fun p : (E × F) × (E × F) => (p.1.1 + p.2.1, p.1.2 + p.2.2)
    fun_prop

omit [MeasurableAdd₂ E] [StandardBorelSpace E] [MeasurableAdd₂ F] [StandardBorelSpace F] in
/-- Negation on a product is measurable (missing from Mathlib v4.35.0). -/
instance instMeasurableNegProd : MeasurableNeg (E × F) where
  measurable_neg := by
    change Measurable fun p : E × F => (-p.1, -p.2)
    fun_prop

omit [MeasurableNeg E] [StandardBorelSpace E] [MeasurableNeg F] [StandardBorelSpace F] in
theorem shiftKernel_prod (ν₁ : Measure E) [IsProbabilityMeasure ν₁] (ν₂ : Measure F)
    [IsProbabilityMeasure ν₂] (hg : Measurable g) (hh : Measurable h) :
    shiftKernel ν₁ g hg ×ₖ shiftKernel ν₂ h hh =
      shiftKernel (ν₁.prod ν₂) (fun y => (g y, h y)) (hg.prodMk hh) := by
  ext1 y
  rw [Kernel.prod_apply, shiftKernel_apply, shiftKernel_apply, shiftKernel_apply,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rfl

omit [MeasurableNeg F] [StandardBorelSpace F] [StandardBorelSpace E] in
/-- A translated product determines the translated law. -/
theorem compProd_shiftKernel_injective (μ : Measure β) [IsProbabilityMeasure μ]
    {ν ν' : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (hg : Measurable g)
    (e : μ ⊗ₘ shiftKernel ν g hg = μ ⊗ₘ shiftKernel ν' g hg) : ν = ν' := by
  rw [compProd_shiftKernel, compProd_shiftKernel] at e
  have hT : Measurable (fun p : β × E => (p.1, g p.1 + p.2)) := by fun_prop
  have hU : Measurable (fun p : β × E => -g p.1 + p.2) := by fun_prop
  have e2 := congrArg (Measure.map (fun p : β × E => -g p.1 + p.2)) e
  rw [Measure.map_map hU hT, Measure.map_map hU hT] at e2
  have : (fun p : β × E => -g p.1 + p.2) ∘ (fun p : β × E => (p.1, g p.1 + p.2)) = Prod.snd := by
    funext p; simp
  rw [this] at e2
  simpa using e2

/-- **Removing the observed part.** If `(R₁, R₂)` is independent of `Y`, then
`g(Y) + R₁` and `h(Y) + R₂` are conditionally independent given `Y` iff `R₁` and
`R₂` are independent. -/
theorem condIndepFun_add_iff (hY : Measurable Y) (hR₁ : Measurable R₁) (hR₂ : Measurable R₂)
    (hg : Measurable g) (hh : Measurable h) (hi : IndepFun (fun ω => (R₁ ω, R₂ ω)) Y P) :
    (fun ω => g (Y ω) + R₁ ω) ⟂ᵢ[Y, hY; P] (fun ω => h (Y ω) + R₂ ω) ↔ IndepFun R₁ R₂ P := by
  have h1 := map_prodMk_add hY.aemeasurable hR₁.aemeasurable hg (hi.comp measurable_fst measurable_id)
  have h2 := map_prodMk_add hY.aemeasurable hR₂.aemeasurable hh (hi.comp measurable_snd measurable_id)
  have h12 := map_prodMk_add hY.aemeasurable (hR₁.prodMk hR₂).aemeasurable (hg.prodMk hh) hi
  have hd1 := condDistrib_ae_eq_of_measure_eq_compProd hY.aemeasurable
    (Y := fun ω => g (Y ω) + R₁ ω) (by fun_prop) h1
  have hd2 := condDistrib_ae_eq_of_measure_eq_compProd hY.aemeasurable
    (Y := fun ω => h (Y ω) + R₂ ω) (by fun_prop) h2
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib (by fun_prop) (by fun_prop) hY,
    ← Measure.compProd_eq_comp_prod]
  have hk : condDistrib (fun ω => g (Y ω) + R₁ ω) Y P ×ₖ condDistrib (fun ω => h (Y ω) + R₂ ω) Y P
      =ᵐ[P.map Y] shiftKernel (P.map R₁) g hg ×ₖ shiftKernel (P.map R₂) h hh := by
    filter_upwards [hd1, hd2] with y e1 e2
    rw [Kernel.prod_apply, Kernel.prod_apply, e1, e2]
  rw [Measure.compProd_congr hk, shiftKernel_prod,
    indepFun_iff_map_prod_eq_prod_map_map hR₁.aemeasurable hR₂.aemeasurable]
  have e : P.map (fun ω => (Y ω, g (Y ω) + R₁ ω, h (Y ω) + R₂ ω)) =
      P.map Y ⊗ₘ shiftKernel (P.map fun ω => (R₁ ω, R₂ ω)) (fun y => (g y, h y)) (hg.prodMk hh) := h12
  rw [e]
  constructor
  · exact compProd_shiftKernel_injective _ (hg.prodMk hh)
  · intro h3
    congr 1
    ext1 y
    rw [shiftKernel_apply, shiftKernel_apply, h3]

end CondIndep

end BayesianStatistics.General
