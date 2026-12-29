/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.General.Posterior
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Gamma

/-!
# Conjugate updating of rates

* `posterior_eq_of_setLIntegral`: a law that is proportional to prior times likelihood is the
  posterior.
* `posterior_binomial_beta`: `y` successes in `n` trials turn `Beta(a, b)` into
  `Beta(a + y, b + n − y)`.
* `posterior_poisson_gamma`: `y` events in the exposure `e` turn `Gamma(a, r)` into
  `Gamma(a + y, r + e)`.
* `posterior_binomial_beta_two`, `posterior_poisson_gamma_two`: updating on two periods gives
  the same as updating once on the totals, so cumulative counts can replace daily increments.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal unitInterval

namespace BayesianStatistics.General

/-- **Recognizing a posterior.**  At an observation `y` of positive probability, a probability
measure `ν` proportional to prior times likelihood is the posterior. -/
theorem posterior_eq_of_setLIntegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSingletonClass Y] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {O : Kernel X Y} [IsMarkovKernel O] {y : Y}
    {C : ℝ≥0∞} (hC : C ≠ 0)
    (h : ∀ s, MeasurableSet s → ∫⁻ x in s, O x {y} ∂μ = C * ν s) : posterior O μ y = ν := by
  have h1 : (O ∘ₘ μ) {y} = C := by
    rw [Measure.bind_apply (measurableSet_singleton y) O.aemeasurable, ← setLIntegral_univ,
      h _ MeasurableSet.univ, measure_univ, mul_one]
  have hC' : C ≠ ∞ := h1 ▸ measure_ne_top _ _
  ext s hs
  rw [posterior_atom μ O y (h1 ▸ hC) s hs, h1, h s hs, ← mul_assoc, ENNReal.inv_mul_cancel hC hC',
    one_mul]

/-- The same with densities. -/
theorem posterior_eq_of_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSingletonClass Y] {m : Measure X}
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure (m.withDensity f)] [IsProbabilityMeasure (m.withDensity g)]
    {O : Kernel X Y} [IsMarkovKernel O] {y : Y} {C : ℝ≥0∞} (hC : C ≠ 0)
    (h : ∀ x, f x * O x {y} = C * g x) :
    posterior O (m.withDensity f) y = m.withDensity g := by
  refine posterior_eq_of_setLIntegral hC fun s hs => ?_
  have hO : Measurable fun x => O x {y} := O.measurable_coe (measurableSet_singleton y)
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hf hO hs, withDensity_apply _ hs,
    ← lintegral_const_mul _ hg]
  exact lintegral_congr fun x => h x

/-! ## Beta and binomial -/

/-- The number of successes in `n` trials with success rate `θ`, as a kernel on `ℝ`.  Outside
`[0, 1]` the rate is projected to the interval. -/
noncomputable def binomialKernel (n : ℕ) : Kernel ℝ ℕ where
  toFun θ := binomial n (Set.projIcc 0 1 zero_le_one θ)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    have : ∀ θ : ℝ, binomial n (Set.projIcc 0 1 zero_le_one θ) s =
        ∑' k : s, binomial n (Set.projIcc 0 1 zero_le_one θ) {(k : ℕ)} := fun θ =>
      (Measure.tsum_indicator_apply_singleton _ s (.of_discrete)).symm.trans
        (tsum_subtype s _).symm
    simp only [this, binomial_singleton]
    refine Measurable.tsum fun k => ?_
    have h : Measurable fun θ : ℝ => (Set.projIcc (0 : ℝ) 1 zero_le_one θ : ℝ) :=
      (continuous_subtype_val.comp continuous_projIcc).measurable
    fun_prop

instance (n : ℕ) : IsMarkovKernel (binomialKernel n) :=
  ⟨fun θ => by change IsProbabilityMeasure (binomial n _); infer_instance⟩

theorem binomialKernel_singleton (n y : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    binomialKernel n θ {y} = ENNReal.ofReal (n.choose y * θ ^ y * (1 - θ) ^ (n - y)) := by
  change binomial n (Set.projIcc 0 1 zero_le_one θ) {y} = _
  rw [binomial_singleton, Set.projIcc_of_mem zero_le_one ⟨h0.le, h1.le⟩]

/-- **Beta–binomial updating.** -/
theorem posterior_binomial_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n y : ℕ} (hy : y ≤ n) :
    haveI := isProbabilityMeasureBeta ha hb
    posterior (binomialKernel n) (betaMeasure a b) y =
      betaMeasure (a + y) (b + (n - y : ℕ)) := by
  have ha' : 0 < a + y := by positivity
  have hb' : 0 < b + (n - y : ℕ) := by positivity
  have i1 : IsProbabilityMeasure (volume.withDensity (betaPDF a b)) :=
    isProbabilityMeasureBeta ha hb
  have i2 : IsProbabilityMeasure (volume.withDensity (betaPDF (a + y) (b + (n - y : ℕ)))) :=
    isProbabilityMeasureBeta ha' hb'
  have hB := beta_pos ha hb
  have hB' := beta_pos ha' hb'
  have hch : (0 : ℝ) < n.choose y := Nat.cast_pos.mpr (Nat.choose_pos hy)
  refine posterior_eq_of_density (m := volume) (f := betaPDF a b)
    (g := betaPDF (a + y) (b + (n - y : ℕ)))
    (C := ENNReal.ofReal (n.choose y * beta (a + y) (b + (n - y : ℕ)) / beta a b))
    (measurable_betaPDFReal a b).ennreal_ofReal (measurable_betaPDFReal _ _).ennreal_ofReal
    (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity) fun θ => ?_
  rcases le_or_gt θ 0 with h0 | h0
  · rw [betaPDF_eq_zero_of_nonpos h0, betaPDF_eq_zero_of_nonpos h0, zero_mul, mul_zero]
  rcases le_or_gt 1 θ with h1 | h1
  · rw [betaPDF_eq_zero_of_one_le h1, betaPDF_eq_zero_of_one_le h1, zero_mul, mul_zero]
  have h1' : 0 < 1 - θ := sub_pos.mpr h1
  rw [betaPDF_of_pos_lt_one h0 h1, betaPDF_of_pos_lt_one h0 h1, binomialKernel_singleton n y h0 h1,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show a + (y : ℝ) - 1 = (a - 1) + y by ring,
    show b + ((n - y : ℕ) : ℝ) - 1 = (b - 1) + ((n - y : ℕ) : ℝ) by ring,
    rpow_add h0, rpow_add h1', rpow_natCast, rpow_natCast]
  field_simp

/-- **Two periods or their total**: the same Beta posterior. -/
theorem posterior_binomial_beta_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n₁ y₁ n₂ y₂ : ℕ}
    (h₁ : y₁ ≤ n₁) (h₂ : y₂ ≤ n₂) :
    haveI := isProbabilityMeasureBeta ha hb
    haveI := isProbabilityMeasureBeta (α := a + y₁) (β := b + (n₁ - y₁ : ℕ)) (by positivity)
      (by positivity)
    posterior (binomialKernel n₂) (betaMeasure (a + y₁) (b + (n₁ - y₁ : ℕ))) y₂ =
      posterior (binomialKernel (n₁ + n₂)) (betaMeasure a b) (y₁ + y₂) := by
  rw [posterior_binomial_beta (by positivity) (by positivity) h₂,
    posterior_binomial_beta ha hb (add_le_add h₁ h₂),
    show n₁ + n₂ - (y₁ + y₂) = (n₁ - y₁) + (n₂ - y₂) by omega]
  push_cast
  rw [add_assoc, add_assoc]

/-! ## Gamma and Poisson -/

/-- The number of events in the exposure `e` with rate `θ`, as a kernel on `ℝ`. -/
noncomputable def poissonKernel (e : ℝ≥0) : Kernel ℝ ℕ where
  toFun θ := poissonMeasure (θ.toNNReal * e)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    have : ∀ θ : ℝ, poissonMeasure (θ.toNNReal * e) s =
        ∑' k : s, poissonMeasure (θ.toNNReal * e) {(k : ℕ)} := fun θ =>
      (Measure.tsum_indicator_apply_singleton _ s (.of_discrete)).symm.trans
        (tsum_subtype s _).symm
    simp only [this, poissonMeasure_singleton]
    exact Measurable.tsum fun k => by fun_prop

instance (e : ℝ≥0) : IsMarkovKernel (poissonKernel e) :=
  ⟨fun θ => by change IsProbabilityMeasure (poissonMeasure _); infer_instance⟩

theorem poissonKernel_singleton (e : ℝ≥0) (y : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) :
    poissonKernel e θ {y} = ENNReal.ofReal (exp (-(θ * e)) * (θ * e) ^ y / y.factorial) := by
  change poissonMeasure (θ.toNNReal * e) {y} = _
  rw [poissonMeasure_singleton]
  simp [Real.coe_toNNReal θ h0]

/-- **Gamma–Poisson updating.** -/
theorem posterior_poisson_gamma {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {e : ℝ≥0} (he : 0 < e)
    (y : ℕ) :
    haveI := isProbabilityMeasure_gammaMeasure ha hr
    posterior (poissonKernel e) (gammaMeasure a r) y = gammaMeasure (a + y) (r + e) := by
  have ha' : 0 < a + y := by positivity
  have he' : (0 : ℝ) < e := NNReal.coe_pos.mpr he
  have hr' : 0 < r + e := by positivity
  have i1 : IsProbabilityMeasure (volume.withDensity (gammaPDF a r)) :=
    isProbabilityMeasure_gammaMeasure ha hr
  have i2 : IsProbabilityMeasure (volume.withDensity (gammaPDF (a + y) (r + e))) :=
    isProbabilityMeasure_gammaMeasure ha' hr'
  have hG := Real.Gamma_pos_of_pos ha
  have hG' := Real.Gamma_pos_of_pos ha'
  have hp := rpow_pos_of_pos hr a
  have hp' := rpow_pos_of_pos hr' (a + y)
  have hf : (0 : ℝ) < y.factorial := Nat.cast_pos.mpr y.factorial_pos
  refine posterior_eq_of_density (m := volume) (f := gammaPDF a r)
    (g := gammaPDF (a + y) (r + e))
    (C := ENNReal.ofReal (r ^ a / Gamma a * (e : ℝ) ^ y / y.factorial *
      (Gamma (a + y) / (r + e) ^ (a + y))))
    (measurable_gammaPDFReal a r).ennreal_ofReal (measurable_gammaPDFReal _ _).ennreal_ofReal
    (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity) fun θ => ?_
  rcases lt_or_ge θ 0 with h0 | h0
  · rw [gammaPDF_of_neg h0, gammaPDF_of_neg h0, zero_mul, mul_zero]
  rw [gammaPDF_of_nonneg h0, gammaPDF_of_nonneg h0, poissonKernel_singleton e y h0,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h2 : exp (-((r + e) * θ)) = exp (-(r * θ)) * exp (-(θ * e)) := by
    rw [← exp_add]; congr 1; ring
  have h3 : θ ^ (a + y - 1) = θ ^ (a - 1) * θ ^ y := by
    rcases h0.eq_or_lt with h | h
    · rcases Nat.eq_zero_or_pos y with hy | hy
      · simp [hy]
      · have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
        rw [← h, zero_rpow (by linarith), zero_pow hy.ne', mul_zero]
    · rw [show a + (y : ℝ) - 1 = (a - 1) + y by ring, rpow_add h, rpow_natCast]
  rw [h2, h3, mul_pow]
  field_simp

/-- **Two periods or their total**: the same Gamma posterior. -/
theorem posterior_poisson_gamma_two {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {e₁ e₂ : ℝ≥0}
    (h₁ : 0 < e₁) (h₂ : 0 < e₂) (y₁ y₂ : ℕ) :
    haveI := isProbabilityMeasure_gammaMeasure ha hr
    haveI := isProbabilityMeasure_gammaMeasure (a := a + y₁) (r := r + e₁) (by positivity)
      (by positivity)
    posterior (poissonKernel e₂) (gammaMeasure (a + y₁) (r + e₁)) y₂ =
      posterior (poissonKernel (e₁ + e₂)) (gammaMeasure a r) (y₁ + y₂) := by
  rw [posterior_poisson_gamma (by positivity) (by positivity) h₂,
    posterior_poisson_gamma ha hr (by positivity)]
  push_cast
  rw [add_assoc, add_assoc]

end BayesianStatistics.General
