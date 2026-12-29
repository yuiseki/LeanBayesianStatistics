/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.General.Ergodic

/-!
# A Gibbs sampler on an unbounded space

`autoregression a v` moves from `x` to `N(a x, v)`.  It is the simplest chain on `ℝ` to which
Doeblin's condition does not apply but Harris' theorem does.

* `autoregression_comp`: two such steps are again of this form.
* `autoregression_invariant`: `N(0, s)` is invariant if `a² s + v = s`.
* `autoregression_tendsto`: for `|a| < 1` the chain converges to it from every start.
* `bivariateGibbs_tendsto`: the Gibbs sampler that alternates between the two conditional laws
  `N(r x, 1 − r²)` of a standard normal pair with correlation `r` converges to the standard
  normal law, for every `|r| < 1` and every start.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BayesianStatistics.Gaussian

/-- The kernel `x ↦ N(a x, v)`. -/
noncomputable def autoregression (a : ℝ) (v : ℝ≥0) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map fun q => a * q.1 + q.2

instance (a : ℝ) (v : ℝ≥0) : IsMarkovKernel (autoregression a v) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem autoregression_apply (a : ℝ) (v : ℝ≥0) (x : ℝ) :
    autoregression a v x = gaussianReal (a * x) v := by
  rw [autoregression, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  have := gaussianReal_map_const_add (μ := 0) (v := v) (a * x)
  rw [zero_add] at this
  exact this

/-- One step from a normal law. -/
theorem autoregression_comp_gaussianReal (a m : ℝ) (s v : ℝ≥0) :
    autoregression a v ∘ₘ gaussianReal m s =
      gaussianReal (a * m) (.mk (a ^ 2) (sq_nonneg a) * s + v) := by
  have h := gaussianReal_conv_gaussianReal (m₁ := a * m) (m₂ := 0)
    (v₁ := .mk (a ^ 2) (sq_nonneg a) * s) (v₂ := v)
  rw [add_zero] at h
  rw [← h, ← gaussianReal_map_const_mul]
  ext t ht
  rw [Measure.bind_apply ht (Kernel.aemeasurable _), Measure.conv,
    Measure.map_apply (by fun_prop) ht, Measure.prod_apply (ht.preimage (by fun_prop)),
    lintegral_map (measurable_measure_prodMk_left (ht.preimage (by fun_prop))) (by fun_prop)]
  refine lintegral_congr fun x => ?_
  have h2 := gaussianReal_map_const_add (μ := 0) (v := v) (a * x)
  rw [zero_add] at h2
  rw [autoregression_apply, ← h2, Measure.map_apply (by fun_prop) ht]
  rfl

theorem autoregression_comp (a b : ℝ) (v w : ℝ≥0) :
    autoregression b w ∘ₖ autoregression a v =
      autoregression (b * a) (.mk (b ^ 2) (sq_nonneg b) * v + w) := by
  ext1 x
  rw [Kernel.comp_apply, autoregression_apply, autoregression_comp_gaussianReal,
    autoregression_apply, mul_assoc]

theorem autoregression_invariant {a : ℝ} {v s : ℝ≥0} (h : a ^ 2 * s + v = s) :
    (autoregression a v).Invariant (gaussianReal 0 s) := by
  have e : NNReal.mk (a ^ 2) (sq_nonneg a) * s + v = s := NNReal.eq (by simpa using h)
  exact (autoregression_comp_gaussianReal a 0 s v).trans (by rw [mul_zero, e])

theorem integrable_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x => x ^ 2) (gaussianReal m v) :=
  (memLp_id_gaussianReal 2).integrable_sq

theorem integral_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal m v = m ^ 2 + v := by
  have h := variance_eq_sub (μ := gaussianReal m v) (X := id) (memLp_id_gaussianReal 2)
  rw [variance_id_gaussianReal] at h
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at h
  linarith

/-- Normal laws with bounded mean have a common part on `[0, 1]`. -/
theorem exists_minorization {v : ℝ≥0} (hv : v ≠ 0) (ρ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ m, |m| ≤ ρ →
      ENNReal.ofReal ε • (volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ gaussianReal m v := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set c := (√(2 * Real.pi * v))⁻¹ * Real.exp (-(1 + ρ) ^ 2 / (2 * v)) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨min c 1, lt_min hc0 one_pos, min_le_right _ _, fun m hm => ?_⟩
  refine Measure.le_iff.mpr fun t ht => ?_
  rw [gaussianReal_apply _ hv, Measure.smul_apply, Measure.restrict_apply ht, smul_eq_mul,
    ← setLIntegral_const]
  refine (setLIntegral_mono' (ht.inter measurableSet_Icc) fun y hy => ?_).trans
    (lintegral_mono_set Set.inter_subset_left)
  refine ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans ?_)
  rw [hc, gaussianPDFReal]
  have h1 : (y - m) ^ 2 ≤ (1 + ρ) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> linarith [hy.2.1, hy.2.2, (abs_le.mp hm).1, (abs_le.mp hm).2]
  gcongr

/-- **Convergence from every start**, although the state space is unbounded. -/
theorem autoregression_tendsto {a : ℝ} {v s : ℝ≥0} (ha : |a| < 1) (hv : v ≠ 0)
    (h : a ^ 2 * s + v = s) {t : Set ℝ} (ht : MeasurableSet t) (x : ℝ) :
    Tendsto (fun n => ((autoregression a v ^ n) x).real t) atTop
      (𝓝 ((gaussianReal 0 s).real t)) := by
  have ha2 : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one a).mpr ha
  have hg : 0 < 1 - a ^ 2 := sub_pos.mpr ha2
  set R : ℝ := 2 * v / (1 - a ^ 2) + 1 with hR
  obtain ⟨ε, hε, hε1, hmin⟩ := exists_minorization hv √R
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine General.harris_tendsto (V := fun x => x ^ 2) (γ := a ^ 2) (K := v) (R := R) (ε := ε)
    (ν := volume.restrict (Set.Icc (0 : ℝ) 1)) (fun x => sq_nonneg x)
    (fun x => ?_) ha2 v.2 (fun x => ?_) hε hε1 ?_ (fun x hx => ?_)
    (autoregression_invariant h) (integrable_sq_gaussianReal 0 s) ht x
  · rw [autoregression_apply]; exact integrable_sq_gaussianReal _ _
  · rw [autoregression_apply, integral_sq_gaussianReal, mul_pow]
  · rw [hR, mul_add, mul_div_cancel₀ _ hg.ne']; linarith
  · rw [autoregression_apply]
    refine hmin _ ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg x) ha.le).trans (Real.abs_le_sqrt hx)

/-- **The Gibbs sampler for a standard normal pair with correlation `r`** converges to the
standard normal law from every start. -/
theorem bivariateGibbs_tendsto {r : ℝ} {w : ℝ≥0} (hr : |r| < 1) (hw : r ^ 2 + w = 1) {t : Set ℝ}
    (ht : MeasurableSet t) (x : ℝ) :
    Tendsto (fun n => (((autoregression r w ∘ₖ autoregression r w) ^ n) x).real t) atTop
      (𝓝 ((gaussianReal 0 1).real t)) := by
  have hr2 : r ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one r).mpr hr
  have hw0 : w ≠ 0 := fun h0 => by
    rw [h0, NNReal.coe_zero] at hw
    linarith
  rw [autoregression_comp]
  refine autoregression_tendsto ?_ (by simp [hw0]) ?_ ht x
  · rwa [← sq, abs_of_nonneg (sq_nonneg r)]
  · have hw' : (w : ℝ) = 1 - r ^ 2 := by linarith
    simp only [NNReal.coe_one, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, hw']
    ring

end BayesianStatistics.Gaussian
