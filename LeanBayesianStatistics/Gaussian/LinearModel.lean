/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanBayesianStatistics.Gaussian.Conditioning

/-!
# The linear Gaussian model

Prior `θ ~ N(m, S)` and observation `y | θ ~ N(A θ, R)`, with `S` and `R` positive
semidefinite.  This is Bayesian linear regression with known noise and the update step of
the Kalman filter.

* `linearObservation A R`: the observation kernel.
* `posterior_linearObservation`: Mathlib's `posterior` is
  `N(m + G (y − A m), S − G A S)` for every gain `G (A S Aᵀ + R) = S Aᵀ`, for almost every
  `y`.  Such a gain always exists (`exists_linearGain`).
* `posterior_linearObservation_of_posDef`: for a positive definite `R` the gain is
  `S Aᵀ (A S Aᵀ + R)⁻¹`.

This connects the conditional laws of `Gaussian/Conditioning.lean`, which are about random
variables, with the posterior kernel, which is about a prior and a likelihood.
-/

namespace BayesianStatistics.Gaussian

open MeasureTheory ProbabilityTheory Matrix Finset WithLp General

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The linear map `θ ↦ A θ` between Euclidean spaces. -/
noncomputable def linMap (A : Matrix κ ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

omit [DecidableEq κ] in
theorem linMap_apply (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (j : κ) :
    linMap A x j = ∑ i, A j i * x i := by
  simp [linMap, Matrix.toLpLin_apply, mulVec, dotProduct]

/-- The observation kernel `θ ↦ N(A θ, R)`. -/
noncomputable def linearObservation (A : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) :=
  shiftKernel (multivariateGaussian 0 R) (linMap A) (linMap A).continuous.measurable

instance (A : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) : IsMarkovKernel (linearObservation A R) := by
  unfold linearObservation; infer_instance

theorem linearObservation_apply (A : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) :
    linearObservation A R x = multivariateGaussian (linMap A x) R := by
  rw [linearObservation, shiftKernel_apply, multivariateGaussian_map_add, add_zero]

section Model

variable (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (R : Matrix κ κ ℝ)

/-- The joint law of the parameter and the independent noise. -/
noncomputable def modelMeasure : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
  (multivariateGaussian m S).prod (multivariateGaussian 0 R)

instance : IsProbabilityMeasure (modelMeasure m S R) := by unfold modelMeasure; infer_instance

/-- The parameter, as a family of random variables. -/
def param (i : ι) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) : ℝ := p.1 i

/-- The noise. -/
def noise (j : κ) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) : ℝ := p.2 j

/-- The observation `A θ + noise`. -/
def obs (j : κ) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) : ℝ :=
  ∑ i, A j i * param i p + noise j p

theorem hasGaussianLaw_id_model : HasGaussianLaw id (modelMeasure m S R) where
  aemeasurable := aemeasurable_id
  isGaussian_map := by rw [Measure.map_id, modelMeasure]; infer_instance

theorem hasGaussianLaw_param_obs :
    HasGaussianLaw (fun p => (fun i => param i p, fun j => obs A j p)) (modelMeasure m S R) := by
  let L : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ →L[ℝ] (ι → ℝ) × (κ → ℝ) :=
    (ContinuousLinearMap.pi fun i => (EuclideanSpace.proj i).comp (.fst ℝ _ _)).prod
      (ContinuousLinearMap.pi fun j =>
        (∑ i, A j i • (EuclideanSpace.proj i).comp (.fst ℝ _ _)) +
          (EuclideanSpace.proj j).comp (.snd ℝ _ _))
  convert (hasGaussianLaw_id_model m S R).map L using 1
  funext p
  ext i
  · simp [L, param]
  · simp [L, param, obs, noise]

theorem memLp_param (i : ι) : MemLp (param i) 2 (modelMeasure m S R) :=
  ((hasGaussianLaw_param_obs m S (0 : Matrix κ ι ℝ) R).fst.eval i).memLp_two

theorem memLp_obs (j : κ) : MemLp (obs A j) 2 (modelMeasure m S R) :=
  ((hasGaussianLaw_param_obs m S A R).snd.eval j).memLp_two

theorem memLp_noise (j : κ) : MemLp (noise j) 2 (modelMeasure m S R) := by
  have h := memLp_obs m S (0 : Matrix κ ι ℝ) R j
  convert h using 1
  funext p; simp [obs]

theorem map_fst_model : (modelMeasure m S R).map Prod.fst = multivariateGaussian m S := by
  rw [modelMeasure, ← Measure.fst, Measure.fst_prod]

theorem map_snd_model : (modelMeasure m S R).map Prod.snd = multivariateGaussian 0 R := by
  rw [modelMeasure, ← Measure.snd, Measure.snd_prod]

theorem integral_param (i : ι) : (modelMeasure m S R)[param i] = m i := by
  have h := integral_map (μ := modelMeasure m S R) (φ := Prod.fst)
    (f := fun x : EuclideanSpace ℝ ι => x i) (by fun_prop) (by fun_prop)
  rw [map_fst_model] at h
  refine h.symm.trans ?_
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (μ := multivariateGaussian m S) (φ := id) IsGaussian.integrable_id
  simpa using h2

theorem integral_noise (j : κ) : (modelMeasure m S R)[noise j] = 0 := by
  have h := integral_map (μ := modelMeasure m S R) (φ := Prod.snd)
    (f := fun x : EuclideanSpace ℝ κ => x j) (by fun_prop) (by fun_prop)
  rw [map_snd_model] at h
  refine h.symm.trans ?_
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
    (μ := multivariateGaussian (0 : EuclideanSpace ℝ κ) R) (φ := id) IsGaussian.integrable_id
  simpa using h2

theorem integral_obs (j : κ) : (modelMeasure m S R)[obs A j] = linMap A m j := by
  have h1 : ∀ i ∈ univ, Integrable (fun p => A j i * param i p) (modelMeasure m S R) :=
    fun i _ => ((memLp_param m S R i).integrable one_le_two).const_mul _
  unfold obs
  rw [integral_add (integrable_finsetSum _ h1) ((memLp_noise m S R j).integrable one_le_two),
    integral_finsetSum _ h1, integral_noise, add_zero, linMap_apply]
  simp only [integral_const_mul, integral_param]

variable {S R}

theorem covMat_param (hS : S.PosSemidef) :
    covMat (param (κ := κ)) (modelMeasure m S R) = S := by
  ext i l
  have h := covariance_map (μ := modelMeasure m S R) (Z := Prod.fst)
    (X := fun x : EuclideanSpace ℝ ι => x i) (Y := fun x => x l)
    (by fun_prop) (by fun_prop) (by fun_prop)
  rw [map_fst_model, covariance_eval_multivariateGaussian hS] at h
  exact h.symm

theorem covariance_noise (hR : R.PosSemidef) (j k : κ) :
    cov[noise (ι := ι) j, noise k; modelMeasure m S R] = R j k := by
  have h := covariance_map (μ := modelMeasure m S R) (Z := Prod.snd)
    (X := fun x : EuclideanSpace ℝ κ => x j) (Y := fun x => x k)
    (by fun_prop) (by fun_prop) (by fun_prop)
  rw [map_snd_model, covariance_eval_multivariateGaussian hR] at h
  exact h.symm

theorem covariance_param_noise (i : ι) (j : κ) :
    cov[param i, noise j; modelMeasure m S R] = 0 := by
  have h : IndepFun (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → _) Prod.snd
      (modelMeasure m S R) := indepFun_prod measurable_id measurable_id
  have h2 : IndepFun (param i) (noise j) (modelMeasure m S R) :=
    h.comp (φ := fun x : EuclideanSpace ℝ ι => x i) (ψ := fun x : EuclideanSpace ℝ κ => x j)
      (by fun_prop) (by fun_prop)
  exact h2.covariance_eq_zero (memLp_param m S R i) (memLp_noise m S R j)

theorem crossCov_param_obs (hS : S.PosSemidef) :
    crossCov param (obs A) (modelMeasure m S R) = S * Aᵀ := by
  ext i j
  have h1 : ∀ l, MemLp (fun p => A j l * param l p) 2 (modelMeasure m S R) :=
    fun l => (memLp_param m S R l).const_mul _
  have hc : ∀ l, cov[param i, param l; modelMeasure m S R] = S i l := fun l =>
    congrFun (congrFun (covMat_param (κ := κ) m (R := R) hS) i) l
  simp only [crossCov, Matrix.of_apply, Matrix.mul_apply, transpose_apply]
  rw [show obs A j = (fun p => ∑ i, A j i * param i p) + noise j from rfl,
    covariance_add_right (memLp_param m S R i) (memLp_finsetSum _ fun l _ => h1 l)
    (memLp_noise m S R j), covariance_param_noise, add_zero,
    covariance_fun_sum_right h1 (memLp_param m S R i)]
  exact sum_congr rfl fun l _ => by rw [covariance_const_mul_right, hc, mul_comm]

theorem covMat_obs (hS : S.PosSemidef) (hR : R.PosSemidef) :
    covMat (obs A) (modelMeasure m S R) = A * S * Aᵀ + R := by
  ext j k
  have h1 : ∀ l, MemLp (fun p => A j l * param l p) 2 (modelMeasure m S R) :=
    fun l => (memLp_param m S R l).const_mul _
  have hc : ∀ l, cov[param l, obs A k; modelMeasure m S R] = (S * Aᵀ) l k := fun l =>
    congrFun (congrFun (crossCov_param_obs m A (R := R) hS) l) k
  have hn : cov[noise j, obs A k; modelMeasure m S R] = R j k := by
    have h2 : ∀ l, MemLp (fun p => A k l * param l p) 2 (modelMeasure m S R) :=
      fun l => (memLp_param m S R l).const_mul _
    rw [show obs A k = (fun p => ∑ i, A k i * param i p) + noise k from rfl,
      covariance_add_right (memLp_noise m S R j) (memLp_finsetSum _ fun l _ => h2 l)
      (memLp_noise m S R k), covariance_noise m hR, covariance_fun_sum_right h2 (memLp_noise m S R j)]
    rw [sum_eq_zero fun l _ => by
      rw [covariance_const_mul_right, covariance_comm, covariance_param_noise, mul_zero], zero_add]
  simp only [covMat, Matrix.of_apply, Matrix.add_apply]
  rw [show obs A j = (fun p => ∑ i, A j i * param i p) + noise j from rfl,
    covariance_add_left (memLp_finsetSum _ fun l _ => h1 l) (memLp_noise m S R j)
      (memLp_obs m S A R k), hn, covariance_fun_sum_left h1 (memLp_obs m S A R k), Matrix.mul_assoc]
  congr 1
  exact sum_congr rfl fun l _ => by rw [covariance_const_mul_left, hc]

variable {A} {G : Matrix ι κ ℝ}

/-- **A gain exists for every linear Gaussian model**, also with singular covariances. -/
theorem exists_linearGain (A : Matrix κ ι ℝ) (hS : S.PosSemidef) (hR : R.PosSemidef) :
    ∃ G : Matrix ι κ ℝ, G * (A * S * Aᵀ + R) = S * Aᵀ := by
  obtain ⟨G, hG⟩ := exists_isGain (memLp_param (κ := κ) 0 S R) (memLp_obs 0 S A R)
  rw [IsGain, covMat_obs 0 A hS hR, crossCov_param_obs 0 A hS] at hG
  exact ⟨G, hG⟩

/-- **The posterior of the linear Gaussian model** is
`N(m + G (y − A m), S − G A S)`, for almost every observation. -/
theorem posterior_linearObservation (hS : S.PosSemidef) (hR : R.PosSemidef)
    (hG : G * (A * S * Aᵀ + R) = S * Aᵀ) :
    posterior (linearObservation A R) (multivariateGaussian m S)
      =ᵐ[linearObservation A R ∘ₘ multivariateGaussian m S]
      fun y => multivariateGaussian (m + linMap G (y - linMap A m)) (S - G * A * S) := by
  have hXY := hasGaussianLaw_param_obs m S A R
  have hg : IsGain param (obs A) (modelMeasure m S R) G := by
    rw [IsGain, covMat_obs m A hS hR, crossCov_param_obs m A hS, hG]
  have hX2 := memLp_param (κ := κ) m S R
  have hY2 := memLp_obs m S A R
  have hres := (hasGaussianLaw_resid_obs hXY G).fst
  -- parameter = gain * observation + independent residual
  have hYm : Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => linMap A p.1 + p.2 := by
    fun_prop
  have hRl : AEMeasurable (fun p => toLp 2 fun i => resid param (obs A) G i p)
      (modelMeasure m S R) := (hres.toLp_pi 2).aemeasurable
  have eY : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => linMap A p.1 + p.2) =
      fun p => toLp 2 fun j => obs A j p := by
    funext p; ext j; simp [linMap_apply, obs, param, noise]
  have hi : IndepFun (fun p => toLp 2 fun i => resid param (obs A) G i p)
      (fun p => linMap A p.1 + p.2) (modelMeasure m S R) := by
    rw [eY]
    exact (hg.indepFun hXY).comp (φ := toLp 2) (ψ := toLp 2) (by fun_prop) (by fun_prop)
  have hL := map_prodMk_add hYm.aemeasurable hRl (linMap G).continuous.measurable hi
  have eX : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
      (linMap A p.1 + p.2, linMap G (linMap A p.1 + p.2) +
        toLp 2 fun i => resid param (obs A) G i p)) = fun p => (linMap A p.1 + p.2, p.1) := by
    funext p
    refine Prod.ext rfl ?_
    ext i
    simp [linMap_apply, resid, obs, param, noise, mul_add, sum_add_distrib]
  rw [eX] at hL
  -- the joint law from the prior and the likelihood
  have hJ : (multivariateGaussian m S ⊗ₘ linearObservation A R).map Prod.swap =
      (modelMeasure m S R).map fun p => (linMap A p.1 + p.2, p.1) := by
    rw [linearObservation, compProd_shiftKernel, Measure.map_map measurable_swap (by fun_prop)]
    rfl
  have hM : linearObservation A R ∘ₘ multivariateGaussian m S =
      (modelMeasure m S R).map fun p => linMap A p.1 + p.2 := by
    rw [← Measure.snd_compProd, ← Measure.fst_map_swap, hJ, Measure.fst,
      Measure.map_map measurable_fst (by fun_prop)]
    rfl
  have key := ae_eq_posterior_of_compProd_eq (hM ▸ hL.symm.trans hJ.symm)
  filter_upwards [key] with y hy
  rw [← hy, shiftKernel_apply, map_toLp_eq_multivariateGaussian hres,
    multivariateGaussian_map_add, hg.covariance_resid hX2 hY2, covMat_param m hS,
    crossCov_param_obs m A hS]
  congr 1
  · ext i
    have hm : (modelMeasure m S R)[resid param (obs A) G i] = m i - linMap G (linMap A m) i := by
      rw [show resid param (obs A) G i = fun p => param i p - ∑ j, G i j * obs A j p from rfl,
        integral_sub ((hX2 i).integrable one_le_two) ((memLp_linear hY2 i).integrable one_le_two),
        integral_finsetSum _ fun j _ => ((hY2 j).integrable one_le_two).const_mul _, linMap_apply]
      simp only [integral_const_mul, integral_param, integral_obs]
    simp only [map_sub, PiLp.add_apply, PiLp.sub_apply, hm]
    ring
  · rw [transpose_mul, transpose_transpose, show Sᵀ = S from hS.isHermitian, Matrix.mul_assoc]

/-- **Positive definite noise**: the gain is `S Aᵀ (A S Aᵀ + R)⁻¹`. -/
theorem posterior_linearObservation_of_posDef (A : Matrix κ ι ℝ) (hS : S.PosSemidef)
    (hR : R.PosDef) :
    posterior (linearObservation A R) (multivariateGaussian m S)
      =ᵐ[linearObservation A R ∘ₘ multivariateGaussian m S]
      fun y => multivariateGaussian (m + linMap (S * Aᵀ * (A * S * Aᵀ + R)⁻¹) (y - linMap A m))
        (S - S * Aᵀ * (A * S * Aᵀ + R)⁻¹ * A * S) := by
  have h1 : (A * S * Aᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A
  have h2 : IsUnit (A * S * Aᵀ + R).det :=
    (isUnit_iff_isUnit_det _).mp (PosDef.posSemidef_add h1 hR).isUnit
  refine posterior_linearObservation m hS hR.posSemidef ?_
  rw [Matrix.mul_assoc, nonsing_inv_mul _ h2, Matrix.mul_one]

end Model

end BayesianStatistics.Gaussian
