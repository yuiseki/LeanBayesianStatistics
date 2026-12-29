/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from LeanSpatialStatistics/RandomField/Conditional.lean, ConditionalLaw.lean and
Kriging/Projection.lean.
-/
import Mathlib

/-!
# Covariance matrices of random vectors

`covMat X P` is the covariance matrix of a finite family `X` of real random variables and
`crossCov X Y P` the matrix of covariances between two families.

* `covMat_posSemidef`: a covariance matrix is positive semidefinite.
* `exists_normalEquations`: the system `Cov(Y) w = Cov(Y, T)` always has a solution, also
  for a singular `Cov(Y)`, by orthogonal projection in `L²`.
* `map_toLp_eq_multivariateGaussian`: a Gaussian vector has the law `N(E X, Cov X)`, also
  for a singular covariance.
-/

namespace BayesianStatistics.Gaussian

open MeasureTheory ProbabilityTheory Matrix Finset WithLp
open scoped RealInnerProductSpace

section Second

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

/-- The covariance matrix of a family of random variables. -/
noncomputable def covMat (X : ι → Ω → ℝ) (P : Measure Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i l => cov[X i, X l; P]

/-- The covariances between two families of random variables. -/
noncomputable def crossCov (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) (P : Measure Ω) : Matrix ι κ ℝ :=
  Matrix.of fun i j => cov[X i, Y j; P]

variable {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ} {P : Measure Ω}

theorem covMat_symm : (covMat X P)ᵀ = covMat X P := by
  ext j k; simp [covMat, covariance_comm]

theorem crossCov_transpose : (crossCov X Y P)ᵀ = crossCov Y X P := by
  ext j k; simp [crossCov, covariance_comm]

/-- **Covariance matrices are positive semidefinite.** -/
theorem covMat_posSemidef [Fintype ι] [IsFiniteMeasure P] (hX : ∀ i, MemLp (X i) 2 P) :
    (covMat X P).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [covMat, covariance_comm], fun a => ?_⟩
  have h2 : ∀ i, MemLp (fun ω => a i * X i ω) 2 P := fun i => (hX i).const_mul _
  have h := variance_nonneg (fun ω => ∑ i, a i * X i ω) P
  rw [← covariance_self (memLp_finsetSum univ fun i _ => h2 i).aestronglyMeasurable.aemeasurable,
    covariance_fun_sum_fun_sum h2 h2] at h
  simp only [covariance_const_mul_left, covariance_const_mul_right] at h
  simp only [star_trivial, dotProduct, mulVec, covMat, Matrix.of_apply, mul_sum]
  exact h.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

/-- **The normal equations of linear prediction always have a solution**, for a singular
covariance matrix as well. -/
theorem exists_normalEquations [Fintype κ] [IsProbabilityMeasure P]
    (hY : ∀ j, MemLp (Y j) 2 P) {T : Ω → ℝ} (hT : MemLp T 2 P) :
    ∃ w : κ → ℝ, covMat Y P *ᵥ w = fun j => cov[Y j, T; P] := by
  have hc : ∀ {Z : Ω → ℝ}, MemLp Z 2 P → MemLp (fun ω => Z ω - P[Z]) 2 P := fun h =>
    h.sub (memLp_const _)
  have key : ∀ {Z W : Ω → ℝ} (hZ : MemLp Z 2 P) (hW : MemLp W 2 P),
      ⟪(hc hZ).toLp _, (hc hW).toLp _⟫ = cov[Z, W; P] := by
    intro Z W hZ hW
    rw [L2.inner_def, covariance]
    refine integral_congr_ae ?_
    filter_upwards [(hc hZ).coeFn_toLp, (hc hW).coeFn_toLp] with ω h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  let e : κ → Lp ℝ 2 P := fun j => (hc (hY j)).toLp _
  let V : Submodule ℝ (Lp ℝ 2 P) := Submodule.span ℝ (Set.range e)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (V.starProjection_apply_mem ((hc hT).toLp _))
  refine ⟨w, funext fun j => ?_⟩
  have h0 := Submodule.starProjection_inner_eq_zero (K := V) ((hc hT).toLp _) (e j)
    (Submodule.subset_span ⟨j, rfl⟩)
  rw [← hw, real_inner_comm, inner_sub_right, inner_sum] at h0
  have h1 : ⟪e j, (hc hT).toLp _⟫ = cov[Y j, T; P] := key (hY j) hT
  have h2 : ∀ i, ⟪e j, e i⟫ = cov[Y j, Y i; P] := fun i => key (hY j) (hY i)
  simp only [inner_smul_right, h1, h2] at h0
  simp only [mulVec, dotProduct, covMat, Matrix.of_apply]
  rw [sub_eq_zero.mp h0]
  exact sum_congr rfl fun i _ => mul_comm _ _

end Second

/-! ## Gaussian vectors are determined by means and covariances -/

section Law

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : Measure Ω}

theorem multivariateGaussian_map_add (c m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    (multivariateGaussian m S).map (fun x => c + x) = multivariateGaussian (c + m) S := by
  rw [multivariateGaussian, multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [add_assoc]

/-- **A Gaussian vector has the law `N(E X, Cov X)`.** The covariance may be
singular. -/
theorem map_toLp_eq_multivariateGaussian {X : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i => X i ω) P) :
    P.map (fun ω => toLp 2 (fun i => X i ω)) =
      multivariateGaussian (toLp 2 fun i => P[X i]) (covMat X P) := by
  have := hX.isProbabilityMeasure
  have h2 := hX.toLp_pi 2
  have hG : IsGaussian (P.map (fun ω => toLp 2 (fun i => X i ω))) := h2.isGaussian_map
  have hS : (covMat X P).PosSemidef :=
     covMat_posSemidef fun i => (hX.eval i).memLp_two
  have hm := h2.aemeasurable
  refine IsGaussian.ext ?_ ?_
  · rw [integral_map hm (by fun_prop)]
    simp only [id_eq, integral_id_multivariateGaussian]
    ext i
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm h2.integrable).symm
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_multivariateGaussian hS, covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map (by fun_prop) (by fun_prop) hm]
    have e : ∀ i : ι, (fun u => ⟪(EuclideanSpace.basisFun ι ℝ).toBasis i, u⟫) ∘
        (fun ω => toLp 2 (fun i => X i ω)) = X i := fun i => by
      funext ω; simp [PiLp.inner_apply]
    rw [e, e]
    simp [covMat]

end Law

end BayesianStatistics.Gaussian
