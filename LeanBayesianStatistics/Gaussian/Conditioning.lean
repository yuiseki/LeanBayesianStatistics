/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from LeanSpatialStatistics/RandomField/Conditional.lean and ConditionalLaw.lean.
-/
import LeanBayesianStatistics.Gaussian.Covariance
import LeanBayesianStatistics.General.Translation

/-!
# Conditioning a Gaussian vector on another

`X` is to be inferred from the observed `Y`.  A *gain* is any matrix `G` with
`G Σyy = Σxy` (`IsGain`).  Every statement is for an arbitrary gain, so no covariance matrix
has to be invertible; `isGain_gain` specializes to `G = Σxy Σyy⁻¹`.

For square integrable variables, Gaussian or not:

* `exists_isGain`: a gain always exists.
* `IsGain.covariance_resid_obs`, `IsGain.covariance_resid`: the residual `X − G Y` is
  uncorrelated with `Y` and has covariance `Σxx − G Σyx`, the Schur complement.

For jointly Gaussian `(X, Y)`:

* `IsGain.indepFun`: the residual is independent of `Y`.
* `IsGain.condExp_eq`: `E[X | Y] = E X + G (Y − E Y)`.
* `IsGain.condDistrib_eq`: the whole conditional law is `N(E X + G (y − E Y), Σxx − G Σyx)`;
  its covariance does not depend on the data.
* `IsGain.condDistrib_eval_eq`: the law of one coordinate, which is the predictive
  distribution of Gaussian process regression.
-/

namespace BayesianStatistics.Gaussian

open MeasureTheory ProbabilityTheory Matrix Finset WithLp General
open scoped RealInnerProductSpace

/-! ## Gains -/

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
  {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ} {P : Measure Ω} {G : Matrix ι κ ℝ}

/-- The gain `Σxy Σyy⁻¹`, meaningful for an invertible `Σyy`. -/
noncomputable def gain [DecidableEq κ] (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) (P : Measure Ω) :
    Matrix ι κ ℝ := crossCov X Y P * (covMat Y P)⁻¹

/-- `G` is a gain for predicting `X` from `Y`: `G Σyy = Σxy`. -/
def IsGain (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) (P : Measure Ω) (G : Matrix ι κ ℝ) : Prop :=
  G * covMat Y P = crossCov X Y P

/-- The residual `X − G Y`. -/
noncomputable def resid (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) (G : Matrix ι κ ℝ) (i : ι) (ω : Ω) : ℝ :=
  X i ω - ∑ j, G i j * Y j ω

omit [Fintype ι] in
/-- `Σxy Σyy⁻¹` is a gain when `Σyy` is invertible. -/
theorem isGain_gain [DecidableEq κ] (hS : IsUnit (covMat Y P).det) : IsGain X Y P (gain X Y P) := by
  rw [IsGain, gain, Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.mul_one]

omit [Fintype ι] in
/-- **A gain always exists**, also for a singular `Σyy`. -/
theorem exists_isGain [IsProbabilityMeasure P] (hX : ∀ i, MemLp (X i) 2 P)
    (hY : ∀ j, MemLp (Y j) 2 P) : ∃ G : Matrix ι κ ℝ, IsGain X Y P G := by
  choose G hG using fun i => exists_normalEquations hY (hX i)
  refine ⟨Matrix.of G, ?_⟩
  ext i k
  have h := congrFun (hG i) k
  simp only [mulVec, dotProduct, covMat, Matrix.of_apply] at h
  simp only [Matrix.mul_apply, covMat, crossCov, Matrix.of_apply]
  rw [covariance_comm (X i), ← h]
  exact sum_congr rfl fun j _ => by rw [covariance_comm, mul_comm]

omit [Fintype ι] in
theorem memLp_linear (hY : ∀ j, MemLp (Y j) 2 P) (i : ι) :
    MemLp (fun ω => ∑ j, G i j * Y j ω) 2 P :=
  memLp_finsetSum univ fun j _ => (hY j).const_mul _

omit [Fintype ι] in
theorem memLp_resid (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ j, MemLp (Y j) 2 P) (i : ι) :
    MemLp (resid X Y G i) 2 P := (hX i).sub (memLp_linear hY i)

omit [Fintype ι] in
theorem covariance_linear_left [IsFiniteMeasure P] (hY : ∀ j, MemLp (Y j) 2 P) {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) (i : ι) :
    cov[fun ω => ∑ j, G i j * Y j ω, Z; P] = ∑ j, G i j * cov[Y j, Z; P] := by
  rw [covariance_fun_sum_left (fun j => (hY j).const_mul _) hZ]
  exact sum_congr rfl fun j _ => covariance_const_mul_left _

omit [Fintype ι] in
/-- The residual of a gain is uncorrelated with the observations. -/
theorem IsGain.covariance_resid_obs [IsFiniteMeasure P] (hG : IsGain X Y P G)
    (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ j, MemLp (Y j) 2 P) (i : ι) (k : κ) :
    cov[resid X Y G i, Y k; P] = 0 := by
  have h := congrFun (congrFun hG i) k
  simp only [Matrix.mul_apply, covMat, crossCov, Matrix.of_apply] at h
  rw [show resid X Y G i = fun ω => X i ω - ∑ j, G i j * Y j ω from rfl,
    covariance_fun_sub_left (hX i) (memLp_linear hY i) (hY k), covariance_linear_left hY (hY k), h,
    sub_self]

omit [Fintype ι] in
/-- **The residual covariance** `Σxx − G Σyx`. -/
theorem IsGain.covariance_resid [IsFiniteMeasure P] (hG : IsGain X Y P G)
    (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ j, MemLp (Y j) 2 P) :
    covMat (resid X Y G) P = covMat X P - G * (crossCov X Y P)ᵀ := by
  ext i l
  simp only [covMat, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, transpose_apply, crossCov]
  have h0 : cov[resid X Y G i, resid X Y G l; P] = cov[resid X Y G i, X l; P] := by
    rw [show resid X Y G l = fun ω => X l ω - ∑ j, G l j * Y j ω from rfl,
      covariance_fun_sub_right (memLp_resid hX hY i) (hX l) (memLp_linear hY l),
      covariance_comm _ (fun ω => ∑ j, G l j * Y j ω),
      covariance_linear_left hY (memLp_resid hX hY i)]
    simp only [covariance_comm (Y _), hG.covariance_resid_obs hX hY, mul_zero, sum_const_zero,
      sub_zero]
  rw [h0, show resid X Y G i = fun ω => X i ω - ∑ j, G i j * Y j ω from rfl,
    covariance_fun_sub_left (hX i) (memLp_linear hY i) (hX l), covariance_linear_left hY (hX l)]
  simp only [covariance_comm (Y _)]

/-- The posterior covariance `Σxx − G Σyx` is positive semidefinite. -/
theorem IsGain.posterior_cov_posSemidef [IsFiniteMeasure P] (hG : IsGain X Y P G)
    (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ j, MemLp (Y j) 2 P) :
    (covMat X P - G * (crossCov X Y P)ᵀ).PosSemidef := by
  rw [← hG.covariance_resid hX hY]
  exact covMat_posSemidef fun i => memLp_resid hX hY i

/-- **Schur complement from the block matrix alone.** -/
theorem schur_of_block [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {D : Matrix κ κ ℝ}
    (hD : D.PosDef) (h : (fromBlocks A B Bᵀ D).PosSemidef) : (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  have := hD.isUnit.invertible
  have := (PosDef.fromBlocks₂₂ A B hD).mp (by simpa [conjTranspose_eq_transpose_of_trivial] using h)
  simpa [conjTranspose_eq_transpose_of_trivial] using this

/-! ## Jointly Gaussian vectors -/

/-- The residual and the observations are jointly Gaussian. -/
theorem hasGaussianLaw_resid_obs
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P) (G : Matrix ι κ ℝ) :
    HasGaussianLaw (fun ω => (fun i => resid X Y G i ω, fun j => Y j ω)) P := by
  let L : (ι → ℝ) × (κ → ℝ) →L[ℝ] (ι → ℝ) × (κ → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _ - (LinearMap.toContinuousLinearMap
      (Matrix.mulVecLin G)).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)
  have h := hXY.map L
  convert h using 1
  funext ω
  ext i
  · simp [L, resid, mulVec, dotProduct]
  · simp [L]

/-- **The residual of a gain is independent of the observations.** -/
theorem IsGain.indepFun (hG : IsGain X Y P G)
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P) :
    IndepFun (fun ω i => resid X Y G i ω) (fun ω j => Y j ω) P := by
  have := hXY.isProbabilityMeasure
  exact (hasGaussianLaw_resid_obs hXY G).indepFun_of_covariance_eval fun i j =>
    hG.covariance_resid_obs (fun i => (hXY.fst.eval i).memLp_two)
      (fun j => (hXY.snd.eval j).memLp_two) i j

/-- The conditional mean `E X + G (y − E Y)`. -/
noncomputable def condMean (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) (P : Measure Ω) (G : Matrix ι κ ℝ)
    (y : κ → ℝ) : EuclideanSpace ℝ ι :=
  toLp 2 fun i => P[X i] + ∑ j, G i j * (y j - P[Y j])

/-- **Conditional expectation of a Gaussian vector given another**: the
linear predictor, for every gain `G`. -/
theorem IsGain.condExp_eq (hG : IsGain X Y P G)
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P)
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (i : ι) :
    P[X i | MeasurableSpace.comap (fun ω j => Y j ω) inferInstance] =ᵐ[P]
      fun ω => P[X i] + ∑ j, G i j * (Y j ω - P[Y j]) := by
  have := hXY.isProbabilityMeasure
  have hXi : ∀ i, Integrable (X i) P := fun i => (hXY.fst.eval i).integrable
  have hYj : ∀ j, Integrable (Y j) P := fun j => (hXY.snd.eval j).integrable
  have hYvec : Measurable (fun ω j => Y j ω) := measurable_pi_iff.mpr hYm
  have hRm : ∀ i, Measurable (resid X Y G i) := fun i =>
    (hXm i).sub (Finset.measurable_sum _ fun j _ => (hYm j).const_mul _)
  have hRvec : Measurable (fun ω i => resid X Y G i ω) := measurable_pi_iff.mpr hRm
  have hle₂ : (MeasurableSpace.comap (fun ω j => Y j ω) inferInstance) ≤ ‹MeasurableSpace Ω› := hYvec.comap_le
  have hle₁ : MeasurableSpace.comap (fun ω i => resid X Y G i ω) inferInstance ≤
      ‹MeasurableSpace Ω› := hRvec.comap_le
  -- the residual part
  have hind : Indep (MeasurableSpace.comap (fun ω i => resid X Y G i ω) inferInstance) (MeasurableSpace.comap (fun ω j => Y j ω) inferInstance) P :=
    hG.indepFun hXY
  have hR : P[resid X Y G i | (MeasurableSpace.comap (fun ω j => Y j ω) inferInstance)] =ᵐ[P] fun _ => P[resid X Y G i] :=
    condExp_indep_eq hle₁ hle₂ (by
      have hm : @Measurable Ω ℝ (MeasurableSpace.comap (fun ω i => resid X Y G i ω) inferInstance) _
          ((fun v : ι → ℝ => v i) ∘ (fun ω i => resid X Y G i ω)) :=
        (measurable_pi_apply i).comp (comap_measurable _)
      exact hm.stronglyMeasurable) hind
  -- the observed part
  have hGm : StronglyMeasurable[(MeasurableSpace.comap (fun ω j => Y j ω) inferInstance)] (fun ω => ∑ j, G i j * Y j ω) := by
    refine Measurable.stronglyMeasurable ?_
    refine Finset.measurable_sum _ fun j _ => Measurable.const_mul ?_ _
    have hm : @Measurable Ω ℝ (MeasurableSpace.comap (fun ω j => Y j ω) inferInstance) _
        ((fun v : κ → ℝ => v j) ∘ (fun ω j => Y j ω)) :=
      (measurable_pi_apply j).comp (comap_measurable _)
    exact hm
  have hGi : Integrable (fun ω => ∑ j, G i j * Y j ω) P :=
    integrable_finsetSum _ fun j _ => (hYj j).const_mul _
  have hGc : P[fun ω => ∑ j, G i j * Y j ω | (MeasurableSpace.comap (fun ω j => Y j ω) inferInstance)] = fun ω => ∑ j, G i j * Y j ω :=
    condExp_of_stronglyMeasurable hle₂ hGm hGi
  have hsplit : X i = fun ω => resid X Y G i ω + ∑ j, G i j * Y j ω := by
    funext ω; simp [resid]
  have hRi : Integrable (resid X Y G i) P := (hXi i).sub hGi
  have hmean : P[resid X Y G i] = P[X i] - ∑ j, G i j * P[Y j] := by
    rw [show resid X Y G i = fun ω => X i ω - ∑ j, G i j * Y j ω from rfl,
      integral_sub (hXi i) hGi, integral_finsetSum _ fun j _ => (hYj j).const_mul _]
    simp [integral_const_mul]
  rw [hsplit]
  refine (condExp_add hRi hGi (MeasurableSpace.comap (fun ω j => Y j ω) inferInstance)).trans ?_
  rw [hGc]
  filter_upwards [hR] with ω hω
  simp only [Pi.add_apply] at hω ⊢
  rw [hω, hmean]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← hsplit]
  ring

variable [DecidableEq ι]

/-- **The conditional law of a Gaussian vector given another**: for almost every
`y`, the regular conditional distribution of `X` given `Y = y` is
`N(E X + G (y − E Y), Σxx − G Σyx)`, for every gain `G`. No invertibility of
`Σyy` is assumed. -/
theorem IsGain.condDistrib_eq (hG : IsGain X Y P G)
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P) :
    haveI := hXY.isProbabilityMeasure
    condDistrib (fun ω => toLp 2 (fun i => X i ω)) (fun ω j => Y j ω) P =ᵐ[P.map (fun ω j => Y j ω)]
      fun y => multivariateGaussian (condMean X Y P G y) (covMat X P - G * (crossCov X Y P)ᵀ) := by
  have := hXY.isProbabilityMeasure
  have hX2 : ∀ i, MemLp (X i) 2 P := fun i => (hXY.fst.eval i).memLp_two
  have hY2 : ∀ j, MemLp (Y j) 2 P := fun j => (hXY.snd.eval j).memLp_two
  have hR := (hasGaussianLaw_resid_obs hXY G).fst
  let g : (κ → ℝ) → EuclideanSpace ℝ ι := fun y => toLp 2 fun i => ∑ j, G i j * y j
  have hg : Measurable g := by fun_prop
  have hi : IndepFun (fun ω => toLp 2 (fun i => resid X Y G i ω)) (fun ω j => Y j ω) P :=
    (hG.indepFun hXY).comp (φ := toLp 2) (ψ := id) (by fun_prop) measurable_id
  have h := condDistrib_add_eq hXY.snd.aemeasurable (hR.toLp_pi 2).aemeasurable hg hi
  have e : (fun ω => g (fun j => Y j ω) + toLp 2 (fun i => resid X Y G i ω)) =
      fun ω => toLp 2 (fun i => X i ω) := by
    funext ω; ext i; simp [g, resid]
  rw [e] at h
  filter_upwards [h] with y hy
  rw [hy, map_toLp_eq_multivariateGaussian hR, multivariateGaussian_map_add,
    hG.covariance_resid hX2 hY2]
  congr 1
  ext i
  have hm : P[resid X Y G i] = P[X i] - ∑ j, G i j * P[Y j] := by
    rw [show resid X Y G i = fun ω => X i ω - ∑ j, G i j * Y j ω from rfl,
      integral_sub ((hX2 i).integrable one_le_two) ((memLp_linear hY2 i).integrable one_le_two),
      integral_finsetSum _ fun j _ => ((hY2 j).integrable one_le_two).const_mul _]
    simp [integral_const_mul]
  simp only [g, condMean, PiLp.add_apply, hm, mul_sub, sum_sub_distrib]
  ring

/-- **Invertible case**: `X | Y = y ~ N(E X + Σxy Σyy⁻¹ (y − E Y), Σxx − Σxy Σyy⁻¹ Σyx)`. -/
theorem condDistrib_eq_gaussian [DecidableEq κ]
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P)
    (hS : IsUnit (covMat Y P).det) :
    haveI := hXY.isProbabilityMeasure
    condDistrib (fun ω => toLp 2 (fun i => X i ω)) (fun ω j => Y j ω) P =ᵐ[P.map (fun ω j => Y j ω)]
      fun y => multivariateGaussian (condMean X Y P (gain X Y P) y)
        (covMat X P - crossCov X Y P * (covMat Y P)⁻¹ * (crossCov X Y P)ᵀ) :=
  (isGain_gain hS).condDistrib_eq hXY

/-- **The predictive distribution of one coordinate** (Gaussian process
regression): a real Gaussian whose variance does not depend on the data. -/
theorem IsGain.condDistrib_eval_eq (hG : IsGain X Y P G)
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P) (i : ι) :
    haveI := hXY.isProbabilityMeasure
    condDistrib (X i) (fun ω j => Y j ω) P =ᵐ[P.map (fun ω j => Y j ω)]
      fun y => gaussianReal (P[X i] + ∑ j, G i j * (y j - P[Y j]))
        ((covMat X P - G * (crossCov X Y P)ᵀ) i i).toNNReal := by
  have := hXY.isProbabilityMeasure
  have hX2 : ∀ i, MemLp (X i) 2 P := fun i => (hXY.fst.eval i).memLp_two
  have hY2 : ∀ j, MemLp (Y j) 2 P := fun j => (hXY.snd.eval j).memLp_two
  have hPSD : (covMat X P - G * (crossCov X Y P)ᵀ).PosSemidef := by
    exact hG.posterior_cov_posSemidef hX2 hY2
  have hev : Measurable (fun x : EuclideanSpace ℝ ι => x i) := by fun_prop
  have h1 := condDistrib_comp (μ := P) hXY.snd.aemeasurable (hXY.fst.toLp_pi 2).aemeasurable hev
  filter_upwards [h1, hG.condDistrib_eq hXY] with y hy hy2
  have e : (fun x : EuclideanSpace ℝ ι => x i) ∘ (fun ω => toLp 2 (fun i => X i ω)) = X i := rfl
  rw [e] at hy
  rw [hy, Kernel.map_apply _ hev, hy2, (measurePreserving_eval_multivariateGaussian hPSD).map_eq]
  rfl

end BayesianStatistics.Gaussian
