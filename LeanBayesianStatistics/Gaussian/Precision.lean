/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from LeanSpatialStatistics/RandomField/Markov.lean.
-/
import LeanBayesianStatistics.Gaussian.Conditioning

/-!
# Conditional independence and zeros of the precision matrix

For a Gaussian vector `X` with positive definite covariance and precision matrix
`Q = Cov(X)⁻¹`:

* `condIndepFun_iff_precision_eq_zero`: for disjoint sets `A`, `B` of coordinates, `X_A` and
  `X_B` are conditionally independent given all the others iff `Q a b = 0` for all
  `a ∈ A`, `b ∈ B`.
* `condIndepFun_pair_iff_precision_eq_zero`: the pairwise Markov property of a Gaussian
  graphical model.
* `toBlocks₁₁_inv`, `toBlocks₁₂_inv_eq_zero_iff`: the facts on inverses of block matrices.
-/

namespace BayesianStatistics.Gaussian

open MeasureTheory ProbabilityTheory Matrix Finset General

/-! ## Blocks of the inverse -/

section Blocks

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The upper-left block of the inverse is the inverse of the Schur complement.** -/
theorem toBlocks₁₁_inv {M : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hM : IsUnit M) (hD : IsUnit M.toBlocks₂₂) :
    M⁻¹.toBlocks₁₁ = (M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁)⁻¹ := by
  have h1 : M * M⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hM)
  rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks (fromBlocks _ _ _ _)⁻¹, fromBlocks_multiply,
    ← fromBlocks_one, fromBlocks_inj] at h1
  simp only [fromBlocks_toBlocks] at h1
  obtain ⟨h11, -, h21, -⟩ := h1
  have h3 : M⁻¹.toBlocks₂₁ = -(M.toBlocks₂₂⁻¹ * (M.toBlocks₂₁ * M⁻¹.toBlocks₁₁)) := by
    have := congrArg (M.toBlocks₂₂⁻¹ * ·) h21
    simp only [Matrix.mul_add, ← Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hD), Matrix.one_mul, Matrix.mul_zero] at this
    rw [← Matrix.mul_assoc]
    exact eq_neg_of_add_eq_zero_right this
  symm
  refine inv_eq_right_inv ?_
  rw [h3] at h11
  rw [Matrix.sub_mul, ← h11, Matrix.mul_neg, sub_eq_add_neg]
  simp only [Matrix.mul_assoc]

theorem toBlocks₁₂_inv_eq_zero_of {S : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hS : IsUnit S) (hs : S.IsSymm)
    (h : S.toBlocks₁₂ = 0) : S⁻¹.toBlocks₁₂ = 0 := by
  have h21 : S.toBlocks₂₁ = 0 := by
    ext i j
    have := congrFun (congrFun h j) i
    simp only [toBlocks₁₂, toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply] at this ⊢
    rw [← this]; exact hs.apply _ _
  have e : S = fromBlocks S.toBlocks₁₁ 0 0 S.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks S, h, h21]
  have hu : IsUnit S.toBlocks₁₁ ∧ IsUnit S.toBlocks₂₂ := by
    rw [e] at hS; exact isUnit_fromBlocks_zero₂₁.mp hS
  rw [e, inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true hu.1 hu.2)]
  simp

/-- **A symmetric invertible matrix is block diagonal iff its inverse is.** -/
theorem toBlocks₁₂_inv_eq_zero_iff {S : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hS : IsUnit S)
    (hs : S.IsSymm) : S⁻¹.toBlocks₁₂ = 0 ↔ S.toBlocks₁₂ = 0 := by
  refine ⟨fun h => ?_, toBlocks₁₂_inv_eq_zero_of hS hs⟩
  have hd := (isUnit_iff_isUnit_det _).mp hS
  have := toBlocks₁₂_inv_eq_zero_of (S := S⁻¹) (isUnit_nonsing_inv_iff.mpr hS)
    (by rw [IsSymm, transpose_nonsing_inv, hs]) h
  rwa [nonsing_inv_nonsing_inv _ hd] at this

end Blocks

/-! ## Gaussian vectors -/

section Gaussian

variable {Ω α β κ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Fintype α] [Fintype β]
  [Fintype κ] [DecidableEq α] [DecidableEq β] [DecidableEq κ] {P : Measure Ω}

/-- Three-block form: units split as `(α ⊕ β) ⊕ κ`, conditioning on `κ`. -/
theorem condIndepFun_blocks_iff {X : (α ⊕ β) ⊕ κ → Ω → ℝ} (hXm : ∀ v, Measurable (X v))
    (hX : HasGaussianLaw (fun ω v => X v ω) P) (hS : (covMat X P).PosDef) :
    haveI := hX.isProbabilityMeasure
    (fun ω a => X (.inl (.inl a)) ω) ⟂ᵢ[fun ω k => X (.inr k) ω,
        measurable_pi_iff.mpr fun k => hXm (.inr k); P] (fun ω b => X (.inl (.inr b)) ω) ↔
      ∀ a b, (covMat X P)⁻¹ (.inl (.inl a)) (.inl (.inr b)) = 0 := by
  have := hX.isProbabilityMeasure
  let U : α ⊕ β → Ω → ℝ := fun i => X (.inl i)
  let Y : κ → Ω → ℝ := fun k => X (.inr k)
  have hUY : HasGaussianLaw (fun ω => (fun i => U i ω, fun k => Y k ω)) P := by
    let L : ((α ⊕ β) ⊕ κ → ℝ) →L[ℝ] (α ⊕ β → ℝ) × (κ → ℝ) :=
      (ContinuousLinearMap.pi fun i => .proj (.inl i)).prod
        (ContinuousLinearMap.pi fun k => .proj (.inr k))
    exact hX.map L
  have hU2 : ∀ i, MemLp (U i) 2 P := fun i => (hX.eval (.inl i)).memLp_two
  have hY2 : ∀ k, MemLp (Y k) 2 P := fun k => (hX.eval (.inr k)).memLp_two
  -- blocks of the covariance
  have hD : (covMat X P).toBlocks₂₂ = covMat Y P := rfl
  have hDpd : (covMat Y P).PosDef := by rw [← hD]; exact hS.submatrix Sum.inr_injective
  have hG : IsGain U Y P (gain U Y P) := isGain_gain ((isUnit_iff_isUnit_det _).mp hDpd.isUnit)
  set G := gain U Y P with hGdef
  set C : Matrix (α ⊕ β) (α ⊕ β) ℝ := covMat (resid U Y G) P with hC
  have hCs : C = (covMat X P).toBlocks₁₁ -
      (covMat X P).toBlocks₁₂ * (covMat X P).toBlocks₂₂⁻¹ * (covMat X P).toBlocks₂₁ := by
    rw [hC, hG.covariance_resid hU2 hY2, hGdef, gain]
    congr 2
    ext k i
    exact covariance_comm _ _
  have hinv : (covMat X P)⁻¹.toBlocks₁₁ = C⁻¹ := by
    rw [hCs]; exact toBlocks₁₁_inv hS.isUnit hDpd.isUnit
  have hCu : IsUnit C := by
    rw [← isUnit_nonsing_inv_iff, ← hinv]
    exact (hS.inv.submatrix Sum.inl_injective).isUnit
  have hCsymm : C.IsSymm := by ext i j; exact covariance_comm _ _
  -- residuals of the two groups
  let R₁ : Ω → α → ℝ := fun ω a => resid U Y G (.inl a) ω
  let R₂ : Ω → β → ℝ := fun ω b => resid U Y G (.inr b) ω
  have hRm : ∀ i, Measurable (resid U Y G i) := fun i =>
    (hXm _).sub (Finset.measurable_sum _ fun j _ => (hXm _).const_mul _)
  have hR₁ : Measurable R₁ := measurable_pi_iff.mpr fun a => hRm _
  have hR₂ : Measurable R₂ := measurable_pi_iff.mpr fun b => hRm _
  have hi : IndepFun (fun ω => (R₁ ω, R₂ ω)) (fun ω k => Y k ω) P :=
    (hG.indepFun hUY).comp (φ := fun r : α ⊕ β → ℝ => (fun a => r (.inl a), fun b => r (.inr b)))
      (ψ := id) (by fun_prop) measurable_id
  let g : (κ → ℝ) → α → ℝ := fun y a => ∑ k, G (.inl a) k * y k
  let h : (κ → ℝ) → β → ℝ := fun y b => ∑ k, G (.inr b) k * y k
  have key := condIndepFun_add_iff (P := P) (g := g) (h := h)
    (measurable_pi_iff.mpr fun k => hXm (.inr k)) hR₁ hR₂ (by fun_prop) (by fun_prop) hi
  have e1 : (fun ω => g (fun k => Y k ω) + R₁ ω) = fun ω a => X (.inl (.inl a)) ω := by
    funext ω a; simp [g, R₁, resid, U]
  have e2 : (fun ω => h (fun k => Y k ω) + R₂ ω) = fun ω b => X (.inl (.inr b)) ω := by
    funext ω b; simp [h, R₂, resid, U]
  rw [e1, e2] at key
  refine key.trans ?_
  -- independence of Gaussian residuals is a zero covariance block
  have hRG : HasGaussianLaw (fun ω => (R₁ ω, R₂ ω)) P := by
    let L : (α ⊕ β → ℝ) →L[ℝ] (α → ℝ) × (β → ℝ) :=
      (ContinuousLinearMap.pi fun a => .proj (.inl a)).prod
        (ContinuousLinearMap.pi fun b => .proj (.inr b))
    exact (hasGaussianLaw_resid_obs hUY G).fst.map L
  have hR2 : ∀ i, MemLp (resid U Y G i) 2 P := fun i => memLp_resid hU2 hY2 i
  have hcov : IndepFun R₁ R₂ P ↔ C.toBlocks₁₂ = 0 := by
    constructor
    · intro hind
      ext a b
      exact (hind.comp (measurable_pi_apply a) (measurable_pi_apply b)).covariance_eq_zero
        (hR2 _) (hR2 _)
    · intro h0
      exact hRG.indepFun_of_covariance_eval fun a b => congrFun (congrFun h0 a) b
  rw [hcov, ← toBlocks₁₂_inv_eq_zero_iff hCu hCsymm, ← hinv]
  constructor
  · intro h0 a b; exact congrFun (congrFun h0 a) b
  · intro h0; ext a b; exact h0 a b

end Gaussian

section Units

variable {Ω V : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Fintype V] [DecidableEq V]
  {P : Measure Ω} {X : V → Ω → ℝ}

open scoped Classical in
/-- **Conditional independence of two groups of units given all the others is
the vanishing of the corresponding block of the precision matrix.** -/
theorem condIndepFun_iff_precision_eq_zero (hXm : ∀ v, Measurable (X v))
    (hX : HasGaussianLaw (fun ω v => X v ω) P) (hS : (covMat X P).PosDef) {A B : Set V}
    (hAB : Disjoint A B) :
    haveI := hX.isProbabilityMeasure
    (fun ω (a : A) => X a ω) ⟂ᵢ[fun ω (k : ↥(A ∪ B)ᶜ) => X k ω,
        measurable_pi_iff.mpr fun k => hXm k; P] (fun ω (b : B) => X b ω) ↔
      ∀ a ∈ A, ∀ b ∈ B, (covMat X P)⁻¹ a b = 0 := by
  let e : (A ⊕ B) ⊕ ↥(A ∪ B)ᶜ ≃ V :=
    ((Equiv.Set.union hAB).symm.sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (A ∪ B))
  have ea : ∀ a : A, e (.inl (.inl a)) = a := fun a => rfl
  have eb : ∀ b : B, e (.inl (.inr b)) = b := fun b => rfl
  have ek : ∀ k : ↥(A ∪ B)ᶜ, e (.inr k) = k := fun k => rfl
  have hX' : HasGaussianLaw (fun ω v => X (e v) ω) P :=
    hX.map (ContinuousLinearMap.pi fun v => .proj (e v))
  have hcov : covMat (fun v => X (e v)) P = (covMat X P).submatrix e e := rfl
  have h := condIndepFun_blocks_iff (X := fun v => X (e v)) (fun v => hXm _) hX'
    (by rw [hcov]; exact hS.submatrix e.injective)
  rw [hcov, inv_submatrix_equiv] at h
  refine h.trans ?_
  simp only [submatrix_apply, ea, eb]
  exact ⟨fun h a ha b hb => h ⟨a, ha⟩ ⟨b, hb⟩, fun h a b => h a a.2 b b.2⟩

open scoped Classical in
/-- **Pairwise Markov property of a Gaussian Markov random field**: two units
are conditionally independent given all the others iff the precision matrix has
a zero there. -/
theorem condIndepFun_pair_iff_precision_eq_zero (hXm : ∀ v, Measurable (X v))
    (hX : HasGaussianLaw (fun ω v => X v ω) P) (hS : (covMat X P).PosDef) {a b : V} (hab : a ≠ b) :
    haveI := hX.isProbabilityMeasure
    X a ⟂ᵢ[fun ω (k : ↥({a} ∪ {b} : Set V)ᶜ) => X k ω,
        measurable_pi_iff.mpr fun k => hXm k; P] X b ↔ (covMat X P)⁻¹ a b = 0 := by
  have := hX.isProbabilityMeasure
  have h := condIndepFun_iff_precision_eq_zero hXm hX hS (A := {a}) (B := {b}) (by simpa using hab)
  simp only [Set.mem_singleton_iff, forall_eq] at h
  rw [← h]
  constructor
  · intro hi
    have h1 : Measurable (fun (x : ℝ) (_ : ({a} : Set V)) => x) := by fun_prop
    have h2 : Measurable (fun (x : ℝ) (_ : ({b} : Set V)) => x) := by fun_prop
    convert hi.comp h1 h2 using 1
    · funext ω i; rw [Set.mem_singleton_iff.mp i.2]; rfl
    · funext ω i; rw [Set.mem_singleton_iff.mp i.2]; rfl
  · intro hi
    exact hi.comp (measurable_pi_apply (⟨a, rfl⟩ : ({a} : Set V)))
      (measurable_pi_apply (⟨b, rfl⟩ : ({b} : Set V)))

end Units

end BayesianStatistics.Gaussian
