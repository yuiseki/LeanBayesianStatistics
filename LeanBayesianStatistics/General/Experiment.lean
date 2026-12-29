/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from LeanStateEstimation/Identifiability.lean and its Goal.lean.
-/
import Mathlib

/-!
# Statistical experiments and identifiability

An experiment is a Markov kernel `O` from states (parameters) to observations.

* `Determines`, `Recoverable`: for a deterministic observation, a target is recoverable
  iff it is constant on the fibres of the observation (`recoverable_iff_determines`).
* `ObsEquiv`, `Distinguishes`: equality of observation laws, and identifiability.
  Stochastic postprocessing cannot separate states with equal laws
  (`obsEquiv_postprocess`); exact reconstruction needs identifiability
  (`distinguishes_of_exact_decoder`).
* `bayesRisk_eq_of_mutual_postprocess`: experiments that can be simulated from one
  another have the same optimal Bayes risk for every prior and loss.  This is one
  direction of Blackwell's theorem; the converse is not proved here.
-/

open MeasureTheory ProbabilityTheory Filter MeasurableSpace
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace BayesianStatistics.General

/-- The observation `h` determines the target `g`: equal observations, equal targets. -/
def Determines {X Y Z : Type*} (h : X → Y) (g : X → Z) : Prop :=
  ∀ x x', h x = h x' → g x = g x'

/-- The target `g` can be computed from the observation `h`. -/
def Recoverable {X Y Z : Type*} (h : X → Y) (g : X → Z) : Prop :=
  ∃ d : Y → Z, ∀ x, d (h x) = g x

/-- Pointwise observational equivalence of statistical experiments. -/
def ObsEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (O : Kernel X Y) (x x' : X) : Prop := O x = O x'

/-- Different states have different observation laws: the experiment is identifiable. -/
def Distinguishes {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (O : Kernel X Y) : Prop := Function.Injective (fun x => O x)

/-- A target is recoverable iff constant on observation fibers. The decoder
need not be measurable; this is the purely set-theoretic theorem. -/
theorem recoverable_iff_determines {X Y Z : Type*} [Nonempty Z]
    (h : X → Y) (g : X → Z) : Recoverable h g ↔ Determines h g := by
  constructor
  · rintro ⟨d, hd⟩ x x' hxx
    rw [← hd x, ← hd x', hxx]
  · intro hdet
    classical
    refine ⟨fun y => if hy : ∃ x, h x = y then g hy.choose else Classical.arbitrary Z,
      fun x => ?_⟩
    have hex : ∃ x', h x' = h x := ⟨x, rfl⟩
    dsimp only
    split_ifs
    exact hdet _ _ hex.choose_spec

/-- Exact state recovery is equivalent to injectivity (with a total decoder). -/
theorem state_recoverable_iff_injective {X Y : Type*} [Nonempty X]
    (h : X → Y) : Recoverable h id ↔ Function.Injective h := by
  exact (recoverable_iff_determines h id).trans
    ⟨fun hd x x' e => hd x x' e, fun hi x x' e => hi e⟩

/-- Coarsening cannot make an unrecoverable target recoverable. -/
theorem determines_of_coarsen {X Y Z W : Type*} (h : X → Y) (c : Y → W)
    (g : X → Z) (hc : Determines (c ∘ h) g) : Determines h g := by
  intro x x' e
  exact hc x x' (congrArg c e)

/-- Equal observation laws stay equal under every stochastic postprocessing. -/
theorem obsEquiv_postprocess {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (O : Kernel X Y) (D : Kernel Y Z) {x x' : X}
    (h : ObsEquiv O x x') : ObsEquiv (D ∘ₖ O) x x' := by
  unfold ObsEquiv at h ⊢
  rw [Kernel.comp_apply, Kernel.comp_apply, h]

/-- Exact stochastic reconstruction of a state forces identifiable observation laws. -/
theorem distinguishes_of_exact_decoder {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    (O : Kernel X Y) (D : Kernel Y X)
    (h : D ∘ₖ O = Kernel.id) : Distinguishes O := by
  intro x x' hxx
  have h1 : ObsEquiv (D ∘ₖ O) x x' := obsEquiv_postprocess O D hxx
  unfold ObsEquiv at h1
  rw [h, Kernel.id_apply, Kernel.id_apply] at h1
  have h2 := congrArg (fun m : Measure X => m {x}) h1
  by_contra hne
  have hne' : x' ∉ ({x} : Set X) := fun hmem => hne (Set.mem_singleton_iff.mp hmem).symm
  simp [hne'] at h2

/-- Two experiments that are stochastic postprocessings of one another have
identical optimal Bayes risk for every prior and loss (Blackwell equivalence,
one direction only; no converse is asserted). -/
theorem bayesRisk_eq_of_mutual_postprocess {X Y Z A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace A]
    (O : Kernel X Y) (P : Kernel X Z) (D : Kernel Y Z) (E : Kernel Z Y)
    [IsMarkovKernel D] [IsMarkovKernel E]
    (hP : P = D ∘ₖ O) (hO : O = E ∘ₖ P)
    (loss : X → A → ℝ≥0∞) (μ : Measure X) :
    bayesRisk loss O μ = bayesRisk loss P μ := by
  refine le_antisymm ?_ ?_
  · calc bayesRisk loss O μ ≤ bayesRisk loss (D ∘ₖ O) μ :=
          bayesRisk_le_bayesRisk_comp loss O μ D
      _ = bayesRisk loss P μ := by rw [← hP]
  · calc bayesRisk loss P μ ≤ bayesRisk loss (E ∘ₖ P) μ :=
          bayesRisk_le_bayesRisk_comp loss P μ E
      _ = bayesRisk loss O μ := by rw [← hO]

/-- Observing only the first coordinate recovers it, but not the other one. -/
theorem product_observation :
    Recoverable (Prod.fst : ℝ × ℝ → ℝ) Prod.fst ∧
    ¬ Determines (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) := by
  refine ⟨⟨id, fun x => rfl⟩, fun h => ?_⟩
  have := h (0, 0) (0, 1) rfl
  simp at this

/-- Adding the missing observation makes the full state recoverable. -/
theorem product_full_observation :
    Recoverable (fun x : ℝ × ℝ => (x.1, x.2)) id :=
  ⟨id, fun _ => rfl⟩

end BayesianStatistics.General
