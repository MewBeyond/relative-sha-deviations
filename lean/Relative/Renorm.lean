import Relative.WindowTheorem

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem compact_tilts {A : Set (ι → ℝ)} (hc : IsCompact A) :
    ∃ F : ℝ, 1 ≤ F ∧ ∀ t ∈ A, l1 t ≤ F := by
  have h : Continuous (fun t : ι → ℝ => l1 t) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).abs
  obtain ⟨M,hm⟩ := hc.bddAbove_image h.continuousOn
  exact ⟨max 1 M,le_max_left _ _,fun t ht => (hm ⟨t,ht,rfl⟩).trans (le_max_right _ _)⟩

theorem window_time (B : κ → ι → ℝ) (a : κ → ℝ) (t y : ι → ℝ)
    {T : ℝ} (ht : 0 < T) :
    windowRate B a t y (√T) =
      T ^ (-(1/2:ℝ) * (dimension B : ℝ)) * exp (lap B a t - pair t y) := by
  rw [neg_mul,Real.rpow_neg ht.le,Real.rpow_mul_natCast ht.le,← Real.sqrt_eq_rpow,
      windowRate,div_eq_inv_mul]

/-- Transfer to any fixed norm through a linear change of model. -/
theorem equivalent_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : (ι → ℝ) ≃ₗ[ℝ] V) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x y, dist (e x) (e y) ≤ A * dist x y ∧
      dist x y ≤ A * dist (e x) (e y) := by
  let u := e.toContinuousLinearEquiv
  let a := ‖u.toContinuousLinearMap‖
  let b := ‖u.symm.toContinuousLinearMap‖
  refine ⟨max 1 (max a b),le_max_left _ _,fun x y => ?_⟩
  have ha : a ≤ max 1 (max a b) := (le_max_left _ _).trans (le_max_right _ _)
  have hb : b ≤ max 1 (max a b) := (le_max_right _ _).trans (le_max_right _ _)
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  refine ⟨(u.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)),?_⟩
  have hr : ‖u.symm (u (x-y))‖ ≤ b * ‖u (x-y)‖ := u.symm.toContinuousLinearMap.le_opNorm _
  rw [u.symm_apply_apply] at hr
  exact hr.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

end Relative
