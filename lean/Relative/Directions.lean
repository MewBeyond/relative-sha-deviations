import Relative.Vectors

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {ι : Type*} [Fintype ι]

def axis (i : ι) : ι → ℝ := fun j => if j = i then 1 else 0

def dirs (ι : Type*) [Fintype ι] : Finset (ι → ℝ) :=
  univ.image axis ∪ univ.image (fun i => -axis i)

theorem pair_neg (u x : ι → ℝ) : pair (-u) x = -pair u x := by
  simp only [pair,Pi.neg_apply,neg_mul,sum_neg_distrib]

theorem pair_axis (i : ι) (x : ι → ℝ) : pair (axis i) x = x i := by
  simp [axis,pair,ite_mul]

theorem axis_mem (i : ι) : axis i ∈ dirs ι :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ i))

theorem neg_axis_mem (i : ι) : -axis i ∈ dirs ι :=
  mem_union_right _ (mem_image_of_mem (fun i => -axis i) (mem_univ i))

theorem dirs_bound {x : ι → ℝ} {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ u ∈ dirs ι, pair u x ≤ R) : ‖x‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  have hp := h _ (axis_mem i)
  have hn := h _ (neg_axis_mem i)
  rw [pair_axis] at hp
  rw [pair_neg,pair_axis] at hn
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨neg_le.mp hn,hp⟩

theorem dirs_cover {x : ι → ℝ} {R : ℝ} (hr : 0 ≤ R)
    (hx : R < ‖x‖) : ∃ u ∈ dirs ι, R < pair u x := by
  by_contra! h
  exact hx.not_ge (dirs_bound hr h)

theorem pair_self (x : ι → ℝ) : pair x x = ∑ i, (x i)^2 := by simp [pair,sq]

theorem pair_nn (x : ι → ℝ) : 0 ≤ pair x x := sum_nonneg fun _ _ => mul_self_nonneg _

theorem pair_sq (x : ι → ℝ) : ‖x‖^2 ≤ pair x x := by
  rw [pair_self]
  have hn := sum_nonneg (s := univ) (fun i _ => sq_nonneg (x i))
  rw [← Real.le_sqrt (norm_nonneg _) hn,pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) hn,sq_abs]
  exact single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)

theorem pair_cont (t : ι → ℝ) : Continuous (pair t) :=
  (pairMap t).continuous_of_finiteDimensional

theorem pair_cont_left (x : ι → ℝ) : Continuous fun t => pair t x := by
  simp_rw [pair_comm _ x]
  exact pair_cont x

theorem pair_cont_diag : Continuous (fun x : ι → ℝ => pair x x) := by
  simp only [pair_self]
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).pow _

end Relative
