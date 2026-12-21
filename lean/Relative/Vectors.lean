import Relative.Counts

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {ι : Type*} [Fintype ι]

theorem pair_comm (t x : ι → ℝ) : pair t x = pair x t := by
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem pair_sub (t x y : ι → ℝ) : pair t (x - y) = pair t x - pair t y := by
  simp only [pair, Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem pair_smul (t x : ι → ℝ) (a : ℝ) : pair t (a • x) = a * pair t x := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem pair_smul_left (t x : ι → ℝ) (a : ℝ) : pair (a • t) x = a * pair t x := by
  rw [pair_comm,pair_smul,pair_comm]

theorem pair_add_left (t u x : ι → ℝ) : pair (t + u) x = pair t x + pair u x := by
  simp only [pair, Pi.add_apply,add_mul,sum_add_distrib]

@[simp] theorem pair_zero (t : ι → ℝ) : pair t 0 = 0 := by simp [pair]
@[simp] theorem zero_pair (x : ι → ℝ) : pair 0 x = 0 := by simp [pair]

def l1 (t : ι → ℝ) := ∑ i, |t i|
theorem l1_nn (t : ι → ℝ) : 0 ≤ l1 t := sum_nonneg fun _ _ => abs_nonneg _

theorem coord_le (x : ι → ℝ) (i : ι) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

theorem pair_norm (t x : ι → ℝ) : |pair t x| ≤ l1 t * ‖x‖ := by
  rw [l1,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (coord_le x i) (abs_nonneg _)

theorem pair_dist {x y : ι → ℝ} {T H : ℝ} (t : ι → ℝ) (ht : l1 t ≤ T)
    (hd : dist x y ≤ H) : |pair t x - pair t y| ≤ T * H := by
  rw [← pair_sub]
  rw [dist_eq_norm] at hd
  exact (pair_norm _ _).trans (mul_le_mul ht hd (norm_nonneg _) ((l1_nn _).trans ht))

def pairMap (t : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun := pair t
  map_add' := pair_add t
  map_smul' := fun a x => pair_smul t x a

variable {κ : Type*} [Fintype κ]

def project (B : κ → ι → ℝ) : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x := ∑ c, x c • B c
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,smul_sum,mul_smul,RingHom.id_apply]

def grid (B : κ → ι → ℝ) (n : κ → ℕ) := project B (fun c => n c)

omit [Fintype ι] in
theorem project_apply (B : κ → ι → ℝ) (x : κ → ℝ) (i : ι) :
    project B x i = ∑ c, x c * B c i := by
  change (∑ c, x c • B c) i = _
  rw [sum_apply]
  rfl

theorem pair_project (B : κ → ι → ℝ) (t : ι → ℝ) (x : κ → ℝ) :
    pair t (project B x) = ∑ c, x c * pair t (B c) := by
  change pairMap t (∑ c, x c • B c) = _
  rw [map_sum]
  exact sum_congr rfl fun c _ => pair_smul _ _ _

omit [Fintype ι] in
theorem grid_bump (B : κ → ι → ℝ) (n : κ → ℕ) (c : κ) :
    grid B (bump c n) = grid B n + B c := by
  ext i
  rw [grid,grid,Pi.add_apply,project_apply,project_apply]
  simp [bump,add_mul,sum_add_distrib,ite_mul]

theorem grid_dist {B : κ → ι → ℝ} {x : ι → ℝ} {n : κ → ℕ} {H U : ℝ}
    (c : κ) (hd : dist x (grid B (bump c n)) ≤ H) (hu : ‖B c‖ ≤ U) :
    dist x (grid B n) ≤ H + U := by
  rw [grid_bump] at hd
  apply (dist_triangle _ (grid B n + B c) _).trans
  exact add_le_add hd (by simpa only [dist_eq_norm,add_sub_cancel_left] using hu)

end Relative
