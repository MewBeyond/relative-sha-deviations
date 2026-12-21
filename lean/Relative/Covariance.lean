import Relative.Faces
import Relative.Tilt

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {α : κ → ℝ}
  {B : κ → ι → ℝ} {x t : ι → ℝ} {L : ℝ}

def cov (B : κ → ι → ℝ) (α : κ → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun t := project B (fun i => α i * test B t i)
  map_add' t u := by
    rw [← map_add]
    congr 1
    ext i
    simp only [test,pair_add_left,mul_add,Pi.add_apply]
  map_smul' r t := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    ext i
    simp only [test,pair_smul_left,Pi.smul_apply,smul_eq_mul]
    ring

def quadratic (B : κ → ι → ℝ) (α : κ → ℝ) (t : ι → ℝ) : ℝ :=
  ∑ i, α i * test B t i ^ 2 / 2

theorem cov_pair (B : κ → ι → ℝ) (α : κ → ℝ) (t u) :
    pair u (cov B α t) = ∑ i, α i * test B t i * test B u i :=
  pair_project B u _

theorem cov_symm (B : κ → ι → ℝ) (α : κ → ℝ) (t u) :
    pair u (cov B α t) = pair t (cov B α u) := by
  rw [cov_pair,cov_pair]
  exact sum_congr rfl fun i _ => mul_right_comm _ _ _

theorem cov_energy (B : κ → ι → ℝ) (α : κ → ℝ) (t) :
    quadratic B α t = pair t (cov B α t) / 2 := by
  rw [cov_pair,quadratic,sum_div]
  exact sum_congr rfl fun _ _ => by ring

theorem smooth_quad (B : κ → ι → ℝ) (α : κ → ℝ) : Smooth (quadratic B α) (cov B α) where
  zero := by simp [quadratic]
  cont := continuous_finset_sum _ fun i _ =>
    (continuous_const.mul ((pair_cont_left (B i)).pow 2)).div_const _
  slope t u := by
    rw [cov_pair]
    refine HasDerivAt.fun_sum (A := fun i a => α i * test B (t + a • u) i ^ 2 / 2) ?_
    intro i _
    have h := ((ray_sq t u (B i)).const_mul (α i)).div_const 2
    unfold test
    convert h using 1
    ring

end Relative
