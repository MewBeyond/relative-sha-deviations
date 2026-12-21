import Relative.Dual
import Relative.Rays

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {ι : Type*} [Fintype ι]
variable {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → (ι → ℝ)} {x t : ι → ℝ} {L ε : ℝ}

def penalized (H : (ι → ℝ) → ℝ) (x : ι → ℝ) (c : ℝ) (t : ι → ℝ) :=
  pair t x - H t - c * pair t t

namespace Smooth
variable (s : Smooth H g) {c : ℝ}
include s

theorem extremum (h : Dual H x L) (hc : 0 < c) :
    ∃ t, ∀ u, penalized H x c u ≤ penalized H x c t := by
  have h0 := h.nonneg s.zero
  have cont : Continuous (penalized H x c) :=
    ((pair_cont_left x).sub s.cont).sub (continuous_const.mul pair_cont_diag)
  have hz : (0 : ι → ℝ) ∈ Metric.closedBall 0 (√(L/c)) :=
    Metric.mem_closedBall_self (sqrt_nonneg _)
  obtain ⟨t,_,ht⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨_,hz⟩ cont.continuousOn
  refine ⟨t,fun u => ?_⟩
  by_cases hu : u ∈ Metric.closedBall (0 : ι → ℝ) (√(L/c))
  · exact ht hu
  apply le_trans _ (ht hz)
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hu
  have he := (Real.sqrt_lt (div_nonneg h0 hc.le) (norm_nonneg _)).mp hu
  rw [div_lt_iff₀ hc] at he
  rw [penalized,penalized,zero_pair,s.zero,zero_pair]
  linarith [h u,mul_le_mul_of_nonneg_left (pair_sq u) hc.le]

theorem stationary (hm : ∀ u, penalized H x c u ≤ penalized H x c t) :
    x - g t = (2*c) • t := by
  have hd (u : ι → ℝ) : pair u x - pair u (g t) - c * (2 * pair u t) = 0 := by
    have he : IsLocalMax (fun a : ℝ => penalized H x c (t + a • u)) 0 := by
      apply Eventually.of_forall
      intro a
      simpa only [zero_smul,add_zero] using hm (t + a • u)
    exact he.hasDerivAt_eq_zero (((pair_ray t u x).fun_sub (s.slope t u)).fun_sub
      ((ray_norm t u).const_mul c))
  funext i
  have hi := hd (axis i)
  simp only [pair_axis] at hi
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linarith

end Smooth

end Relative
