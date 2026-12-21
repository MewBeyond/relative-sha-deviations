import Relative.Scales

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Scale
variable {k L b T Z z : ℝ}

theorem exp_half_sq (h : 0 ≤ T) : T^2 / 4 ≤ exp T := by
  have ht := add_one_le_exp (T/2)
  have he : exp T = exp (T/2)^2 := by rw [sq,← exp_add,add_halves]
  rw [he]
  nlinarith

theorem root_range (h : 1 ≤ T) :
    exp (T/2) ≤ √(exp T * T) ∧ √(exp T * T) ≤ T * exp (T/2) := by
  have ht : 0 < T := by linarith
  have he : exp T = exp (T/2)^2 := by rw [sq,← exp_add,add_halves]
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (exp_pos _).le]
  exact ⟨le_mul_of_one_le_right (exp_pos _).le (Real.one_le_sqrt.mpr h), by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨ht.le,by nlinarith⟩) (exp_pos _).le⟩

/-- Fixed numerical thresholds; neither depends on the moving tuple. -/
def Large (k L T : ℝ) : Prop :=
  16 / c₀ k L ≤ T ∧ 576 * k * C₀ L * c₀ k L ≤ T

namespace Range
variable (h : Range k L b T Z z) (e : Large k L T)
include h e

theorem full_cap : b+T ≤ 2 * c₀ k L * √(exp T * T) := by
  have hc := c_pos h.kp h.L0
  have he := (div_le_iff₀ hc).mp e.1
  have ht := exp_half_sq (T := T/2) (by linarith [h.time])
  have hi := (root_range (by linarith [h.time] : 1 ≤ T)).1
  have hu : T ≤ c₀ k L * √(exp T * T) := by
    linarith only [mul_le_mul_of_nonneg_right he h.Tpos.le,
      mul_le_mul_of_nonneg_left (ht.trans hi) hc.le]
  linarith [h.cap]

theorem cap_cut : cut L b T ≤ 2 * C₀ L * c₀ k L * T * exp (T/2) := by
  have hc := c_pos h.kp h.L0
  have hC := C_pos h.L0
  have hi := (root_range (by linarith [h.time] : 1 ≤ T)).2
  calc
    _ ≤ C₀ L * (2 * c₀ k L * √(exp T*T)) :=
      mul_le_mul_of_nonneg_left (h.full_cap e) hC.le
    _ ≤ C₀ L * (2 * c₀ k L * (T * exp (T/2))) := by gcongr
    _ = _ := by ring

theorem exp_lower : exp (T/3) ≤ ratio L b T z := by
  have hx := exp_half_sq (T := T/6) (by linarith [h.time])
  have hv : 4 * k * C₀ L * c₀ k L * T ≤ exp (T/6) := by
    linarith only [hx,mul_le_mul_of_nonneg_right e.2 h.Tpos.le]
  apply (le_div_iff₀ h.ypos).mpr
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<2) h.kp)
  refine le_trans ?_ h.anchor_lower
  calc
    _ ≤ 2 * k * (exp (T/3) * (2 * C₀ L * c₀ k L * T * exp (T/2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.cap_cut e) (exp_pos _).le)
        (mul_pos (by norm_num) h.kp).le
    _ = exp (T/3) * exp (T/2) * (4 * k * C₀ L * c₀ k L * T) := by ring
    _ ≤ exp (T/3) * exp (T/2) * exp (T/6) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring

theorem log_lower : T / 3 ≤ log (ratio L b T z) :=
  (le_log_iff_exp_le h.upos).mpr (h.exp_lower e)

end Range
end Scale

end Relative
