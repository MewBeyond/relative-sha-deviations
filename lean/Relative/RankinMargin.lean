import Relative.Cutoff

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Scale
variable {k L b T Z z : ℝ}

namespace Range
variable (h : Range k L b T Z z) (e : Large k L T)
include h e

theorem jump : 256 * (1+L) * b ≤ ratio L b T z * T := by
  have ht := h.Tpos
  have hc := c_pos h.kp h.L0
  have hC := C_pos h.L0
  have hl := h.L0
  have hk := h.kp
  have he : b * (b+T) ≤ 2 * c₀ k L ^ 2 * (exp T*T) := by
    have hf := mul_le_mul h.cap (h.full_cap e) (add_nonneg h.b0 ht.le) (by positivity)
    refine hf.trans_eq ?_
    linear_combination 2 * c₀ k L ^ 2 * Real.sq_sqrt (mul_pos (exp_pos T) ht).le
  have hf : 512 * k * C₀ L * (1+L) * (b * (b+T)) ≤ exp T * T := by
    apply (mul_le_mul_of_nonneg_left he
      (show 0 ≤ 512 * k * C₀ L * (1+L) by positivity)).trans
    exact le_of_eq (by linear_combination (exp T * T) * scale_id hk hl)
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hk) h.ypos)
  rw [show ratio L b T z * T * (2 * k * cut L b T) =
    2 * k * (ratio L b T z * cut L b T) * T by ring,h.zy]
  unfold cut
  linarith only [hf,mul_le_mul_of_nonneg_right h.anchor_lower ht.le]

theorem beat_two : 2*b*L ≤ ratio L b T z * T / 128 ∧
    (32/3 : ℝ) * (1+L) * b ≤ ratio L b T z * log (ratio L b T z) / 8 := by
  constructor
  · linarith [h.jump e,h.b0]
  · linarith only [h.jump e,mul_le_mul_of_nonneg_left (h.log_lower e) h.upos.le]

theorem root : T/6 ≤ √(ratio L b T z) := by
  have ht := h.Tpos
  exact (Real.le_sqrt (by positivity) h.upos.le).mpr
    (by linarith [h.exp_lower e,exp_half_sq (T := T/3) (by positivity)])

theorem big_u : 4 ≤ ratio L b T z := by
  nlinarith [h.root e,h.time,Real.sq_sqrt h.upos.le]

theorem separation : cut L b T + log 2 ≤ 3*z/4 ∧ 4 * log 2 < z := by
  have hs := mul_le_mul_of_nonneg_right (h.big_u e) h.ypos.le
  rw [h.zy] at hs
  constructor <;> linarith [h.ylarge,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem margin {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (ht : 288 * (C+D) ≤ T) :
    2*b*L + D*T + C*T*√(ratio L b T z) ≤ ratio L b T z * log (ratio L b T z) / 8 ∧
    2*b*L + D*T + C*T ≤ z/2 := by
  let u := ratio L b T z
  have hu : 4 ≤ u := h.big_u e
  have hr : 1 ≤ √u := Real.one_le_sqrt.mpr (by linarith)
  have hj : 48*(C+D) ≤ √u := by unfold u; linarith [h.root e]
  have ht0 := h.Tpos
  have hh : 48 * ((C+D) * T * √u) ≤ u*T := by
    have hf := mul_le_mul_of_nonneg_right hj (show 0 ≤ T * √u by positivity)
    have hex : √u ^ 2 = u := Real.sq_sqrt (by linarith)
    linarith only [hf,congrArg (fun a => a*T) hex]
  have he : 2*b*L ≤ u*T/128 := (h.beat_two e).1
  have hz : u * T ≤ z := by
    have hcut := cut_bound b h.L0 ht0.le
    have hlt : T ≤ cut L b T := by linarith [h.b0,mul_nonneg h.b0 h.L0]
    exact (mul_le_mul_of_nonneg_left hlt h.upos.le).trans_eq h.zy
  have hl : T/3 ≤ log u := h.log_lower e
  have hdt := le_mul_of_one_le_right (mul_nonneg hd ht0.le) hr
  have hct := le_mul_of_one_le_right (mul_nonneg hc ht0.le) hr
  have hp : 0 < u := h.upos
  constructor
  · change 2*b*L + D*T + C*T*√u ≤ u * log u / 8
    linarith only [he,hh,hdt,mul_le_mul_of_nonneg_left hl hp.le,mul_pos hp ht0]
  · linarith only [hz,he,hh,hdt,hct,mul_pos hp ht0]

end Range
end Scale

end Relative
