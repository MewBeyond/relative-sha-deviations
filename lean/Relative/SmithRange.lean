import Relative.Quotients
import Relative.RankinMargin

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Smith
variable {k L b T Z z u D : ℝ}

def radius (k L D : ℝ) := 1 / (400 * mult k L * D)

theorem radius_pos (hk : 0 < k) (hl : 0 < L) (hd : 0 < D) : 0 < radius k L D := by
  unfold radius mult
  positivity

theorem height_threshold (h : Scale.Range k L b T Z z) (e : Scale.Large k L T) :
    30 < exp Z := by
  linarith [h.ylarge,(h.separation e).1,h.upper,add_one_le_exp Z,log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]

theorem log_threshold (h : Scale.Range k L b T Z z) (hd : 2*log k ≤ T) :
    exp (log T/2) ≤ log Z := by
  rw [h.anchor,log_div (exp_pos _).ne' h.kp.ne',log_exp]
  have he : exp (log T/2)^2 = T := by rw [sq,← exp_add,add_halves,exp_log h.Tpos]
  nlinarith [h.time,sq_nonneg (exp (log T/2) - 2)]

theorem admissible {m : ℕ} (hm : 0 < m) (hd : 0 < D) (hD : log (m:ℝ) ≤ D)
    (h : Scale.Range k L b T Z z) (hl : 0 < L) (he : 2 * log k ≤ T)
    (hu : 1 ≤ u) (hub : u ≤ radius k L D * log T) :
    (m:ℝ)^(200*order k L u) ≤ log Z := by
  have hk := h.kp
  have hv : 0 < mult k L := by unfold mult; positivity
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn : 0 ≤ log (m:ℝ) := log_nonneg (by exact_mod_cast hm)
  apply le_trans _ (log_threshold h he)
  rw [← log_le_log_iff (pow_pos hp _) (exp_pos _),log_pow,log_exp,Nat.cast_mul]
  norm_num
  have hr := order_size hk hl hu
  have ha := mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left hub hv.le))
    (by norm_num : (0:ℝ) ≤ 200)
  refine (mul_le_mul ha hD hn ((by positivity : (0:ℝ) ≤ 200 * (order k L u:ℝ)).trans ha)).trans_eq ?_
  unfold radius
  field_simp
  ring

end Smith

end Relative
