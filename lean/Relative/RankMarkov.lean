import Relative.RankProof
import Relative.Sampling
import Relative.Enlargement

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω ι : Type*} [Fintype ι] {s : Finset Ω}
  {X r : Ω → ι → ℝ} {T b M d : ℝ}

theorem RankMoments.rare (g : RankMoments s r T b M d)
    (hu : 1 ≤ d*log T) (L : ℝ) :
    freq s (fun w => L < ‖r w‖) ≤ exp (M*((d*log T)^2+b) - d*log T*L) := by
  rw [freq,exp_sub,le_div_iff₀ (exp_pos _),mul_comm,← avg_mul]
  apply le_trans _ (g.upper _ hu le_rfl)
  refine avg_mono fun w _ => ?_
  by_cases hw : L < ‖r w‖
  · rw [flag_eq hw,mul_one,exp_le_exp]
    exact mul_le_mul_of_nonneg_left hw.le (zero_le_one.trans hu)
  rw [flag_off hw,mul_zero]
  exact (exp_pos _).le

variable {β : Type*}

theorem sample_error (s : β → Finset Ω) (X r : β → Ω → ι → ℝ)
    (μ : β → ι → ℝ) (y v : β → ℝ) {i} (hy : 0 < y i) (w) :
    dist ((sample s (X+r) μ y v).value i w) ((sample s X μ y v).value i w) =
      ‖r i w‖ / y i := by
  simp only [sample,Pi.add_apply,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,
    add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hy),div_eq_inv_mul]

theorem sample_rare {s : β → Finset Ω} {X r : β → Ω → ι → ℝ}
    (μ : β → ι → ℝ) (y v : β → ℝ) {i} (hy : 0 < y i)
    (g : RankMoments (s i) (r i) T b M d) (hu : 1 ≤ d*log T) (ε : ℝ) :
    (sample s (X+r) μ y v).outlier (sample s X μ y v) i ε ≤
      exp (M*((d*log T)^2+b) - d*log T*(ε*y i)) := by
  apply le_trans _ (g.rare hu (ε*y i))
  refine freq_mono fun w _ hw => ?_
  rw [sample_error _ _ _ _ _ _ hy,lt_div_iff₀ hy] at hw
  exact hw

end Relative
