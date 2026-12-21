import Relative.Cumulant
import Relative.RankHolder

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω κ ι : Type*} [Fintype κ] [Fintype ι]
    {s : Finset Ω} {X : Ω → ι → ℝ} {B : κ → ι → ℝ} {a : κ → ℝ}
    {H K U Y c C : ℝ} {t y : ι → ℝ} {F : ℝ}

variable {T b M d E J : ℝ} {r : Ω → ι → ℝ}

/-- Finite uniform cost, using q = d log T / F. -/
def loss (D W M F d T b : ℝ) :=
  W + (2*F/d) * ((D*T+3*W+M*b)/log T + M*d^2 * log T)

theorem loss_identity (D W M F d T b : ℝ)
    (hf : 1 ≤ F) (hd : 0 < d) (ht : 1 < T) :
    W + 2*(D*T + 3*W + M*((d*log T/F*F)^2+b))/(d*log T/F) = loss D W M F d T b := by
  have hF : 0 < F := by linarith
  have hT := Real.log_pos ht
  unfold loss
  field_simp
  ring

theorem Comparison.uncorrected (h : Comparison s (X+r) B a H K U Y c C) (room : Room a K U)
    (g : RankMoments s r T b M d) (hf : 1 ≤ F) (ht : l1 t ≤ F)
    (hb : ∀ i, ‖B i‖ ≤ J) (hu : exp (2*F*J) ≤ U) (ha : ∑ i, a i ≤ E*T)
    (hq : 4*F ≤ d*log T) :
    |logMoment s X t - lap B a t| ≤
      loss ((U+2)*E) (logCost c C+2*F*H) M F d T b := by
  have hF : 0 < F := by linarith
  have he : 4 ≤ d*log T/F := (le_div_iff₀ hF).mpr hq
  have h1 := g.holder (h.realized room) X he hf ht (div_mul_cancel₀ _ hF.ne').le
  have h2 := h.curvature room ht hb hu ha
  have h3 := h.compact_log_mgf room (show l1 t ≤ 2*F by linarith) hb hu
  rw [← loss_identity _ _ _ _ _ _ _ hf g.pos g.time,add_comm (logCost _ _ + _)]
  apply (abs_sub_le _ (logMoment s (X+r) t) _).trans
  refine add_le_add (h1.trans ?_) h3
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) zero_le_two) (by linarith)

theorem loss_cap {D W b₀ : ℝ}
    (ht : 2 ≤ T) (hd : 0 < d) (hf : 1 ≤ F) (hm : 0 ≤ M)
    (hw : 0 ≤ W) (hb : b ≤ b₀*T) :
    loss D W M F d T b ≤
      (W+(2*F/d)*(D+3*W+M*b₀+4*M*d^2))*T/log T := by
  have ht' : 1 < T := by linarith
  have hl := Real.log_pos ht'
  have hs := Scale.exp_half_sq hl.le
  rw [exp_log (by linarith)] at hs
  have he : D*T+3*W+M*b + M*d^2 * (log T)^2 ≤ (D+3*W+M*b₀+4*M*d^2)*T := by
    linarith only [mul_le_mul_of_nonneg_left hb hm,
      mul_le_mul_of_nonneg_left hs (show 0 ≤ M*d^2 by positivity),
      mul_le_mul_of_nonneg_left ht'.le hw]
  have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*F/d by positivity)
  unfold loss
  rw [le_div_iff₀ hl,add_mul,mul_assoc (2*F/d),add_mul,div_mul_cancel₀ _ hl.ne']
  linarith only [h1,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < T by linarith)) hw,hw]

end Relative
