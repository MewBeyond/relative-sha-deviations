import Relative.Rankin
import Relative.RankinMargin

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- B=b log l, Z=log x and z=log of the tuple-specific cutoff. -/
def star (B Z z : ℝ) := exp (z-B) / Z

theorem star_pos {Z : ℝ} (h : 0 < Z) (B z : ℝ) : 0 < star B Z z :=
  div_pos (exp_pos _) h

theorem star_mul {Z : ℝ} (h : 0 < Z) (B z : ℝ) :
    star B Z z * Z = exp (-B) * exp z := by
  rw [star,div_mul_cancel₀ _ h.ne',← exp_add,sub_eq_neg_add]

theorem star_error {B Z z T a D : ℝ} (hz : 0 < Z) (he : Z ≤ exp T)
    (ha : a + T ≤ z - B - D*T) : exp a ≤ star B Z z * exp (-D*T) := by
  apply le_of_mul_le_mul_right _ hz
  rw [mul_right_comm,star_mul hz,← exp_add,← exp_add]
  apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

namespace Letters
variable {P Q κ F : Type*} [AddCommGroup F] (A : Letters P Q κ F)

def bad (t : F) (y z : ℝ) := A.tiny t z ∪ A.excess t y z

theorem exceptional {k L b T Z z C D : ℝ}
    (h : Scale.Range k L b T Z z) (e : Scale.Large k L T)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (ht : 288 * (C+(D+1)) ≤ T)
    (t : F) (w : P → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hh : ∑ p ∈ A.all, harm w A.g p ≤ C*T) :
    ∑ s ∈ A.bad t (Scale.cut L b T) z, ∏ p ∈ s, w p ≤
      2 * star (b*L) Z z * exp (-D*T) := by
  have h1 := A.tiny_bound w t z hw hh
  have h2 := A.rankin w t hw (show 1 ≤ Scale.ratio L b T z by linarith [h.big_u e])
    h.ypos h.zy.symm hh
  obtain ⟨h3,h4⟩ := h.margin e hc (add_nonneg hd zero_le_one) ht
  have hn := mul_nonneg h.b0 h.L0
  have ha := h1.trans (star_error (B := b*L) (z := z) (D := D)
    h.origin.1 h.origin.2 (by linarith))
  have hb := h2.trans (star_error (B := b*L) (z := z) (D := D)
    h.origin.1 h.origin.2 (by linarith))
  rw [two_mul,add_mul]
  exact (sum_split_le _ _ _ _ (fun _ hx => mem_union.mp hx)
    (fun _ => prod_nonneg fun p _ => hw p)).trans (add_le_add ha hb)

theorem intensity_sum [Fintype κ] :
    ∑ p ∈ A.all, exp (-A.g p) = ∑ c, A.pool.rates c := by
  exact (sum_fiberwise A.all A.color (fun p => exp (-A.g p))).symm

theorem tilt_budget [Fintype κ] {U T H : ℝ} (w : P → ℝ) (hu : 0 ≤ U)
    (hw : ∀ p, w p ≤ U) (h : ∑ c, A.pool.rates c ≤ H*T) :
    ∑ p ∈ A.all, harm w A.g p ≤ U * H * T := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hu)
  rw [← intensity_sum,mul_sum]
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hw p) (exp_pos _).le

end Letters

end Relative
