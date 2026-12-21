import Relative.Euler
import Relative.RankinMargin

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Pattern
variable {P : Type*} (s : Finset P) (w g : P → ℝ)

/-- Take w zero away from the allowed residue class. -/
def factor (k L b : ℝ) (j : ℕ) :=
  exp (-b*L) * k^j / ∏ p ∈ s, (1+w p)

theorem positive (hw : ∀ p ∈ s, 0 ≤ w p) {k : ℝ} (hk : 0 < k)
    (L b : ℝ) (j : ℕ) : 0 < factor s w k L b j := by
  apply div_pos (by positivity)
  exact prod_pos fun p hp => add_pos_of_pos_of_nonneg one_pos (hw p hp)

theorem log_factor (hw : ∀ p ∈ s, 0 ≤ w p) {k : ℝ} (hk : 0 < k)
    (L b : ℝ) (j : ℕ) : log (factor s w k L b j) =
      -b*L + j * log k - ∑ p ∈ s, log (1+w p) := by
  have ht (p) (hp : p ∈ s) := add_pos_of_pos_of_nonneg (a := (1:ℝ)) one_pos (hw p hp)
  rw [factor,log_div (by positivity) (prod_pos ht).ne',
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow,log_prod s _ (fun p hp => (ht p hp).ne')]

theorem beyond {Z k : ℝ} (hk : 0 ≤ k) (hb : (s.card : ℝ) ≤ exp Z)
    (hw : ∀ p ∈ s, w p ≤ k * exp (-g p)) :
    ∑ p ∈ s with Z < g p, w p ≤ k := by
  have hu : ∀ p ∈ s.filter (fun p => Z < g p), w p ≤ k * exp (-Z) := by
    intro p hp
    obtain ⟨hu,he⟩ := mem_filter.mp hp
    exact (hw p hu).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg he.le)) hk)
  apply (sum_le_sum hu).trans
  rw [sum_const,nsmul_eq_mul]
  have hn := (Nat.cast_le (α := ℝ)).mpr (card_filter_le s (fun p => Z < g p))
  apply (mul_le_mul_of_nonneg_right (hn.trans hb) (show 0 ≤ k * exp (-Z) by positivity)).trans
  rw [mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]

theorem price_error {Z k E : ℝ} (hk : 0 ≤ k) (hb : (s.card : ℝ) ≤ exp Z)
    (hw : ∀ p ∈ s, 0 ≤ w p) (hu : ∀ p ∈ s, w p ≤ k * exp (-g p))
    (he : ∑ p ∈ s, w p ^ 2 ≤ E) :
    |(∑ p ∈ s, log (1+w p)) - ∑ p ∈ s with g p ≤ Z, w p| ≤ E+k := by
  have low := sum_le_sum (s := s) fun p hp => (Euler.log_defect (hw p hp)).1
  have high := sum_le_sum (s := s) fun p hp => (Euler.log_defect (hw p hp)).2
  rw [sum_sub_distrib] at low
  have hs : (∑ p ∈ s with g p ≤ Z, w p) + ∑ p ∈ s with Z < g p, w p = ∑ p ∈ s, w p := by
    simp only [← not_le,sum_filter_add_sum_filter_not]
  have hn : 0 ≤ ∑ p ∈ s with Z < g p, w p := sum_nonneg fun p hp => hw p (mem_filter.mp hp).1
  have hx : 0 ≤ ∑ p ∈ s, w p ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_le]
  constructor <;> linarith [beyond s w g hk hb hu]

theorem count_condition {k L b T Z z : ℝ} (h : Scale.Range k L b T Z z)
    (hl : Scale.Large k L T) (hs : (s.card : ℝ) = b) :
    (s.card : ℝ) ≤ exp Z := by
  have he := Scale.cut_bound b h.L0 h.Tpos.le
  linarith [add_one_le_exp Z,(h.separation hl).1,h.upper,
    h.time,h.b0,mul_nonneg h.b0 h.L0,log_pos (show (1:ℝ)<2 by norm_num),h.zpos]

end Pattern

end Relative
