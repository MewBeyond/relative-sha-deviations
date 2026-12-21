import Relative.Normalization

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω κ ι : Type*} [Fintype κ] [Fintype ι]
    {s : Finset Ω} {X : Ω → ι → ℝ} {B : κ → ι → ℝ} {a : κ → ℝ}
    {H K U Y c C : ℝ} {t y : ι → ℝ} {F : ℝ}

def weight (t y : ι → ℝ) (P : (ι → ℝ) → Prop) (x : ι → ℝ) :=
  exp (pair t y - pair t x) * flag (P x)

theorem weight_nn (t y : ι → ℝ) (P : (ι → ℝ) → Prop) (x) :
    0 ≤ weight t y P x := mul_nonneg (exp_pos _).le (flag_nn _)

theorem weight_sum (s : Finset Ω) (X : Ω → ι → ℝ) (hs : s.Nonempty)
    (t y : ι → ℝ) (P : (ι → ℝ) → Prop) :
    markedSum s X t (weight t y P) = (s.card : ℝ) * exp (pair t y) * freq s (P ∘ X) := by
  have h : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  rw [freq,avg,mul_assoc,← mul_div_assoc,mul_div_cancel₀ _ h.ne',mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [weight,expo,← mul_assoc,← exp_add,add_sub_cancel]
  rfl

def prefLo (c C F H : ℝ) := c / (2*C) * exp (-(F*H))
def prefHi (c C F H : ℝ) := (4*C / c) * exp (F*H)

theorem prefLo_pos (hc : 0 < c) (hC : 0 < C) (F H) : 0 < prefLo c C F H := by
  unfold prefLo
  positivity

theorem prefHi_pos (hc : 0 < c) (hC : 0 < C) (F H) : 0 < prefHi c C F H := by
  unfold prefHi
  positivity

theorem lower_transfer {n a v z P D : ℝ} (hC : 0 < C) (hc : 0 < c) (hY : 0 < Y)
    (hn : 0 < n) (hd : 0 ≤ D) (hn' : n ≤ Y * (2*C) * exp a)
    (hw : Y * c * (exp (v-F*H) * D) ≤ n * exp z * P) :
    prefLo c C F H * D * exp (v-a-z) ≤ P := by
  apply le_of_mul_le_mul_left _ (mul_pos hn (exp_pos z))
  refine le_trans ?_ hw
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn' (exp_pos z).le)
    (mul_nonneg (mul_nonneg (prefLo_pos hc hC _ _).le hd) (exp_pos _).le)) ?_
  rw [prefLo,exp_sub,exp_neg,exp_sub,exp_sub]
  exact le_of_eq (by field_simp)

theorem upper_transfer {n a v z P D : ℝ} (hC : 0 < C) (hc : 0 < c) (hY : 0 < Y)
    (hn : 0 < n) (hd : 0 ≤ D) (hn' : Y * (c/4) * exp a ≤ n)
    (hw : n * exp z * P ≤ Y * C * (exp (v+F*H) * D)) :
    P ≤ prefHi c C F H * D * exp (v-a-z) := by
  apply le_of_mul_le_mul_left _ (mul_pos hn (exp_pos z))
  refine hw.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn' (exp_pos z).le)
    (mul_nonneg (mul_nonneg (prefHi_pos hc hC _ _).le hd) (exp_pos _).le))
  rw [prefHi,exp_sub,exp_sub,exp_add]
  exact le_of_eq (by field_simp)

end Relative
