import Relative.TailUpper

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω κ : Type*} [Fintype κ]
    {s : Finset Ω} {X : Ω → Unit → ℝ} {B : κ → Unit → ℝ} {a : κ → ℝ}
    {H K U Y c C F J A R L : ℝ} {I : Finset κ} {t y : Unit → ℝ} {σ : ℝ}

namespace Comparison

variable (h : Comparison s X B a H K U Y c C) (v : Slice B a t K U F A R)
  (e : Directed σ t) (p : Pivot B I L)

include h v e

include p

theorem step_lower (hb : ∃ i, B i () ≠ 0) (hj : H + width B ≤ J)
    (hr : 2*A*Pivot.budget B L (Tail.offset J) ≤ R)
    {i : ℕ} (hi : i ∈ range (⌊Tail.length |t ()| R⌋₊+1)) :
    tailLo B c C F H J A L * (exp (lap B a t - pair t (centre B a t)) / R) ≤
      freq s (ballTest (advance σ (centre B a t) (Tail.step J i)) J ∘ X) := by
  have hj' := (add_nonneg h.radius (width_nn B)).trans hj
  obtain ⟨ht,hk,hf⟩ := Tail.step_size hj' v.scale (abs_nonneg (t ()))
    (show |t ()| ≤ F by rw [← l1_line]; exact v.bounded) hi
  let y := centre B a t
  have hd : dist (advance σ y (Tail.step J i)) y ≤ Tail.offset J * R := by
    rw [e.shift,abs_of_nonneg (hj'.trans ht)]
    exact hk
  apply le_trans _ (h.window_lower v p hj hr (in_line hb _) hd)
  rw [windowRate,dimension_one hb,pow_one,e.shift_exp,tailLo]
  have hl := windowLo_pos B h.lo h.hi v.one F H J L (Tail.offset J)
  have hn := v.pos
  rw [mul_assoc,← mul_div_assoc (exp (-(Tail.cost F J))),mul_comm (exp (-(Tail.cost F J)))]
  have he : exp (-(Tail.cost F J)) ≤ exp (-|t ()| * Tail.step J i) :=
    exp_le_exp.mpr (by linarith)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (exp_pos _).le) hn.le) hl.le

theorem tail_lower (hb : ∃ i, B i () ≠ 0) (hj : H + width B ≤ J)
    (hr : 2*A*Pivot.budget B L (Tail.offset J) ≤ R) :
    tailLo B c C F H J A L * tailRate B a t (centre B a t) R ≤
      freq s (half σ (centre B a t) ∘ X) := by
  apply le_trans _ (Tail.pack e s X _ ((add_nonneg h.radius (width_nn B)).trans hj) v.scale)
  apply le_trans _ (sum_le_sum (fun _ hi => h.step_lower v e p hb hj hr hi))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hn := v.pos
  have hl := tailLo_pos B h.lo h.hi v.one F H J L
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (by positivity))
  unfold Tail.length tailRate
  exact le_of_eq (by field_simp)

theorem tails (hb : ∃ i, B i () ≠ 0) (hj : H + width B ≤ J)
    (hr : 2*A*Pivot.budget B L (Tail.offset J) ≤ R) :
    tailLo B c C F H J A L * tailRate B a t (centre B a t) R ≤
      freq s (half σ (centre B a t) ∘ X) ∧
    freq s (half σ (centre B a t) ∘ X) ≤
      tailHi B c C F H A L * tailRate B a t (centre B a t) R :=
  ⟨h.tail_lower v e p hb hj hr,h.tail_upper v e p hb _⟩

end Comparison

end Relative
