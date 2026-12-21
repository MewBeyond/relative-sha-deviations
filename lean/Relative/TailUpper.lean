import Relative.Strips

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω κ : Type*} [Fintype κ]
    {s : Finset Ω} {X : Ω → Unit → ℝ} {B : κ → Unit → ℝ} {a : κ → ℝ}
    {H K U Y c C F J A R L : ℝ} {I : Finset κ} {t y : Unit → ℝ} {σ : ℝ}

def tailHi (B : κ → Unit → ℝ) (c C F H A L : ℝ) :=
  prefHi c C F H * 2 + windowHi B c C F H 1 A L * (1+F)

def tailLo (B : κ → Unit → ℝ) (c C F H J A L : ℝ) :=
  windowLo B c C F H J A L (Tail.offset J) * exp (-(Tail.cost F J))

def tailRate (B : κ → Unit → ℝ) (a : κ → ℝ) (t y : Unit → ℝ) (R : ℝ) :=
  exp (lap B a t - pair t y) / (1 + |t ()| * R)

theorem tailHi_pos (B : κ → Unit → ℝ) (hc : 0 < c) (hC : 0 < C) (hf : 0 ≤ F)
    (hA : 1 ≤ A) (H L) : 0 < tailHi B c C F H A L :=
  add_pos (mul_pos (prefHi_pos hc hC _ _) zero_lt_two)
    (mul_pos (windowHi_pos _ hc hC hA _ _ _ _) (by positivity))

theorem tailLo_pos (B : κ → Unit → ℝ) (hc : 0 < c) (hC : 0 < C)
    (hA : 1 ≤ A) (F H J L) : 0 < tailLo B c C F H J A L :=
  mul_pos (windowLo_pos _ hc hC hA _ _ _ _ _) (exp_pos _)


namespace Comparison

variable (h : Comparison s X B a H K U Y c C) (v : Slice B a t K U F A R)
  (e : Directed σ t) (p : Pivot B I L)

include h v e

theorem half_raw (y) : freq s (half σ y ∘ X) ≤
    (prefHi c C F H * 2) * exp (lap B a t - pair t y) := by
  have hn := tilt_nn B a t h.rates
  have he : exp (-(∑ i, tilt B a t i)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun i _ => hn i))
  have hm (w : Finset (κ → ℕ)) : ∑ n ∈ w, Pois.mass (tilt B a t) n * 1 ≤ 1 := by
    simpa only [mul_one] using Pois.mass_sum hn w
  have hu := h.event_upper v.room v.bounded v.cap y (half σ y) (fun _ => 1) zero_le_one
    zero_le_one (e.half_weight y) (fun _ => zero_le_one) (fun _ x _ => e.half_weight _ x) hm he
  norm_num at hu
  exact hu

include p

theorem strips_bound (hb : ∃ i, B i () ≠ 0) (y) (N : ℕ) :
    (∑ j ∈ range N, freq s (ballTest (advance σ y j) 1 ∘ X)) ≤
      (windowHi B c C F H 1 A L * exp (lap B a t - pair t y) / R) *
        ∑ j ∈ range N, exp (-|t ()|)^j := by
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  apply (h.window_upper v p (advance σ y j) zero_le_one).trans
  rw [windowRate,dimension_one hb,pow_one,e.shift_exp,mul_comm (-|t ()|),exp_nat_mul]
  exact le_of_eq (by ring)

theorem half_weighted (hb : ∃ i, B i () ≠ 0) (y) :
    freq s (half σ y ∘ X) * (|t ()| * R) ≤
      (windowHi B c C F H 1 A L * (1+F)) * exp (lap B a t - pair t y) := by
  obtain ⟨N,hn⟩ := Tail.cover e s X y
  have hr := v.pos
  have hw := windowHi_pos B h.lo h.hi v.one F H 1 L
  have he := (Tail.geometric (abs_nonneg (t ())) N).trans
    (add_le_add le_rfl (show |t ()| ≤ F by rw [← l1_line]; exact v.bounded))
  apply (mul_le_mul_of_nonneg_right (hn.trans (h.strips_bound v e p hb y N))
    (by positivity : 0 ≤ |t ()| * R)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hw.le) (exp_pos _).le)
  exact le_of_eq (by field_simp)

theorem tail_upper (hb : ∃ i, B i () ≠ 0) (y) :
    freq s (half σ y ∘ X) ≤ tailHi B c C F H A L * tailRate B a t y R := by
  have hr := v.pos
  rw [tailRate,← mul_div_assoc,le_div_iff₀ (by positivity),mul_add,mul_one,tailHi,add_mul]
  exact add_le_add (h.half_raw v e y) (h.half_weighted v e p hb y)

end Comparison

end Relative
