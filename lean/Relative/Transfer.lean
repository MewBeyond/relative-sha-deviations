import Relative.Event

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω κ ι : Type*} [Fintype κ] [Fintype ι]
    {s : Finset Ω} {X : Ω → ι → ℝ} {B : κ → ι → ℝ} {a : κ → ℝ}
    {H K U Y c C : ℝ} {t y : ι → ℝ} {F : ℝ}

namespace Comparison

variable (h : Comparison s X B a H K U Y c C) (r : Room a K U)
include h r

theorem event_lower (ht : l1 t ≤ F) (y : ι → ℝ)
    (P : (ι → ℝ) → Prop) (W : Finset (κ → ℕ)) (hw : ∀ n ∈ W, (total n : ℝ) ≤ K)
    {J D : ℝ} (hJ : 0 ≤ J) (hd : 0 ≤ D)
    (hm : D ≤ ∑ n ∈ W, Pois.mass (tilt B a t) n)
    (he : ∀ n ∈ W, ∀ x, dist x (grid B n) ≤ H → J ≤ weight t y P x) :
    prefLo c C F H * (D*J) * exp (lap B a t - pair t y) ≤ freq s (P ∘ X) := by
  have hh := h.tilted_lower t _ (fun _ => J) (weight_nn t y P) (fun _ => hJ) W hw he
  rw [weight_sum s X (h.realized r),← sum_mul] at hh
  have hh' := h.field_count r
  rw [lap_eq]
  refine lower_transfer h.hi h.lo h.scale (Nat.cast_pos.mpr (card_pos.mpr (h.realized r)))
    (mul_nonneg hd hJ) hh'.2 ?_
  apply le_trans _ hh
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos h.scale h.lo).le
  exact mul_le_mul (exp_le_exp.mpr (sub_le_sub_left
    (mul_le_mul_of_nonneg_right ht h.radius) _)) (mul_le_mul_of_nonneg_right hm hJ)
    (mul_nonneg hd hJ) (exp_pos _).le

theorem event_upper (ht : l1 t ≤ F) (cap : ∀ i, exp (test B t i) ≤ U) (y : ι → ℝ)
    (P : (ι → ℝ) → Prop) (g : (κ → ℕ) → ℝ) {J D E : ℝ}
    (hj : 0 ≤ J) (hd : 0 ≤ D)
    (hr : ∀ x, weight t y P x ≤ J) (hg : ∀ n, 0 ≤ g n)
    (he : ∀ n x, dist x (grid B n) ≤ H → weight t y P x ≤ g n)
    (hm : ∀ W : Finset (κ → ℕ), ∑ n ∈ W, Pois.mass (tilt B a t) n * g n ≤ D)
    (hb : exp (-(∑ i, tilt B a t i)) ≤ E) :
    freq s (P ∘ X) ≤ prefHi c C F H * (D+E*J) * exp (lap B a t - pair t y) := by
  have hh := h.tilted_upper t cap _ g (weight_nn t y P) hr hg he hm
  rw [weight_sum s X (h.realized r)] at hh
  have hh' := h.field_count r
  rw [lap_eq]
  have hl := mul_le_mul_of_nonneg_right ht h.radius
  refine upper_transfer h.hi h.lo h.scale (Nat.cast_pos.mpr (card_pos.mpr (h.realized r)))
    (add_nonneg hd (mul_nonneg ((exp_pos _).le.trans hb) hj)) hh'.1 ?_
  apply hh.trans
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos h.scale h.hi).le
  rw [mul_add,← mul_assoc _ E]
  refine add_le_add (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (add_le_add le_rfl hl)) hd) (mul_le_mul_of_nonneg_right ?_ hj)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith

end Comparison

end Relative
