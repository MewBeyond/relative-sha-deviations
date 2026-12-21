import Relative.FibreBox
import Relative.FactorPivot
import Relative.FiniteSums

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι]
variable {B : κ → ι → ℝ} {I : Finset κ} {L : ℝ}

namespace Pivot

variable {ν : κ → ℝ} {A D R : ℝ} {y : ι → ℝ}

def high (B : κ → ι → ℝ) (A L H : ℝ) :=
  boxes κ L H * √(2*A)^dimension B

omit [Fintype ι] in
theorem high_pos (B : κ → ι → ℝ) (hA : 1 ≤ A) (L H : ℝ) : 0 < high B A L H := by
  have ha : 0 < A := by linarith
  exact mul_pos (boxes_pos _ _ _) (by positivity)

theorem upper (p : Pivot B I L) (h : ∀ c, Pois.Band A R (ν c))
    (hR : 1 ≤ R) (hr : 2 * A ≤ R)
    {H : ℝ} {W : Finset (κ → ℕ)} (hw : ∀ n ∈ W, dist (grid B n) y ≤ H) :
    ∑ n ∈ W, Pois.mass ν n ≤ high B A L H / R ^ dimension B := by
  have hr0 : 0 < R := by linarith
  have hn := erase_nn I h
  have hm : 0 ≤ (√(2*A)/R)^I.card := by positivity
  let S := W.image (free I)
  have hu : ∑ n ∈ W, Pois.mass ν n ≤ boxes κ L H *
      ∑ s ∈ S, (√(2*A)/R)^I.card * Pois.mass (erase I ν) s := by
    have hh : ∀ n ∈ W, free I n ∈ S := fun n he => mem_image_of_mem _ he
    rw [← sum_fiberwise_of_maps_to hh (Pois.mass ν),mul_sum]
    apply sum_le_sum
    intro s _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (p.fibre hw s)
      (mul_nonneg hm (Pois.mass_nn hn s)))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun n he => ?_
    rw [← (mem_filter.mp he).2]
    exact factor I h hr n
  refine hu.trans ?_
  rw [← mul_sum,high,← p.dim, mul_div_assoc,← div_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hm (Pois.mass_sum hn S))
    (boxes_pos _ _ _).le

theorem exceptional (p : Pivot B I L) (h : ∀ c, Pois.Band A R (ν c))
    (hR : 1 ≤ R) (hr : 2 * A ≤ R) {H : ℝ} (hH : 0 ≤ H) :
    exp (-(∑ i, ν i)) ≤ high B A L H / R ^ dimension B := by
  have he := p.upper h hR hr (W := {0}) (y := grid B 0) (H := H)
    (by intro n hn; rw [mem_singleton.mp hn,dist_self]; exact hH)
  rwa [sum_singleton,Pois.factor,coeff_zero,mul_one] at he

end Pivot

end Relative
