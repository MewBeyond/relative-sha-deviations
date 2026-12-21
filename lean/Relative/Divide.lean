import Relative.Speeds

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {β : Type*} {f : Filter β} {T h a : β → ℝ} {x M D C : ℝ}

theorem divide_error {u b : β → ℝ} (hu : Tendsto u f atTop)
    (hb : Tendsto (fun i => b i/u i) f (𝓝 0))
    (ha : ∀ᶠ i in f, |a i - u i*x| ≤ b i) :
    Tendsto (fun i => a i/u i) f (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) _ hb
  filter_upwards [hu.eventually_gt_atTop 0,ha] with i hi he
  rw [Real.norm_eq_abs,show a i/u i-x = (a i-u i*x)/u i by rw [sub_div,mul_div_cancel_left₀ _ hi.ne'],abs_div,abs_of_pos hi]
  exact div_le_div_of_nonneg_right he hi.le

theorem root_error (ht : Tendsto T f atTop)
    (ha : ∀ᶠ i in f, |a i - T i*x| ≤ D + M * √(T i)) :
    Tendsto (fun i => a i/T i) f (𝓝 x) := by
  refine divide_error (b := fun i => D + M * √(T i)) ht ?_ ha
  have he : Tendsto (fun i => D/T i + M/√(T i)) f (𝓝 0) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := D) |>.div_atTop ht).add
      (tendsto_const_nhds (x := M) |>.div_atTop (root_top ht))
  refine he.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with i hi
  rw [add_div]
  have hp : 0 < √(T i) := sqrt_pos_of_pos hi
  congr 1
  rw [div_eq_div_iff hp.ne' hi.ne', mul_assoc, ← sq,Real.sq_sqrt hi.le]

theorem moderate_error (v : Moderate f T h)
    (ha : ∀ᶠ i in f, |a i - h i ^ 2 * x| ≤ D + (M * h i + h i/√(T i)*h i^2*C)) :
    Tendsto (fun i => a i/h i ^ 2) f (𝓝 x) := by
  refine divide_error (b := fun i => D + (M * h i + h i/√(T i)*h i^2*C)) (square_top v.grows) ?_ ha
  have he : Tendsto (fun i => D/(h i^2) + (M/h i + (h i/√(T i))*C)) f (𝓝 0) := by
    simpa only [zero_mul,add_zero] using
      (tendsto_const_nhds (x := D) |>.div_atTop (square_top v.grows)).add
        ((tendsto_const_nhds (x := M) |>.div_atTop v.grows).add (v.small.mul_const C))
  refine he.congr' ?_
  filter_upwards [v.grows.eventually_gt_atTop 0,v.time.eventually_gt_atTop 0] with i hi ht
  field_simp

end Relative
