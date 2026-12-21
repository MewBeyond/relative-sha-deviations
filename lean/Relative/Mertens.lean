import Relative.Removed

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Scale
variable {k L b T Z z : ℝ}

theorem small_c (hk : 1 ≤ k) (hl : 0 ≤ L) : c₀ k L ≤ 1 := by
  have h1 : 1 ≤ C₀ L := by unfold C₀; linarith
  have he := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hk h1) (le_add_of_nonneg_right hl))
  exact one_div_le_one_div_of_le one_pos (show 1 ≤ 32 * √(k*C₀ L*(1+L)) by linarith) |>.trans
    (by norm_num)

theorem Range.cap_exp (h : Range k L b T Z z) : b ≤ exp T := by
  apply h.cap.trans
  apply (mul_le_of_le_one_left (sqrt_nonneg _) (small_c h.k1 h.L0)).trans
  exact Real.sqrt_le_iff.mpr ⟨(exp_pos _).le,by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp T]) (exp_pos _).le⟩

end Scale

namespace Pattern
variable {P : Type*} (m : Finset P) (w g : P → ℝ) {k L b T Z z : ℝ}

/-- Only the ordinary one-prime Mertens upper bound at exp T is needed. -/
theorem removed_cost (h : Scale.Range k L b T Z z)
    (hm : (m.card:ℝ) = b)
    (hu : ∀ v ∈ m, w v ≤ k * exp (-g v)) {J : ℝ}
    (hj : ∑ v ∈ m with g v ≤ T, w v ≤ J * log T) :
    ∑ v ∈ m, w v ≤ J * log T + k := by
  have he := beyond m w g h.kp.le (hm.le.trans h.cap_exp) hu
  have ha := add_le_add hj he
  simp only [← not_le,sum_filter_add_sum_filter_not] at ha
  exact ha

theorem small_loss (h : Scale.Range k L b T Z z)
    (hm : (m.card:ℝ) = b) (hw : ∀ v ∈ m, 0 ≤ w v)
    (hu : ∀ v ∈ m, w v ≤ k * exp (-g v)) {J : ℝ}
    (hj : ∑ v ∈ m with g v ≤ T, w v ≤ J * log T) {R x y a : ℝ}
    (hx : |x - a*T| ≤ R)
    {V : Finset P} (hv : V ⊆ m) (he : x = y + ∑ v ∈ V, w v) :
    |y - a*T| ≤ R + J * log T + k := by
  have hn := sum_nonneg (s := V) fun v h' => hw v (hv h')
  have hm' := removed_cost m w g h hm hu hj
  have hl := (sum_le_sum_of_subset_of_nonneg hv (fun v h' _ => hw v h')).trans hm'
  rw [abs_le] at hx ⊢
  constructor <;> linarith

end Pattern

end Relative
