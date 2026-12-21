import Relative.Budget
import Relative.FiniteSums

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Euler
variable {P : Type*} (s : Finset P) (w : P → ℝ)

def mass : ℝ := ∑ t ∈ s.powerset, ∏ p ∈ t, w p

theorem factored : mass s w = ∏ p ∈ s, (1 + w p) := by
  simp only [mass,add_comm (1 : ℝ),prod_add_one]

theorem upper (hw : ∀ p ∈ s, 0 ≤ w p) :
    mass s w ≤ exp (∑ p ∈ s, w p) := by
  rw [factored,exp_sum]
  exact prod_le_prod (fun p hp => add_nonneg zero_le_one (hw p hp))
    (fun p _ => by rw [add_comm]; exact add_one_le_exp _)

theorem log_defect {x : ℝ} (hx : 0 ≤ x) :
    x - x^2 ≤ log (1+x) ∧ log (1+x) ≤ x := by
  have h : 0 < 1+x := by positivity
  constructor
  · have e := log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [log_inv] at e
    have hi : (1+x)⁻¹ ≤ 1 - x + x^2 := by
      rw [inv_eq_one_div, div_le_iff₀ h]
      nlinarith [pow_nonneg hx 3]
    linarith
  · linarith [log_le_sub_one_of_pos h]

theorem lower (hw : ∀ p ∈ s, 0 ≤ w p) :
    exp ((∑ p ∈ s, w p) - ∑ p ∈ s, w p ^ 2) ≤ mass s w := by
  rw [factored, ← sum_sub_distrib, exp_sum]
  apply prod_le_prod (fun _ _ => (exp_pos _).le)
  intro p hp
  exact (exp_le_exp.mpr (log_defect (hw p hp)).1).trans_eq
    (exp_log (add_pos_of_pos_of_nonneg one_pos (hw p hp)))

theorem unmarked (f : Finset P → P → ℝ) :
    ∑ t ∈ s.powerset, ∑ p ∈ t, f t p =
      ∑ u ∈ s.powerset, ∑ p ∈ s \ u, f (insert p u) p := by
  let A : Pool P P Unit := ⟨s,id,fun _ => (),fun _ => 1,fun _ => zero_le_one⟩
  have h : A.sets = s.powerset := by
    ext t
    rw [Pool.mem_sets,mem_powerset]
    exact and_iff_left (Function.injective_id.injOn)
  have he (u : Finset P) : A.avail u = s \ u := by
    ext x
    simp [Pool.mem_avail,Pool.fresh,A]
  have hp := A.point f
  simp_rw [h,he] at hp
  exact hp

theorem point_first (g : P → ℝ) (hw : ∀ p, 0 ≤ w p) (hg : ∀ p, 0 ≤ g p) :
    ∑ t ∈ s.powerset, (∏ p ∈ t, w p) * (∑ p ∈ t, g p) ≤
      mass s w * ∑ p ∈ s, w p * g p := by
  conv_lhs => arg 2; ext t; rw [mul_sum]
  rw [unmarked s (fun t p => (∏ q ∈ t, w q) * g p), mass,sum_mul]
  apply sum_le_sum
  intro u _
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := s) (t := u))
    (fun p _ _ => mul_nonneg (prod_nonneg fun q _ => hw q) (mul_nonneg (hw p) (hg p))))
  apply sum_le_sum
  intro p hp
  rw [prod_insert (mem_sdiff.mp hp).2]
  exact le_of_eq (by ring)

theorem retain (g : P → ℝ) (hw : ∀ p, 0 ≤ w p) (hg : ∀ p, 0 ≤ g p)
    {H : ℝ} (hH : 0 < H) (hb : 2 * ∑ p ∈ s, w p * g p ≤ H) :
    mass s w ≤ 2 * ∑ t ∈ s.powerset with ∑ p ∈ t, g p ≤ H, ∏ p ∈ t, w p := by
  have hm : 0 ≤ mass s w := sum_nonneg fun _ _ => prod_nonneg fun p _ => hw p
  have ht := marker s.powerset (fun t => ∏ p ∈ t, w p) (fun t => ∑ p ∈ t, g p)
    (fun _ _ => prod_nonneg fun p _ => hw p) (fun _ _ => sum_nonneg fun p _ => hg p) H
  have hp := point_first s w g hw hg
  apply le_of_mul_le_mul_left _ hH
  unfold mass at *
  linear_combination 2 * ht + 2 * hp + (∑ t ∈ s.powerset, ∏ p ∈ t, w p) * hb

end Euler

end Relative
