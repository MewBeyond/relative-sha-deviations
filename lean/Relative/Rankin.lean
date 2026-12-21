import Relative.Letters

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Letters
variable {P Q κ F : Type*} [AddCommGroup F] (A : Letters P Q κ F)

variable (w : P → ℝ)

def boost (θ y : ℝ) (p : P) : ℝ :=
  harm w A.g p * exp (if A.g p ≤ y then θ * A.g p else 0)

theorem boosted (θ y : ℝ) (s : Finset P) :
    ∏ p ∈ s, A.boost w θ y p =
      (∏ p ∈ s, w p) * exp (-charge A.g s + θ * charge A.g (A.small y s)) := by
  unfold boost
  rw [prod_mul_distrib,harm_prod,← exp_sum,mul_assoc,← exp_add]
  rw [small,charge,charge,sum_filter,mul_sum]
  simp only [mul_ite,mul_zero]

theorem boost_nn (hw : ∀ p, 0 ≤ w p) (θ y : ℝ) (p : P) :
    0 ≤ A.boost w θ y p := mul_nonneg (mul_nonneg (hw p) (exp_pos _).le) (exp_pos _).le

theorem boost_sum (hw : ∀ p, 0 ≤ w p) {θ y : ℝ} (ht : 0 ≤ θ) (hy : 0 ≤ y) :
    ∑ p ∈ A.all, A.boost w θ y p ≤ (∑ p ∈ A.all, harm w A.g p) * exp (θ*y) := by
  rw [sum_mul]
  apply sum_le_sum
  intro p _
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (mul_nonneg (hw p) (exp_pos _).le)
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_left h ht
  · positivity

theorem euler_bound {s : Finset (Finset P)} (f : P → ℝ) (hf : ∀ p, 0 ≤ f p)
    (hs : ∀ t ∈ s, t ⊆ A.all) {a L : ℝ}
    (hp : ∀ t ∈ s, (∏ p ∈ t, w p) ≤ exp a * (∏ p ∈ t, f p))
    (h : ∑ p ∈ A.all, f p ≤ L) :
    (∑ t ∈ s, ∏ p ∈ t, w p) ≤ exp (a+L) := by
  apply (sum_le_sum hp).trans
  rw [← mul_sum,exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply le_trans _ ((Euler.upper A.all f (fun p _ => hf p)).trans (exp_le_exp.mpr h))
  exact sum_le_sum_of_subset_of_nonneg (fun t ht => mem_powerset.mpr (hs t ht))
    (fun t _ _ => prod_nonneg fun p _ => hf p)

theorem tiny_bound (b : F) (z : ℝ) (hw : ∀ p, 0 ≤ w p)
    {L : ℝ} (h : ∑ p ∈ A.all, harm w A.g p ≤ L) :
    (∑ s ∈ A.tiny b z, ∏ p ∈ s, w p) ≤ exp (z/2+L) := by
  refine A.euler_bound w (harm w A.g) (fun p => mul_nonneg (hw p) (exp_pos _).le)
    (fun _ hs => subset (mem_filter.mp hs).1) ?_ h
  intro t ht
  have he : charge A.g t ≤ z/2 := (mem_filter.mp ht).2
  rw [harm_prod,mul_left_comm,← exp_add]
  exact le_mul_of_one_le_right (prod_nonneg fun p _ => hw p) (one_le_exp_iff.mpr (by linarith))

theorem excess_bound (b : F) {y z θ L : ℝ} (hw : ∀ p, 0 ≤ w p)
    (ht : 0 ≤ θ) (hy : 0 ≤ y) (h : ∑ p ∈ A.all, harm w A.g p ≤ L) :
    (∑ s ∈ A.excess b y z, ∏ p ∈ s, w p) ≤ exp (z-θ*z/4 + L * exp (θ*y)) := by
  refine A.euler_bound w (A.boost w θ y) (A.boost_nn w hw θ y)
    (fun _ hs => subset (mem_filter.mp hs).1) ?_
    ((A.boost_sum w hw ht hy).trans (mul_le_mul_of_nonneg_right h (exp_pos _).le))
  intro t ht'
  obtain ⟨hs,hsmall⟩ := mem_filter.mp ht'
  have hc := (mem_feasible.mp hs).2.2
  rw [boosted,mul_left_comm,← exp_add]
  apply le_mul_of_one_le_right (prod_nonneg fun p _ => hw p)
  rw [one_le_exp_iff]
  linarith [mul_le_mul_of_nonneg_left hsmall.le ht]

theorem rankin (b : F) {y z u L : ℝ} (hw : ∀ p, 0 ≤ w p)
    (hu : 1 ≤ u) (hy : 0 < y) (he : z = u*y)
    (h : ∑ p ∈ A.all, harm w A.g p ≤ L) :
    (∑ s ∈ A.excess b y z, ∏ p ∈ s, w p) ≤ exp (z-u*log u/8 + L * √u) := by
  let θ := log u / (2*y)
  have hθ : 0 ≤ θ := div_nonneg (log_nonneg hu) (by positivity)
  have hi : θ*y = log u/2 := by unfold θ; field_simp
  have hc : θ*z/4 = u*log u/8 := by rw [he]; unfold θ; field_simp; ring
  have hr : exp (log u/2) = √u := by
    have ht : exp (log u/2)^2 = u := by
      rw [sq,← exp_add,add_halves,exp_log (by linarith)]
    exact (Real.sqrt_sq (exp_pos _).le).symm.trans (congrArg Real.sqrt ht)
  have h' := A.excess_bound w b (z := z) hw hθ hy.le h
  rw [hc,hi,hr] at h'
  exact h'

end Letters

end Relative
