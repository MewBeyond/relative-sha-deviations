import Relative.Euler

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {P : Type*}

/-- The norm cutoff is expressed on the logarithmic scale. -/
def charge (g : P → ℝ) (s : Finset P) : ℝ := ∑ p ∈ s, g p

def harm (w g : P → ℝ) (p : P) : ℝ := w p * exp (-g p)

theorem charge_insert {s : Finset P} {p : P} (g : P → ℝ) (hp : p ∉ s) :
    charge g (insert p s) = g p + charge g s := sum_insert hp

theorem charge_split {s : Finset P} {p : P} (g : P → ℝ) (hp : p ∈ s) :
    charge g s = g p + charge g (s.erase p) := by
  simpa only [insert_erase hp] using charge_insert g (notMem_erase p s)

theorem harm_prod (s : Finset P) (w g : P → ℝ) :
    ∏ p ∈ s, harm w g p = (∏ p ∈ s, w p) * exp (-charge g s) := by
  simp only [charge,harm,prod_mul_distrib,← exp_sum,sum_neg_distrib]

namespace Euler
variable {P : Type*} (s : Finset P) (w g : P → ℝ)

def box (z : ℝ) : Finset (Finset P) := s.powerset.filter (fun t => charge g t ≤ z)

def tally (z : ℝ) : ℝ := ∑ t ∈ box s g z, ∏ p ∈ t, w p

theorem log_pointed {C : ℝ} (z : ℝ) (hw : ∀ p, 0 ≤ w p) (hg : ∀ p, 0 ≤ g p)
    (h : ∀ u : ℝ, ∑ p ∈ s with g p ≤ u, w p * g p ≤ C * exp u) :
    ∑ t ∈ box s g z, (∏ p ∈ t, w p) * charge g t ≤
      C * exp z * mass s (harm w g) := by
  let f (t : Finset P) (p : P) := if charge g t ≤ z then (∏ q ∈ t, w q) * g p else 0
  have he : (∑ t ∈ box s g z, (∏ p ∈ t, w p) * charge g t) =
      ∑ t ∈ s.powerset, ∑ p ∈ t, f t p := by
    simp only [box,sum_filter,f,sum_ite_irrel,charge,mul_sum,sum_const_zero]
  rw [he,unmarked,mass,mul_sum]
  apply sum_le_sum
  intro t _
  have hw' : 0 ≤ ∏ p ∈ t, w p := prod_nonneg (fun p _ => hw p)
  calc
    _ = (∏ q ∈ t, w q) * (∑ p ∈ s \ t with g p ≤ z - charge g t, w p * g p) := by
      rw [sum_filter,mul_sum]
      apply sum_congr rfl
      intro p hp
      have hn := (mem_sdiff.mp hp).2
      unfold f
      simp only [charge_insert g hn,prod_insert hn,le_sub_iff_add_le,mul_ite,mul_zero]
      congr 1
      ring
    _ ≤ (∏ q ∈ t, w q) * (C * exp (z - charge g t)) := by
      apply mul_le_mul_of_nonneg_left _ hw'
      refine le_trans ?_ (h _)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sdiff_subset)
        (fun p _ _ => mul_nonneg (hw p) (hg p))
    _ = _ := by rw [harm_prod,sub_eq_add_neg,exp_add]; ring

theorem log_slack (z : ℝ) (hw : ∀ p, 0 ≤ w p) :
    ∑ t ∈ box s g z, (∏ p ∈ t, w p) * (z - charge g t) ≤
      exp z * mass s (harm w g) := by
  rw [mass,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show box s g z ⊆ s.powerset from filter_subset _ _) (fun t _ _ =>
      mul_nonneg (exp_pos _).le (prod_nonneg fun p _ => mul_nonneg (hw p) (exp_pos _).le)))
  apply sum_le_sum
  intro t _
  change _ ≤ exp z * ∏ i ∈ t, harm w g i
  rw [harm_prod, ← mul_assoc, mul_comm (exp z) _, mul_assoc, ← exp_add, ← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (z - charge g t)])
    (prod_nonneg fun p _ => hw p)

theorem upper_box {C : ℝ} (z : ℝ) (hw : ∀ p, 0 ≤ w p) (hg : ∀ p, 0 ≤ g p)
    (hc : 0 ≤ C)
    (h : ∀ u : ℝ, ∑ p ∈ s with g p ≤ u, w p * g p ≤ C * exp u) :
    z * tally s w g z ≤ (C + 1) * exp z * exp (∑ p ∈ s, harm w g p) := by
  have he : z * tally s w g z = (∑ t ∈ box s g z, (∏ p ∈ t, w p) * charge g t) +
      ∑ t ∈ box s g z, (∏ p ∈ t, w p) * (z - charge g t) := by
    rw [tally,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  refine (add_le_add (log_pointed s w g z hw hg h) (log_slack s w g z hw)).trans ?_
  rw [← add_mul, ← add_one_mul]
  exact mul_le_mul_of_nonneg_left (upper s _ (fun p _ =>
    mul_nonneg (hw p) (exp_pos _).le)) (by positivity)

end Euler

end Relative
