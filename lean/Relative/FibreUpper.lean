import Relative.Pointing

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Pool
variable {P Q κ : Type*} (A : Pool P Q κ)

variable [Fintype κ]

theorem coeff_nn (n : κ → ℕ) : 0 ≤ coeff A.rates n := coeff_nonneg A.rates_nn n

theorem mass_upper (n : κ → ℕ) : A.mass n ≤ coeff A.rates n := by
  induction n using counts_induction with
  | base => simp
  | step n c ih =>
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n c : ℝ) + 1)
    rw [mass_bump,coeff_bump]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (A.rates_nn c))
    rw [mul_comm, mass, sum_mul]
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (A.weight_nn s)
    exact sum_le_sum_of_subset_of_nonneg (A.next_sub s c) (fun p _ _ => A.nn p)

def cost (g : P → ℝ) (n : κ → ℕ) (c : κ) : ℝ :=
  ∑ s ∈ A.fibre n, A.weight s * (∑ p ∈ s with A.color p = c, g p)

theorem cost_step (n : κ → ℕ) (c : κ) {g : P → ℝ} (hg : ∀ p, 0 ≤ g p) :
    A.cost g (bump c n) c ≤ coeff A.rates n * ∑ p ∈ A.all, A.w p * g p := by
  have hnp (p : P) := mul_nonneg (A.nn p) (hg p)
  rw [cost,point_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (A.mass_upper n)
    (sum_nonneg (fun p _ => hnp p)))
  rw [mass,sum_mul]
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (A.weight_nn s)
  exact sum_le_sum_of_subset_of_nonneg (fun p hp =>
    (mem_batch.mp (A.next_sub s c hp)).1) (fun p _ _ => hnp p)

omit [Fintype κ] in
theorem cost_zero {n : κ → ℕ} {c : κ} (h : n c = 0) (g : P → ℝ) :
    A.cost g n c = 0 := by
  apply sum_eq_zero
  intro s hs
  have he : (s.filter (fun p => A.color p = c)) = ∅ := by
    apply card_eq_zero.mp
    change A.count s c = 0
    rw [(mem_fibre.mp hs).2,h]
  rw [he, sum_empty,mul_zero]

theorem rate_cost (n : κ → ℕ) (c : κ) {g : P → ℝ} (hg : ∀ p, 0 ≤ g p) :
    A.rates c * A.cost g n c ≤
      (n c : ℝ) * coeff A.rates n * ∑ p ∈ A.all, A.w p * g p := by
  by_cases hc : n c = 0
  · simp [A.cost_zero hc,hc]
  obtain ⟨m,rfl⟩ := unbump (Nat.pos_of_ne_zero hc)
  rw [bump_self,Nat.cast_add,Nat.cast_one,coeff_bump,mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.cost_step m c hg) (A.rates_nn c)

theorem budget (n : κ → ℕ) {g : P → ℝ} (hg : ∀ p, 0 ≤ g p)
    {α : ℝ} (hα : ∀ c, α ≤ A.rates c) :
    α * (∑ s ∈ A.fibre n, A.weight s * ∑ p ∈ s, g p) ≤
      (total n : ℝ) * coeff A.rates n * ∑ p ∈ A.all, A.w p * g p := by
  have he : (∑ s ∈ A.fibre n, A.weight s * ∑ p ∈ s, g p) = ∑ c, A.cost g n c := by
    unfold cost
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [← mul_sum, sum_fiberwise s A.color g]
  rw [he,total,Nat.cast_sum,mul_sum,sum_mul,sum_mul]
  refine sum_le_sum fun c _ => le_trans ?_ (A.rate_cost n c hg)
  exact mul_le_mul_of_nonneg_right (hα c) (sum_nonneg fun s _ =>
    mul_nonneg (A.weight_nn s) (sum_nonneg (fun p _ => hg p)))

end Pool

end Relative
