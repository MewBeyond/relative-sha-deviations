import Relative.Family

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- The rational majorant for the prime-square error, including primes
above the cutoff. The only geometric datum is the degree bound per norm. -/
theorem norm_square {Q : Type} (n : Q → ℕ) {d : ℕ}
    (h : ∀ (s : Finset Q) (j : ℕ), #{p ∈ s | n p = j} ≤ d)
    (s : Finset Q) {N : ℕ} (hN : 0 < N) (hp : ∀ p ∈ s, N < n p) :
    ∑ p ∈ s, (1/(n p:ℝ))^2 ≤ d * (1/(N:ℝ)) := by
  let U := s.sup n + N
  let f (j : ℕ) : ℝ := -(1/(j:ℝ))
  have hv : ∀ p ∈ s, n p - 1 ∈ Ico N U := by
    intro p pq
    have := hp p pq
    have := le_sup (f := n) pq
    unfold U
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  rw [← sum_fiberwise_of_maps_to hv]
  calc
    _ ≤ ∑ j ∈ Ico N U, d * (f (j+1) - f j) := by
      apply sum_le_sum
      intro j hj
      have hj' := (mem_Ico.mp hj).1
      have hpos : 0 < (j:ℝ) := Nat.cast_pos.mpr (hN.trans_le hj')
      have he : s.filter (fun p => n p - 1 = j) = s.filter (fun p => n p = j+1) := by
        refine filter_congr fun p pq => ?_
        have := hp p pq
        omega
      rw [he]
      have h₀ : (1/((j:ℝ)+1))^2 ≤ f (j+1) - f j := by
        unfold f
        rw [Nat.cast_add_one]
        field_simp
        linarith
      have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (h s (j+1)))
        ((sq_nonneg _).trans h₀)
      refine le_trans ?_ h₁
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun p hq => ?_
      rw [(mem_filter.mp hq).2,Nat.cast_add_one]
      exact h₀
    _ ≤ _ := by
      rw [← mul_sum,sum_Ico_sub f (by unfold U; omega)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      unfold f
      linarith [show 0 ≤ 1/(U:ℝ) by positivity]

namespace Family
variable {β Ω Γ κ ι Q : Type}
    (D : Family β Ω Γ κ ι Q)

def BoundedFibres := ∀ (s : Finset Q) (j : ℕ), #{p ∈ s | D.norm p = j} ≤ D.G.base

theorem reciprocal (p) (hp : 0 < D.norm p) :
    exp (-D.g p) = 1/(D.norm p:ℝ) := by
  rw [g,exp_neg,exp_log (by positivity),one_div]

theorem BoundedFibres.tail {D : Family β Ω Γ κ ι Q} (h : D.BoundedFibres)
    (s : Finset Q) {N : ℕ} (hN : 0 < N) (hp : ∀ p ∈ s, N < D.norm p) :
    D.G.k * (∑ p ∈ s, D.w p * exp (-D.g p)) ≤
      (D.G.k^2 * D.G.base) / (N:ℝ) := by
  have hk := D.G.k_pos
  have he : ∑ p ∈ s, D.w p * exp (-D.g p) ≤
      D.G.k * ∑ p ∈ s, (1/(D.norm p:ℝ))^2 := by
    rw [mul_sum]
    refine sum_le_sum fun p hq => ?_
    rw [← D.reciprocal p (hN.trans (hp p hq)),sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (D.weights p).2 (exp_pos _).le
  have ht := he.trans (mul_le_mul_of_nonneg_left (norm_square D.norm h s hN hp) hk.le)
  exact (mul_le_mul_of_nonneg_left ht hk.le).trans_eq (by ring)

theorem BoundedFibres.total {D : Family β Ω Γ κ ι Q} (h : D.BoundedFibres)
    (s : Finset Q) (hp : ∀ p, 1 < D.norm p) :
    ∑ p ∈ s, D.w p ^ 2 ≤ D.G.k^2 * D.G.base := by
  have h₁ := h.tail s (by decide : 0 < (1 : ℕ)) (fun p _ => hp p)
  rw [Nat.cast_one,div_one,mul_sum] at h₁
  refine le_trans (sum_le_sum fun p _ => ?_) h₁
  rw [sq,mul_left_comm D.G.k]
  exact mul_le_mul_of_nonneg_left (D.weights p).2 (D.weights p).1

end Family

end Relative
