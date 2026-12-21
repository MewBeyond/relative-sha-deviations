import Relative.Poisson
import Relative.FiniteSums

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Pois
variable {κ : Type*} [Fintype κ]

def previous (c : κ) (n : κ → ℕ) : κ → ℕ :=
  fun i => n i - if i = c then 1 else 0

omit [Fintype κ] in
theorem retract (c : κ) (n : κ → ℕ) (h : 0 < n c) :
    bump c (previous c n) = n := by
  obtain ⟨m,rfl⟩ := unbump h
  funext i
  simp [previous,bump]

theorem first_marginal {a : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (s : Finset (κ → ℕ)) (c : κ) :
    ∑ n ∈ s, coeff a n * n c ≤ a c * exp (∑ i, a i) := by
  let V := s.filter fun n => 0 < n c
  have he : ∑ n ∈ V, coeff a n * n c = ∑ n ∈ s, coeff a n * n c := by
    apply sum_filter_of_ne
    intro n _ h
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero] at h
    exact h rfl
  rw [← he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (coeff_sum ha (V.image (previous c))) (ha c))
  rw [mul_sum]
  refine pack _ _ (previous c) _ _ (fun x hx => mem_image_of_mem _ hx) ?_ ?_
    (fun n _ => mul_nonneg (ha c) (coeff_nonneg ha _))
  · intro x hx y hy h
    exact (retract c x (mem_filter.mp hx).2).symm.trans
      ((congrArg (bump c) h).trans (retract c y (mem_filter.mp hy).2))
  · intro n hn
    have hn' := retract c n (mem_filter.mp hn).2
    have ht := coeff_bump a (previous c n) c
    have hi : (previous c n c : ℝ) + 1 = (n c : ℝ) := by
      exact_mod_cast (bump_self c (previous c n)).symm.trans (congrFun hn' c)
    rw [hn',hi,mul_comm] at ht
    exact ht.le

theorem first {a : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (s : Finset (κ → ℕ)) :
    ∑ n ∈ s, coeff a n * total n ≤ (∑ i, a i) * exp (∑ i, a i) := by
  simp only [total,Nat.cast_sum,mul_sum]
  rw [sum_comm,sum_mul]
  exact sum_le_sum fun c _ => first_marginal ha s c

theorem truncated {a : κ → ℝ} (ha : ∀ i, 0 ≤ a i) {K : ℝ} (hk : 0 < K)
    (h : 2 * ∑ i, a i ≤ K) :
    ∃ W : Finset (κ → ℕ), (∀ n ∈ W, (total n : ℝ) ≤ K) ∧
      exp (∑ i, a i) ≤ 4 * ∑ n ∈ W, coeff a n := by
  obtain ⟨s,hs⟩ := approach a
  have he := marker s (coeff a) (fun n => (total n : ℝ))
    (fun n _ => coeff_nonneg ha n) (fun n _ => Nat.cast_nonneg _) K
  refine ⟨s.filter (fun n => (total n : ℝ) ≤ K),fun _ hx => (mem_filter.mp hx).2,?_⟩
  apply le_of_mul_le_mul_left _ hk
  linarith only [he,first ha s,mul_le_mul_of_nonneg_right h (exp_pos (∑ i, a i)).le,
    mul_le_mul_of_nonneg_left hs hk.le]

end Pois

end Relative
