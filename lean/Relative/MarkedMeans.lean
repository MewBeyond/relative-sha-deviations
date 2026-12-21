import Relative.OrbitLoss

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Orbits

variable {ι Ω : Type} [Fintype ι] (n : ι → ℕ) (x : Ω → ι → ℝ)
    {s : Finset Ω} {T E : ℝ} {j : ι}

def length (n : ι → ℕ) : ℝ := ∑ i ∈ used n, (n i:ℝ)

theorem length_pos (hj : j ∈ used n) : 1 ≤ length n := by
  have h : 1 ≤ n j := (mem_filter.mp hj).2
  exact (show 1 ≤ (n j:ℝ) by exact_mod_cast h).trans
    (single_le_sum (fun i _ => Nat.cast_nonneg (n i)) hj)

theorem all_pos (hs : s.Nonempty) (hx : ∀ w ∈ s, ∀ j, 1 ≤ x w j) :
    0 < avg s (fun w => all n (x w)) :=
  avg_pos hs (fun w hw => prod_pos fun k _ => pow_pos (zero_lt_one.trans_le (hx w hw k)) _)

theorem marked_scale (hs : s.Nonempty) (hx : ∀ w ∈ s, ∀ k, 1 ≤ x w k)
    (a : ι → ℕ) (hj : j ∈ used n) (hm : ∀ k ∈ used n, a k ≤ a j)
    (ht : 0 ≤ T) (hh : ∀ k ∈ used n,
      |log (avg s (fun w => all (drop n k) (x w))) - T * a k| ≤ E) :
    0 < avg s (fun w => omitted n (x w)) ∧
    |log (avg s (fun w => omitted n (x w))) - T * a j| ≤ E + log (length n) := by
  have h₀ := length_pos n hj
  have hp (k) := all_pos (drop n k) x hs hx
  have h₁ : avg s (fun w => all (drop n j) (x w)) ≤ avg s (fun w => omitted n (x w)) :=
    avg_mono fun w hw => point_low n (hx w hw) hj
  have h₂ : avg s (fun w => omitted n (x w)) ≤ length n * exp (T * a j + E) := by
    apply le_trans (avg_mono (s := s) fun w hw => point_high n (hx w hw))
    rw [avg_sum s (used n) (fun k w => (n k:ℝ) * all (drop n k) (x w)),length,sum_mul]
    refine sum_le_sum fun k hk => ?_
    rw [avg_mul]
    refine mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (hp k)).mp ?_) (Nat.cast_nonneg _)
    linarith [(abs_le.mp (hh k hk)).2,
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm k hk) : (a k:ℝ) ≤ a j) ht]
  have hp' := (hp j).trans_le h₁
  have hu := Real.log_le_log hp' h₂
  rw [Real.log_mul (zero_lt_one.trans_le h₀).ne' (exp_pos _).ne',log_exp] at hu
  refine ⟨hp',abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [(abs_le.mp (hh j hj)).1, log_nonneg h₀, Real.log_le_log (hp j) h₁]
  linarith

end Orbits

end Relative
