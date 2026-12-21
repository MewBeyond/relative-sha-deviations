import Relative.ClassLaplace
import Relative.Covariance

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {α : κ → ℝ}
  {B : κ → ι → ℝ} {x t : ι → ℝ} {L : ℝ}

theorem exp_cubic {x : ℝ} (h : |x| ≤ 1) :
    |exp x - x - 1 - x^2/2| ≤ |x|^3 := by
  have hh := exp_bound h (show (0:ℕ)<3 by norm_num)
  norm_num [sum_range_succ,Nat.factorial] at hh
  apply le_trans _ (show |x|^3 * (2/9) ≤ |x|^3 from
    mul_le_of_le_one_right (by positivity) (by norm_num))
  convert hh using 1
  ring_nf

theorem exp_linear {x : ℝ} (h : |x| ≤ 1) : |exp x - 1| ≤ 2*|x| := by
  have he := exp_bound h (show (0:ℕ)<1 by norm_num)
  norm_num [sum_range_succ] at he
  linarith

omit [Fintype κ] in
theorem scale_test (B : κ → ι → ℝ) (t : ι → ℝ) (z : ℝ) (i) :
    test B (z • t) i = z * test B t i := pair_smul_left _ _ _

theorem taylor_lap (ha : ∀ i, 0 ≤ α i) (B : κ → ι → ℝ) (t : ι → ℝ)
    {z : ℝ} (hz : 0 ≤ z) (ht : ∀ i, |z * test B t i| ≤ 1) :
    |lap B α (z • t) - z * pair t (project B α) - z^2 * quadratic B α t| ≤
      z^3 * ∑ i, α i * |test B t i|^3 := by
  rw [lap,pair_project,quadratic,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [scale_test,show pair t (B i) = test B t i from rfl]
  have he := mul_le_mul_of_nonneg_left (exp_cubic (ht i)) (ha i)
  rw [← abs_of_nonneg (ha i),← abs_mul,abs_mul z,abs_of_nonneg hz] at he
  rw [abs_of_nonneg (ha i)] at he
  convert he using 1 <;> ring_nf

end Relative
