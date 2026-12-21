import Relative.Append

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Completion

/-- The test function in R is u ↦ w (1+u), with mass I. Only its
pointwise properties are needed for the unsmoothing argument. -/
structure Bump where
  w : ℝ → ℝ
  I : ℝ
  positive : 0 < I
  small : I ≤ 1
  nn : ∀ x, 0 ≤ w x
  bound : ∀ x, w x ≤ 1
  support : ∀ x, w x ≠ 0 → 1 < x ∧ x < 2
  plateau : ∀ x, 5/4 ≤ x → x ≤ 7/4 → w x = 1

variable {P : Type*} (B : Bump) (r : Finset P) (g : P → ℝ)

def smooth (y : ℝ) := ∑ p ∈ r, B.w (exp (g p) / y) * g p
def rough (a : ℝ) := ∑ p ∈ shell r g a, g p

theorem shell_norm {p : P} {a : ℝ} :
    p ∈ shell r g a ↔ p ∈ r ∧ exp a / 2 < exp (g p) ∧ exp (g p) ≤ exp a := by
  rw [mem_shell,← exp_lt_exp (x := a - log 2),exp_sub,exp_log (by norm_num : (0:ℝ)<2),
    exp_le_exp]

theorem minorant (hg : ∀ p, 0 ≤ g p) (a : ℝ) :
    smooth B r g (exp a / 2) ≤ rough r g a := by
  unfold smooth rough shell
  rw [sum_filter]
  refine sum_le_sum fun p hp => ?_
  by_cases h : B.w (exp (g p) / (exp a/2)) = 0
  · rw [h,zero_mul]
    exact ite_nonneg (hg p) le_rfl
  · have ht := B.support _ h
    have h0 : 0 < exp a / 2 := by positivity
    rw [lt_div_iff₀ h0,div_lt_iff₀ h0] at ht
    have hm : p ∈ shell r g a :=
      (shell_norm r g).mpr ⟨hp,by linarith,by linarith⟩
    rw [if_pos (mem_shell.mp hm).2]
    exact mul_le_of_le_one_left (hg p) (B.bound _)

theorem cover {a x : ℝ} (ha : 0 < a) (hx : a/2 < x) (hu : x ≤ a) :
    1 ≤ B.w (x / (2*a/5)) + B.w (x / (a/2)) + B.w (x / (3*a/5)) := by
  have h1 := B.nn (x / (2*a/5))
  have h2 := B.nn (x / (a/2))
  have h3 := B.nn (x / (3*a/5))
  by_cases hl : 10*x ≤ 7*a
  · have he : B.w (x / (2*a/5)) = 1 := B.plateau _
      ((le_div_iff₀ (by positivity)).mpr (by linarith))
      ((div_le_iff₀ (by positivity)).mpr (by linarith))
    linarith
  by_cases hr : 8*x ≤ 7*a
  · have he : B.w (x / (a/2)) = 1 := B.plateau _
      ((le_div_iff₀ (by positivity)).mpr (by linarith))
      ((div_le_iff₀ (by positivity)).mpr (by linarith))
    linarith
  have he : B.w (x / (3*a/5)) = 1 := B.plateau _
    ((le_div_iff₀ (by positivity)).mpr (by linarith))
    ((div_le_iff₀ (by positivity)).mpr (by linarith))
  linarith

theorem majorant (hg : ∀ p, 0 ≤ g p) (a : ℝ) :
    rough r g a ≤ smooth B r g (2 * exp a / 5) + smooth B r g (exp a / 2)
      + smooth B r g (3 * exp a / 5) := by
  have h : rough r g a = ∑ p ∈ r,
      if exp a / 2 < exp (g p) ∧ exp (g p) ≤ exp a then g p else 0 := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    rw [shell_norm,mem_filter]
  unfold smooth
  rw [h,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← add_mul,← add_mul]
  split
  · rename_i he
    exact le_mul_of_one_le_left (hg p) (cover B (exp_pos _) he.1 he.2)
  · exact mul_nonneg (add_nonneg (add_nonneg (B.nn _) (B.nn _)) (B.nn _)) (hg p)

end Completion

end Relative
