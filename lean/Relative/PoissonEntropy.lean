import Relative.PoissonMode
import Relative.Stirling

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- Relative Poisson entropy, with the continuous value a at zero. -/
def entropy (a x : ℝ) := x * log (x/a) - x + a

@[simp] theorem entropy_zero (a : ℝ) : entropy a 0 = a := by simp [entropy]

theorem entropy_nn {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : 0 ≤ entropy a x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h,entropy_zero]; exact ha.le
  have he := log_le_sub_one_of_pos (div_pos ha h)
  rw [log_div ha.ne' h.ne'] at he
  have hr := mul_le_mul_of_nonneg_right he h.le
  rw [sub_mul (a/x),div_mul_cancel₀ _ h.ne'] at hr
  rw [entropy,log_div h.ne' ha.ne']
  linarith

theorem entropy_upper {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    entropy a x ≤ (x-a)^2/a := by
  rcases hx.eq_or_lt with h | h
  · rw [← h,entropy_zero]
    exact le_of_eq (by field_simp; ring)
  have he := log_le_sub_one_of_pos (div_pos h ha)
  calc
    _ ≤ x * (x/a-1) - x + a := by unfold entropy; gcongr
    _ = _ := by field_simp; ring

namespace Pois

theorem log_atom {a : ℝ} {n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    log (√(n:ℝ) * atom a n) = -Stirling.error n - entropy a n := by
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := atom_pos ha n
  rw [log_mul (by positivity) h.ne',Real.log_sqrt hx.le,atom,log_mul (exp_pos _).ne'
    (by positivity),log_exp,log_div (by positivity) (by positivity),log_pow,
    Stirling.error,entropy,log_div hx.ne' ha.ne']
  ring

theorem atom_exponential {a : ℝ} {n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    exp (-(1+(n-a)^2/a)) ≤ √(n:ℝ) * atom a n ∧ √(n:ℝ) * atom a n ≤ 1 := by
  have h : 0 < √(n:ℝ) * atom a n := mul_pos (by positivity) (atom_pos ha _)
  rw [← log_le_log_iff (exp_pos _) h,log_exp,← log_le_log_iff h one_pos,log_one,log_atom ha hn]
  constructor <;> linarith [Stirling.bounds hn,entropy_nn ha (Nat.cast_nonneg n),
    entropy_upper ha (Nat.cast_nonneg n)]

end Pois

end Relative
