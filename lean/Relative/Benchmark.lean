import Relative.TailLower
import Relative.Configuration

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Benchmark

def column : Unit → Unit → ℝ := fun _ => line 2
def arg (q : ℝ) := line (log q / 2)

theorem positive {q : ℝ} (hq : 1 < q) : 0 < log q / 2 := by
  have he := log_pos hq
  positivity

theorem sign {q : ℝ} (hq : 1 < q) : Directed 1 (arg q) :=
  ⟨Or.inl rfl, by rw [one_mul]; exact (positive hq).le⟩

theorem tilt_eq {q : ℝ} (hq : 1 < q) (a : ℝ) :
    tilt column (line a) (arg q) = line (a*q) := by
  have h0 : 0 < q := by linarith
  funext i
  simp [tilt,test,pair_line,column,arg,line,exp_log h0]

theorem mean {q : ℝ} (hq : 1 < q) (a : ℝ) :
    centre column (line a) (arg q) = line (2*q*a) := by
  rw [centre,tilt_eq hq]
  funext i
  rw [project_apply]
  simp [column,line]
  ring

theorem exponent {q : ℝ} (hq : 1 < q) (a : ℝ) :
    lap column (line a) (arg q) - pair (arg q) (centre column (line a) (arg q)) =
      -a * (1-q+q*log q) := by
  rw [lap_eq,tilt_eq hq,mean hq,pair_line]
  simp [arg,line]
  ring

theorem pattern {P : Type*} (m : Finset P) (w : P → ℝ) (j : ℕ) {X : ℝ}
    (hw : ∀ p ∈ m, 0 ≤ w p) (hp : ∀ p ∈ m, w p ≤ 1/X) :
    exp (-(m.card : ℝ)/X) * ((2:ℝ)^m.card)⁻¹ ≤
      Pattern.factor m w 1 (log 2) m.card j ∧
    Pattern.factor m w 1 (log 2) m.card j ≤ ((2:ℝ)^m.card)⁻¹ := by
  have he := sum_le_sum (s := m) (fun p hm => (Euler.log_defect (hw p hm)).2.trans (hp p hm))
  rw [sum_const,nsmul_eq_mul] at he
  have hn : 0 ≤ ∑ p ∈ m, log (1+w p) :=
    sum_nonneg (fun p hm => log_nonneg (le_add_of_nonneg_right (hw p hm)))
  have ht := Pattern.positive m w hw (show (0:ℝ)<1 by norm_num) (log 2) m.card j
  rw [← log_le_log_iff (by positivity) ht,← log_le_log_iff ht (by positivity),
    log_mul (by positivity) (by positivity),Pattern.log_factor _ _ hw zero_lt_one,log_inv,
    log_pow,log_exp,log_one]
  rw [div_eq_mul_inv] at he ⊢
  constructor <;> linarith

theorem counts :
    (1:ℝ)/6 * (3+2) = 5/6 ∧ (1:ℝ)/6 * (3+2^2) = 7/6 ∧
    (2:ℝ)/48 * (8+2) = 5/12 ∧ (2:ℝ)/48 * (8+2^2) = 1/2 := by norm_num

end Benchmark

end Relative
