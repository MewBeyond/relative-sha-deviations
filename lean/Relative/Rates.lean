import Relative.Mertens
import Relative.Slice

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {a α : κ → ℝ} {T M : ℝ}

theorem log_root (ht : 1 ≤ T) : log T ≤ 2*√T := by
  have hp := zero_lt_one.trans_le ht
  have he := Scale.exp_half_sq (Real.log_nonneg ht)
  rw [exp_log hp] at he
  nlinarith [sqrt_nonneg T, Real.sq_sqrt hp.le,Real.log_nonneg ht]

/-- M majorizes the fixed error in units of sqrt T. -/
def Drift (a α : κ → ℝ) (T M : ℝ) := ∀ i, |a i - α i*T| ≤ M * √T

structure Mertens (a α : κ → ℝ) (T E J : ℝ) : Prop where
  fixed : 0 ≤ E
  loss : 0 ≤ J
  time : 1 ≤ T
  compare : ∀ i, |a i - α i*T| ≤ E + J * log T

namespace Mertens
variable {E J : ℝ} (h : Mertens a α T E J)
include h

omit [Fintype κ] in
theorem drift : Drift a α T (E + 2*J) := by
  intro i
  refine (h.compare i).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (log_root h.time) h.loss
  have h2 := mul_le_mul_of_nonneg_left (one_le_sqrt.mpr h.time) h.fixed
  linarith

end Mertens

omit [Fintype κ] in
theorem band_drift (h : Drift a α T M) (ht : 1 ≤ T) {A : ℝ} (ha : 1 ≤ A)
    (lo : ∀ i, 2 ≤ A * α i) (hi : ∀ i, 2 * α i ≤ A)
    (he : 2*A*M ≤ √T) (i : κ) : Pois.Band A (√T) (a i) := by
  have hm := abs_le.mp (h i)
  have hr := one_le_sqrt.mpr ht
  have hp : 0 < A := by linarith
  have hz : 0 ≤ T := zero_le_one.trans ht
  have hu : 2*(A*M*√T) ≤ T := by
    linarith [Real.sq_sqrt hz,mul_le_mul_of_nonneg_right he (sqrt_nonneg T)]
  refine ⟨ha,hr,?_,?_⟩ <;> rw [Real.sq_sqrt hz]
  · linarith only [mul_le_mul_of_nonneg_right (lo i) hz,
      mul_le_mul_of_nonneg_left hm.1 hp.le,hu,hz]
  have hm' := (abs_nonneg _).trans (h i)
  linarith only [mul_le_mul_of_nonneg_right (hi i) hz,hm.2,hu,
    mul_le_mul_of_nonneg_right ha hm',mul_le_mul_of_nonneg_right ha hz]

theorem band_total (h : ∀ i, Pois.Band M (√T) (a i)) (ht : 0 ≤ T) :
    ∑ i, a i ≤ (Fintype.card κ * M)*T := by
  apply (sum_le_sum (fun i _ => (h i).upper)).trans_eq
  rw [sum_const,nsmul_eq_mul,card_univ,Real.sq_sqrt ht,mul_assoc]

end Relative
