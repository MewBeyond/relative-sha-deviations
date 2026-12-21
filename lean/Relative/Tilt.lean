import Relative.PoissonCut
import Relative.Distance

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

def test (B : κ → ι → ℝ) (t : ι → ℝ) : κ → ℝ := fun i => pair t (B i)

def tilt (B : κ → ι → ℝ) (a : κ → ℝ) (t : ι → ℝ) : κ → ℝ :=
  fun i => a i * exp (test B t i)

def lap (B : κ → ι → ℝ) (a : κ → ℝ) (t : ι → ℝ) : ℝ :=
  ∑ i, a i * (exp (test B t i) - 1)

def centre (B : κ → ι → ℝ) (a : κ → ℝ) (t : ι → ℝ) :=
  project B (tilt B a t)

variable (B : κ → ι → ℝ) (a : κ → ℝ) (t : ι → ℝ)

omit [Fintype κ] in
@[simp] theorem test_zero : test B 0 = 0 := funext fun _ => zero_pair _
omit [Fintype κ] in
@[simp] theorem tilt_zero : tilt B a 0 = a := by funext i; simp [tilt]
@[simp] theorem lap_zero : lap B a 0 = 0 := by simp [lap]

theorem lap_eq : lap B a t = (∑ i, tilt B a t i) - ∑ i, a i := by
  simp only [lap,tilt,mul_sub,mul_one,sum_sub_distrib]

theorem tilt_pair (n : κ → ℕ) :
    localTilt (test B t) n = exp (pair t (grid B n)) := by
  rw [grid,pair_project]
  rfl

theorem coeff_exp (n : κ → ℕ) :
    coeff a n * exp (pair t (grid B n)) = coeff (tilt B a t) n := by
  rw [← tilt_pair]
  exact (coeff_tilt _ _ _).symm

theorem change_law (n : κ → ℕ) :
    coeff a n = exp ((∑ i, tilt B a t i) - pair t (grid B n)) * Pois.mass (tilt B a t) n := by
  rw [Pois.factor,← coeff_exp,← mul_assoc,← exp_add,mul_left_comm,← exp_add]
  ring_nf
  simp

omit [Fintype κ] in
theorem tilt_nn (ha : ∀ i, 0 ≤ a i) (i) : 0 ≤ tilt B a t i := mul_nonneg (ha i) (exp_pos _).le

omit [Fintype κ] in
theorem test_bound {D J : ℝ} (ht : l1 t ≤ D) (hb : ∀ i, ‖B i‖ ≤ J) (i) :
    |test B t i| ≤ D * J :=
  (pair_norm t (B i)).trans (mul_le_mul ht (hb i) (norm_nonneg _) ((l1_nn _).trans ht))

theorem tilt_total {U : ℝ} (hu : ∀ i, exp (test B t i) ≤ U) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, tilt B a t i ≤ U * ∑ i, a i := by
  rw [mul_comm,sum_mul]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hu i) (ha i))

end Relative
