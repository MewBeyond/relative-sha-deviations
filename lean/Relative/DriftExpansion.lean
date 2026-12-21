import Relative.Taylor

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {α : κ → ℝ}
  {B : κ → ι → ℝ} {x t : ι → ℝ} {L : ℝ}

def amplitude (B : κ → ι → ℝ) (t : ι → ℝ) := l1 t * width B

theorem amplitude_nn (B : κ → ι → ℝ) (t : ι → ℝ) : 0 ≤ amplitude B t :=
  mul_nonneg (l1_nn _) (width_nn _)

theorem test_amplitude (B : κ → ι → ℝ) (t : ι → ℝ) (i : κ) :
    |test B t i| ≤ amplitude B t := test_bound B t le_rfl
  (fun j => single_le_sum (f := fun i => ‖B i‖) (fun _ _ => norm_nonneg _) (mem_univ j)) i

def cubicCost (B : κ → ι → ℝ) (α : κ → ℝ) (t : ι → ℝ) :=
  ∑ i, α i * |test B t i|^3

def firstCost (B : κ → ι → ℝ) (M : ℝ) (t : ι → ℝ) :=
  Fintype.card κ * M * (exp (amplitude B t)+1)

def secondCost (B : κ → ι → ℝ) (M : ℝ) (t : ι → ℝ) :=
  Fintype.card κ * M * (2*amplitude B t)

variable {T M h : ℝ} {a : κ → ℝ} (hd : Drift a α T M)

include hd

theorem Drift.fixed (B : κ → ι → ℝ) (t : ι → ℝ) :
    |lap B a t - T * lap B α t| ≤ firstCost B M t * √T := by
  have he (i) : |exp (test B t i)-1| ≤ exp (amplitude B t)+1 := by
    have hu := exp_le_exp.mpr (le_of_abs_le (test_amplitude B t i))
    rw [abs_le]
    constructor <;> linarith [exp_pos (test B t i),exp_pos (amplitude B t)]
  exact (lap_error hd (by positivity) he).trans_eq (by unfold firstCost; ring)

theorem Drift.moving (ht : 0 < T) (hh : 0 < h)
    (he : h/√T * amplitude B t ≤ 1) :
    |lap B a ((h/√T) • t) - T * lap B α ((h/√T) • t)| ≤ secondCost B M t * h := by
  have hz : 0 < h/√T := by positivity
  have hx (i) : |exp (test B ((h/√T) • t) i)-1| ≤ 2*(h/√T * amplitude B t) := by
    rw [scale_test]
    have hu : |h / √T * test B t i| ≤ h/√T * amplitude B t := by
      rw [abs_mul,abs_of_pos hz]
      exact mul_le_mul_of_nonneg_left (test_amplitude B t i) hz.le
    exact (exp_linear (hu.trans he)).trans (mul_le_mul_of_nonneg_left hu zero_le_two)
  have hn := amplitude_nn B t
  exact (lap_error hd (by positivity) hx).trans_eq (by unfold secondCost; field_simp)

theorem Drift.expansion (ha : ∀ i, 0 ≤ α i) (ht : 0 < T) (hh : 0 < h)
    (he : h/√T * amplitude B t ≤ 1) :
    |lap B a ((h/√T) • t) - (h/√T)*T*pair t (project B α) - h^2 * quadratic B α t| ≤
      secondCost B M t * h + (h/√T)*h^2 * cubicCost B α t := by
  have hz : 0 < h/√T := by positivity
  have hv (i) : |h/√T * test B t i| ≤ 1 := by
    rw [abs_mul,abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left (test_amplitude B t i) hz.le).trans he
  have hf := mul_le_mul_of_nonneg_left (taylor_lap ha B t hz.le hv) ht.le
  rw [← abs_of_pos ht,← abs_mul,abs_of_pos ht] at hf
  have ha' : T*(h/√T)^2 = h^2 := by rw [div_pow,Real.sq_sqrt ht.le,mul_div_cancel₀ _ ht.ne']
  have hb : T*(h/√T)^3 = (h/√T)*h^2 := by
    rw [pow_succ,← mul_assoc,ha',mul_comm]
  rw [mul_sub,mul_sub,← mul_assoc T ((h/√T)^2),ha',← mul_assoc T ((h/√T)^3),hb] at hf
  have hu := add_le_add (hd.moving ht hh he) hf
  apply le_trans _ hu
  apply le_trans _ (abs_add_le _ _)
  exact le_of_eq (congrArg abs (by ring))

end Relative
