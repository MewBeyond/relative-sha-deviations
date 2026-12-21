import Relative.QuadraticTail

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Benchmark

variable {A R a q : ℝ}

theorem root_scale (h : Pois.Band A R a) : R ≤ A * √a ∧ √a ≤ A * R := by
  have hA := zero_lt_one.trans_le h.one
  have hR := zero_lt_one.trans_le h.scale
  have he : A ≤ A^2 := by nlinarith [h.one]
  constructor
  · have ht := h.lower.trans (mul_le_mul_of_nonneg_right he h.pos.le)
    have hh := sqrt_le_sqrt ht
    rw [sqrt_sq hR.le,sqrt_mul (sq_nonneg A),sqrt_sq hA.le] at hh
    exact hh
  rw [sqrt_le_iff,mul_pow]
  exact ⟨by positivity,h.upper.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))⟩

theorem benchmark_cost (h : Pois.Band A R a) (hq : 1 < q) :
    target q a / (A*(1+log q/2)) ≤
      tailRate column (line a) (arg q) (centre column (line a) (arg q)) R ∧
    tailRate column (line a) (arg q) (centre column (line a) (arg q)) R ≤
      target q a / (log q/2/A) := by
  have hp := positive hq
  obtain ⟨hu,hv⟩ := root_scale h
  have hr := zero_lt_one.trans_le h.scale
  have ha := zero_lt_one.trans_le h.one
  have hx := sqrt_pos_of_pos h.pos
  rw [tailRate,exponent hq,show arg q () = log q/2 from rfl,abs_of_pos hp,target,
    div_div,div_div]
  constructor
  · apply div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hu hp.le,h.scale,hu]
  apply div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_right hv hp.le,ha]

end Benchmark

end Relative
