import Relative.Averages

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Holder
variable {Ω : Type*} {s : Finset Ω} {α β : ℝ}

/-- The logarithmic form of weighted Hölder obtained by centering
the two exponents and applying convexity one term at a time. -/
theorem center (f : Ω → ℝ) {A : ℝ} (h : avg s (fun w => exp (f w)) ≤ exp A) :
    avg s (fun w => exp (f w - A)) ≤ 1 := by
  simp_rw [sub_eq_neg_add,exp_add,avg_mul]
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
  exact h

theorem average (f g h : Ω → ℝ) {A B : ℝ}
    (ha : 0 ≤ α) (hb : 0 ≤ β) (he : α+β = 1)
    (hf : avg s (fun w => exp (f w)) ≤ exp A) (hg : avg s (fun w => exp (g w)) ≤ exp B)
    (hh : ∀ w ∈ s, h w ≤ α * f w + β * g w) :
    avg s (fun w => exp (h w)) ≤ exp (α*A+β*B) := by
  have hp (w) (hw : w ∈ s) :
      exp (h w - (α*A+β*B)) ≤ α * exp (f w - A) + β * exp (g w - B) := by
    have hv := convexOn_exp.2 (Set.mem_univ (f w - A)) (Set.mem_univ (g w - B)) ha hb he
    simp only [smul_eq_mul] at hv
    exact (exp_le_exp.mpr (by linarith [hh w hw])).trans hv
  have hm := avg_mono hp
  rw [avg_add,avg_mul,avg_mul] at hm
  simp_rw [sub_eq_neg_add (h _),exp_add,avg_mul] at hm
  have hu := hm.trans (add_le_add (mul_le_of_le_one_right ha (center f hf))
    (mul_le_of_le_one_right hb (center g hg)))
  rw [exp_neg,he,inv_mul_le_iff₀ (exp_pos _),mul_one] at hu
  exact hu

variable {ι : Type*} [Fintype ι]
theorem logarithm {X Y : Ω → ι → ℝ} {t v : ι → ℝ} (hs : s.Nonempty)
    (g : Ω → ℝ) {B : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (he : α + β = 1)
    (hg : avg s (fun w => exp (g w)) ≤ exp B)
    (hh : ∀ w ∈ s, pair t (X w) ≤ α * pair v (Y w) + β * g w) :
    logMoment s X t ≤ α * logMoment s Y v + β * B := by
  rw [← exp_le_exp,exp_logMoment hs]
  exact average (fun w => pair v (Y w)) g (fun w => pair t (X w))
    ha hb he (exp_logMoment hs Y v).symm.le hg hh

end Holder

end Relative
