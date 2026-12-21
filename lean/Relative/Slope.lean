import Relative.ClassDeviation

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Scalar
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
    {B : κ → ι → ℝ} {α : κ → ℝ} {j : ι} {q t L : ℝ}

/-- Change only the j-th parameter in the joint cumulant. -/
def slope (B : κ → ι → ℝ) (α : κ → ℝ) (j : ι) (t : ℝ) :=
  centre B α (t • axis j) j

def cost (B : κ → ι → ℝ) (α : κ → ℝ) (j : ι) (t : ℝ) :=
  t * slope B α j t - lap B α (t • axis j)

theorem slope_eq (B : κ → ι → ℝ) (α : κ → ℝ) (j : ι) (t : ℝ) :
    slope B α j t = ∑ i, α i * exp (t*B i j) * B i j := by
  simp only [slope,centre,project_apply,tilt,test,pair_smul_left,pair_axis]

theorem at_zero : slope B α j 0 = project B α j := by simp [slope,centre]

theorem cont : Continuous (slope B α j) := by
  simp_rw [funext (slope_eq B α j)]
  exact continuous_finset_sum _ fun i _ =>
    (continuous_const.mul (Real.continuous_exp.comp (continuous_id'.mul continuous_const))).mul
      continuous_const

theorem cost_cont : Continuous (cost B α j) :=
  (continuous_id'.mul cont).sub
    ((smooth_lap B α).cont.comp (continuous_id'.smul continuous_const))

theorem left_limit (h : ∀ c, 0 ≤ B c j) :
    Tendsto (slope B α j) atBot (𝓝 0) := by
  have hu c : Tendsto (fun r : ℝ => α c * exp (r*B c j) * B c j) atBot (𝓝 0) := by
    rcases (h c).eq_or_lt with he|he
    · simp [← he]
    have hi := Real.tendsto_exp_atBot.comp
      (Tendsto.atBot_mul_const he (tendsto_id (α := ℝ)))
    simpa [Function.comp_def] using (hi.const_mul (α c)).mul_const (B c j)
  rw [funext (slope_eq B α j)]
  simpa using tendsto_finset_sum univ (a := fun _ => (0:ℝ)) (fun c _ => hu c)

theorem increasing (h : ∀ c, 0 ≤ B c j) (hp : ∃ c, 0 < B c j)
    (ha : ∀ i, 0 < α i) : StrictMono (slope B α j) := by
  intro x y he
  rw [slope_eq,slope_eq]
  refine sum_lt_sum (fun c _ => ?_) ?_
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right he.le
        (h c))) (ha c).le) (h c)
  obtain ⟨c,hc⟩ := hp
  exact ⟨c,mem_univ _,mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_pos_right he hc)) (ha c)) hc⟩

theorem solve (h : ∀ c, 0 ≤ B c j) (hq : 0 < q) (hu : q < project B α j) :
    ∃ t < 0, slope B α j t = q := by
  obtain ⟨a,ha,hl⟩ := (((left_limit (α := α) h).eventually_lt_const hq).and
    (eventually_lt_atBot 0)).exists
  rw [← at_zero] at hu
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hl.le cont.continuousOn
    (show q ∈ Set.Icc (slope B α j a) (slope B α j 0) from ⟨ha.le,hu.le⟩)
  exact ⟨t,lt_of_le_of_ne ht.2 (by rintro rfl; exact (hu.ne he.symm)),he⟩

end Scalar

end Relative
