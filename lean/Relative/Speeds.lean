import Relative.Rates
import Relative.Law

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {β Ω ι : Type*} [Fintype ι] {f : Filter β}
  {s : β → Finset Ω} {X : β → Ω → ι → ℝ} {T h b : β → ℝ}

theorem root_top (ht : Tendsto T f atTop) : Tendsto (fun i => √(T i)) f atTop := by
  simp only [sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp ht

theorem square_top (ht : Tendsto h f atTop) : Tendsto (fun i => h i ^ 2) f atTop :=
  (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp ht

theorem log_top (ht : Tendsto T f atTop) : Tendsto (fun i => log (T i)) f atTop :=
  Real.tendsto_log_atTop.comp ht

theorem log_speed (ht : Tendsto T f atTop) :
    Tendsto (fun i => log (T i)/T i) f (𝓝 0) := by
  have hc : Tendsto (fun i => 2 / √(T i)) f (𝓝 0) := tendsto_const_nhds.div_atTop (root_top ht)
  apply squeeze_zero' _ _ hc
  · filter_upwards [ht.eventually_gt_atTop 1] with i hi
    exact div_nonneg (log_pos hi).le (by linarith)
  filter_upwards [ht.eventually_gt_atTop 1] with i hi
  have he : 0 < T i := by linarith
  rw [div_le_div_iff₀ he (sqrt_pos_of_pos he)]
  linarith [sq_sqrt he.le,mul_le_mul_of_nonneg_right (log_root hi.le) (sqrt_nonneg (T i))]

structure Moderate (f : Filter β) (T h : β → ℝ) : Prop where
  time : Tendsto T f atTop
  grows : Tendsto h f atTop
  small : Tendsto (fun i => h i / √(T i)) f (𝓝 0)

namespace Moderate
variable (v : Moderate f T h)
include v

theorem height : Tendsto (fun i => h i * √(T i)) f atTop :=
  v.grows.atTop_mul_atTop₀ (root_top v.time)

theorem log_height :
    Tendsto (fun i => log (T i) / (h i * √(T i))) f (𝓝 0) := by
  have hc : Tendsto (fun i => 2/h i) f (𝓝 0) := tendsto_const_nhds.div_atTop v.grows
  apply squeeze_zero' _ _ hc
  · filter_upwards [v.time.eventually_gt_atTop 1,v.grows.eventually_gt_atTop 0] with i ht hh
    exact div_nonneg (log_pos ht).le (by positivity)
  filter_upwards [v.time.eventually_gt_atTop 1,v.grows.eventually_gt_atTop 0] with i ht hh
  have hp : 0 < T i := by linarith
  rw [div_le_div_iff₀ (by positivity) hh]
  linarith only [mul_le_mul_of_nonneg_left (log_root ht.le) hh.le]

theorem ratio :
    Tendsto (fun i => h i ^ 2 / (h i * √(T i) * log (T i))) f (𝓝 0) := by
  apply (v.small.div_atTop (log_top v.time)).congr'
  filter_upwards [v.time.eventually_gt_atTop 1,v.grows.eventually_gt_atTop 0] with i ht hh
  have hl := log_pos ht
  have hp : 0 < T i := by linarith
  field_simp

end Moderate

end Relative
