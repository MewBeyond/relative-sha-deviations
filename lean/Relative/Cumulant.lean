import Relative.LogMoment

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω κ ι : Type*} [Fintype κ] [Fintype ι]
    {s : Finset Ω} {X : Ω → ι → ℝ} {B : κ → ι → ℝ} {a : κ → ℝ}
    {H K U Y c C : ℝ} {t y : ι → ℝ} {F : ℝ}

theorem l1_scale (t : ι → ℝ) (z : ℝ) : l1 (z • t) = |z| * l1 t := by
  simp only [l1,Pi.smul_apply,smul_eq_mul,abs_mul,mul_sum]

theorem l1_double (t : ι → ℝ) : l1 ((2:ℝ) • t) = 2*l1 t := by
  rw [l1_scale,abs_of_pos zero_lt_two]

theorem lap_upper (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, exp (test B t i) ≤ U) :
    lap B a t ≤ U * (∑ i, a i) := by
  rw [lap_eq]
  exact (sub_le_self _ (sum_nonneg fun i _ => ha i)).trans (tilt_total _ _ _ hu ha)

theorem lap_floor (B : κ → ι → ℝ) (t) (ha : ∀ i, 0 ≤ a i) :
    -(∑ i, a i) ≤ lap B a t := by
  rw [lap_eq]
  linarith [sum_nonneg (s := univ) (fun i _ => tilt_nn B a t ha i)]

omit [Fintype κ] in
theorem tilt_cap {J : ℝ} (ht : l1 t ≤ F) (hb : ∀ i, ‖B i‖ ≤ J) (hu : exp (F*J) ≤ U) (i) :
    exp (test B t i) ≤ U :=
  (exp_le_exp.mpr (le_of_abs_le (test_bound B t ht hb _))).trans hu

theorem Comparison.curvature (h : Comparison s X B a H K U Y c C)
    (hr : Room a K U) {J E T : ℝ} (ht : l1 t ≤ F)
    (hb : ∀ i, ‖B i‖ ≤ J) (hu : exp (2*F*J) ≤ U) (ha : ∑ i, a i ≤ E*T) :
    logMoment s X ((2:ℝ) • t) - 2*logMoment s X t ≤
      (U+2)*E*T + 3*(logCost c C+2*F*H) := by
  have h1 : l1 t ≤ 2*F := by linarith [l1_nn t]
  have h2 : l1 ((2:ℝ) • t) ≤ 2*F := by rw [l1_double]; linarith
  have hl := (abs_le.mp (h.compact_log_mgf hr h1 hb hu)).1
  have hh := (abs_le.mp (h.compact_log_mgf hr h2 hb hu)).2
  have he := lap_upper h.rates (tilt_cap h2 hb hu)
  have hp := mul_le_mul_of_nonneg_left ha (zero_le_one.trans hr.tilt)
  linarith [lap_floor B t h.rates]

end Relative
