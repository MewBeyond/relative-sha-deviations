import Relative.ClassRates
import Relative.RankLoss

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {a α : κ → ℝ} {T M : ℝ}

variable {B : κ → ι → ℝ} {t : ι → ℝ} {Γ : Type*} [Fintype Γ] {E J U : ℝ}

theorem class_lap (cl : Γ → κ) (u : ℝ) (B : κ → ι → ℝ) (t : ι → ℝ) :
    lap B (classRate cl u) t = lap (B ∘ cl) (fun _ => u) t :=
  class_sum cl u (fun i => exp (test B t i)-1)

omit [Fintype ι] in
theorem class_project (cl : Γ → κ) (u : ℝ) (B : κ → ι → ℝ) :
    project B (classRate cl u) = project (B ∘ cl) (fun _ => u) := by
  funext i
  rw [project_apply,project_apply]
  exact class_sum cl u (fun c => B c i)

theorem lap_sub (B : κ → ι → ℝ) (a α : κ → ℝ) (t : ι → ℝ) (T : ℝ) :
    lap B a t - T * lap B α t =
      ∑ i, (a i - α i*T) * (exp (test B t i)-1) := by
  simp only [lap,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem lap_error {X : ℝ} (h : ∀ i, |a i - α i*T| ≤ M)
    (hx : 0 ≤ X) (he : ∀ i, |exp (test B t i)-1| ≤ X) :
    |lap B a t - T * lap B α t| ≤ Fintype.card κ * (M*X) := by
  rw [lap_sub,← card_univ,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (h i) hx)

theorem Mertens.lap (h : Mertens a α T E J)
    (hu : 0 ≤ U) (hc : ∀ i, exp (test B t i) ≤ U) :
    |Relative.lap B a t - T * Relative.lap B α t| ≤
      Fintype.card κ * ((E+J*log T)*(U+1)) := by
  refine lap_error h.compare (by positivity) (fun i => ?_)
  rw [abs_le]
  constructor <;> linarith [hc i,exp_pos (test B t i)]

theorem Mertens.compact (ht : 1 < T) (h : Mertens a α T E J) (hu : 0 ≤ U)
    (hc : ∀ i, exp (test B t i) ≤ U) :
    |Relative.lap B a t - T * Relative.lap B α t| ≤
      (Fintype.card κ * (E+4*J)*(U+1)) * T / log T := by
  have hl := log_pos ht
  have he := Scale.exp_half_sq hl.le
  rw [exp_log (by linarith)] at he
  have he' : (E+J*log T) * log T ≤ (E+4*J)*T := by
    linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (show 0<T by linarith)) h.fixed,h.fixed,mul_le_mul_of_nonneg_left he h.loss]
  apply (h.lap hu hc).trans
  rw [le_div_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_left he'
    (show 0 ≤ (Fintype.card κ:ℝ)*(U+1) by positivity)]

end Relative
