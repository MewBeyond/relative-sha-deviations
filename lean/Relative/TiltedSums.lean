import Relative.Tilt
import Relative.Averages
import Relative.Comparison

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

theorem shifted_sum (B : κ → ι → ℝ) (a : κ → ℝ) (t : ι → ℝ)
    (g : (κ → ℕ) → ℝ) (W : Finset (κ → ℕ)) (r : ℝ) :
    ∑ n ∈ W, coeff a n * (exp r * expo (grid B n) t * g n) =
      exp ((∑ i, tilt B a t i)+r) * ∑ n ∈ W, Pois.mass (tilt B a t) n * g n := by
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [Pois.factor,← coeff_exp,expo,exp_add,exp_neg]
  field_simp

namespace Comparison
variable {Ω κ ι : Type*} [Fintype κ] [Fintype ι]
    {s : Finset Ω} {X : Ω → ι → ℝ} {B : κ → ι → ℝ} {a : κ → ℝ}
    {H K U Y c C : ℝ} (h : Comparison s X B a H K U Y c C)

include h

theorem tilted_lower (t : ι → ℝ) (f : (ι → ℝ) → ℝ) (g : (κ → ℕ) → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ n, 0 ≤ g n)
    (W : Finset (κ → ℕ)) (hw : ∀ n ∈ W, (total n : ℝ) ≤ K)
    (he : ∀ n ∈ W, ∀ x, dist x (grid B n) ≤ H → g n ≤ f x) :
    Y * c * (exp ((∑ i, tilt B a t i) - l1 t * H) *
      ∑ n ∈ W, Pois.mass (tilt B a t) n * g n) ≤ markedSum s X t f := by
  rw [sub_eq_add_neg,← shifted_sum]
  refine h.lower (fun x => expo x t * f x) _
    (fun x => mul_nonneg (exp_pos _).le (hf x))
    (fun n => mul_nonneg (mul_pos (exp_pos _) (exp_pos _)).le (hg n)) W hw ?_
  intro n hn x hx
  have hd := expo_compare t (show dist (grid B n) x ≤ H by rw [dist_comm]; exact hx)
  have hc : exp (-(l1 t * H)) * expo (grid B n) t ≤ expo x t := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    exact hd
  exact mul_le_mul hc (he n hn x hx) (hg n) (exp_pos _).le

theorem tilted_upper (t : ι → ℝ) (cap : ∀ i, exp (test B t i) ≤ U)
    (f : (ι → ℝ) → ℝ) (g : (κ → ℕ) → ℝ) {R D : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hr : ∀ x, f x ≤ R) (hg : ∀ n, 0 ≤ g n)
    (he : ∀ n x, dist x (grid B n) ≤ H → f x ≤ g n)
    (hm : ∀ W : Finset (κ → ℕ), ∑ n ∈ W, Pois.mass (tilt B a t) n * g n ≤ D) :
    markedSum s X t f ≤ Y * C *
      (exp ((∑ i, tilt B a t i) + l1 t * H) * D + exp (l1 t * H) * R) := by
  have hp (x) : 0 ≤ expo x t * f x := mul_nonneg (exp_pos _).le (hf x)
  have env : Envelope B (fun x => expo x t * f x) H U (exp (l1 t * H) * R) (test B t) := by
    refine ⟨hp,mul_nonneg (exp_pos _).le ((hf 0).trans (hr 0)),cap,?_⟩
    intro n x hx
    rw [tilt_pair, mul_right_comm]
    exact mul_le_mul (expo_compare t hx) (hr x) (hf x) (mul_pos (exp_pos _) (exp_pos _)).le
  refine h.upper _ (fun n => exp (l1 t * H) * expo (grid B n) t * g n)
    _ _ _ env (fun n => mul_nonneg (mul_pos (exp_pos _) (exp_pos _)).le (hg n)) ?_ ?_
  · intro n x hx
    exact mul_le_mul (expo_compare t hx) (he n x hx) (hf x) (mul_pos (exp_pos _) (exp_pos _)).le
  · intro W
    rw [shifted_sum]
    exact mul_le_mul_of_nonneg_left (hm W) (exp_pos _).le

end Comparison

end Relative
