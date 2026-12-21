import Relative.Poisson
import Relative.Averages

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Pois
variable {κ : Type*} [Fintype κ] {a : κ → ℝ}

theorem finite_mass (h : ∀ i, 0 ≤ a i) : Summable (mass a) :=
  summable_of_sum_le (fun n => mass_nn h n) (mass_sum h)

theorem normalized (h : ∀ i, 0 ≤ a i) : HasSum (mass a) 1 := by
  have he : Tendsto (fun N : ℕ => ∏ i, ∑ n ∈ range N, atom (a i) n) atTop (𝓝 1) := by
    have ht := tendsto_finset_prod univ (f := fun i N => ∑ n ∈ range N, atom (a i) n)
      (a := fun _ => (1 : ℝ)) (fun i _ => (series (a i)).tendsto_sum_nat)
    simpa only [prod_const_one] using ht
  have h₀ := finite_mass h
  have hu : ∑' n, mass a n = 1 := by
    refine le_antisymm (h₀.tsum_le_of_sum_le (mass_sum h)) (le_of_tendsto he ?_)
    refine .of_forall fun N => ?_
    have hh := h₀.sum_le_tsum (Fintype.piFinset (fun _ : κ => range N)) (fun x _ => mass_nn h x)
    rw [show (∑ x ∈ Fintype.piFinset (fun _ : κ => range N), mass a x) =
      ∏ i, ∑ n ∈ range N, atom (a i) n from
      (prod_univ_sum _ (fun i => atom (a i))).symm] at hh
    exact hh
  exact hu ▸ h₀.hasSum

def prob (a : κ → ℝ) (E : (κ → ℕ) → Prop) : ℝ :=
  ∑' n, mass a n * flag (E n)

theorem prob_nn (h : ∀ i, 0 ≤ a i) (E) : 0 ≤ prob a E :=
  tsum_nonneg fun n => mul_nonneg (mass_nn h n) (flag_nn _)

theorem summable_event (h : ∀ i, 0 ≤ a i) (E : (κ → ℕ) → Prop) :
    Summable (fun n => mass a n * flag (E n)) :=
  (finite_mass h).of_nonneg_of_le (fun n => mul_nonneg (mass_nn h n) (flag_nn _))
    (fun n => mul_le_of_le_one_right (mass_nn h n) (flag_le _))

theorem prob_univ (h : ∀ i, 0 ≤ a i) : prob a (fun _ => True) = 1 := by
  simpa only [prob,flag_eq trivial,mul_one] using (normalized h).tsum_eq

theorem convert_sum (a : κ → ℝ) (E : (κ → ℕ) → Prop) (W : Finset (κ → ℕ)) :
    ∑ n ∈ W, coeff a n * flag (E n) =
    exp (∑ i, a i) * ∑ n ∈ W, mass a n * flag (E n) := by
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [factor,← mul_assoc,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

theorem bounded_sum (h : ∀ i, 0 ≤ a i) (E : (κ → ℕ) → Prop) (W : Finset (κ → ℕ)) :
    ∑ n ∈ W, coeff a n * flag (E n) ≤ exp (∑ i, a i) * prob a E := by
  rw [convert_sum]
  exact mul_le_mul_of_nonneg_left ((summable_event h E).sum_le_tsum W
    (fun n _ => mul_nonneg (mass_nn h n) (flag_nn _))) (exp_pos _).le

end Pois

end Relative
