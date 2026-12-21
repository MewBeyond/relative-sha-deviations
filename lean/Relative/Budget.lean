import Relative.Collisions

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- A finite positive first moment cut, written without division. -/
theorem marker {α : Type*} (s : Finset α) (w g : α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hg : ∀ i ∈ s, 0 ≤ g i) (H : ℝ) :
    H * ∑ i ∈ s, w i ≤ H * (∑ i ∈ s with g i ≤ H, w i) + ∑ i ∈ s, w i * g i := by
  rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases h : g i ≤ H
  · rw [if_pos h]
    exact le_add_of_nonneg_right (mul_nonneg (hw i hi) (hg i hi))
  · rw [if_neg h,mul_zero,zero_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (hw i hi)

namespace Pool
variable {P Q κ : Type*} (A : Pool P Q κ)

def light (n : κ → ℕ) (g : P → ℝ) (H : ℝ) : Finset (Finset P) :=
  (A.fibre n).filter (fun s => ∑ p ∈ s, g p ≤ H)

variable [Fintype κ]

theorem retained (n : κ → ℕ) {g : P → ℝ} (hg : ∀ p, 0 ≤ g p)
    {H α : ℝ} (hH : 0 < H) (hp : 0 < α) (ha : ∀ c, α ≤ A.rates c)
    (hs : 4 * (total n : ℝ)^2 * A.scatter ≤ α^2)
    (hg' : 4 * total n * (∑ p ∈ A.all, A.w p * g p) ≤ α * H) :
    coeff A.rates n ≤ 2 * ∑ s ∈ A.light n g H, A.weight s := by
  let M := coeff A.rates n
  let R := ∑ s ∈ A.light n g H, A.weight s
  have hm : 0 ≤ M := A.coeff_nn n
  have he : 3 * M ≤ 4 * A.mass n := by
    have h := A.collision_bound n hp ha
    change α^2 * M ≤ α^2 * A.mass n + _ * M * _ at h
    apply le_of_mul_le_mul_left _ (by positivity : 0 < α^2)
    linear_combination 4 * h + M * hs
  have ht : 4 * A.mass n ≤ 4 * R + M := by
    let E := ∑ s ∈ A.fibre n, A.weight s * ∑ p ∈ s, g p
    have h := A.budget n hg ha
    change α * E ≤ (total n : ℝ) * M * _ at h
    have hj : H * A.mass n ≤ H * R + E :=
      marker _ A.weight (fun s => ∑ p ∈ s, g p) (fun s _ => A.weight_nn s)
        (fun s _ => sum_nonneg fun p _ => hg p) H
    apply le_of_mul_le_mul_left _ (by positivity : 0 < α * H)
    linear_combination 4 * α * hj + 4 * h + M * hg'
  change M ≤ 2 * R
  linarith

theorem enough (n : κ → ℕ) {g : P → ℝ} (hg : ∀ p, 0 ≤ g p)
    {H α D : ℝ} (hH : 0 < H) (hp : 0 < α) (ha : ∀ c, α ≤ A.rates c)
    (hn : (total n : ℝ) ≤ D * α) (hs : 4 * D^2 * A.scatter ≤ 1)
    (hg' : 4 * D * (∑ p ∈ A.all, A.w p * g p) ≤ H) :
    coeff A.rates n ≤ 2 * ∑ s ∈ A.light n g H, A.weight s := by
  apply A.retained n hg hH hp ha
  · calc
      _ ≤ 4 * (D * α)^2 * A.scatter := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 2) (by norm_num))
          A.scatter_nn
      _ ≤ _ := by linear_combination α^2 * hs
  · calc
      _ ≤ 4 * (D * α) * (∑ p ∈ A.all, A.w p * g p) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num))
          (sum_nonneg fun p _ => mul_nonneg (A.nn p) (hg p))
      _ ≤ _ := by linear_combination α * hg'

end Pool

end Relative
