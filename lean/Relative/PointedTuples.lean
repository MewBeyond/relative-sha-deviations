import Relative.OrbitMoments

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Orbits
variable {ι : Type*} [Fintype ι]

def used (n : ι → ℕ) : Finset ι := univ.filter fun j => 0 < n j
def drop (n : ι → ℕ) (j k : ι) := n k - if k = j then 1 else 0
def all (n : ι → ℕ) (x : ι → ℝ) := ∏ k, x k ^ n k
def omitted (n : ι → ℕ) (x : ι → ℝ) := all n x - ∏ k, (x k - 1) ^ n k

theorem drop_mul (n : ι → ℕ) (x : ι → ℝ) {j : ι} (hj : j ∈ used n) :
    all (drop n j) x * x j = all n x := by
  have h := (mem_filter.mp hj).2
  rw [show x j = ∏ i, if i = j then x i else 1 by simp]
  unfold all
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases he : i = j
  · subst i
    simp only [drop,if_true,← pow_succ,Nat.sub_add_cancel h]
  simp [drop,he]

theorem point_low (n : ι → ℕ) {x : ι → ℝ} (hx : ∀ k, 1 ≤ x k)
    {j : ι} (hj : j ∈ used n) : all (drop n j) x ≤ omitted n x := by
  have hy := drop_mul n (fun k => x k - 1) hj
  have h : all (drop n j) (fun k => x k - 1) ≤ all (drop n j) x :=
    prod_le_prod (fun k _ => pow_nonneg (sub_nonneg.mpr (hx k)) _)
      (fun k _ => pow_le_pow_left₀ (sub_nonneg.mpr (hx k)) (sub_le_self _ zero_le_one) _)
  change all (drop n j) x ≤ all n x - all n (fun k => x k - 1)
  rw [← drop_mul n x hj,← hy]
  linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (hx j))]

omit [Fintype ι] in
theorem avoid (s : Finset ι) (n : ι → ℕ) {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hy' : ∀ i, y i ≤ 1) :
    1 - ∏ i ∈ s, (1-y i)^n i ≤ ∑ i ∈ s, (n i : ℝ)*y i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s h ih =>
    rw [prod_insert h,sum_insert h]
    have h₁ := one_add_mul_le_pow (show -2 ≤ -y j by linarith [hy' j]) (n j)
    rw [← sub_eq_add_neg] at h₁
    have h₂ : ∏ i ∈ s, (1-y i)^n i ≤ 1 :=
      prod_le_one (fun i _ => pow_nonneg (sub_nonneg.mpr (hy' i)) _)
        (fun i _ => pow_le_one₀ (sub_nonneg.mpr (hy' i)) (sub_le_self _ (hy i)))
    have h₃ : (1-y j)^n j ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (hy' j)) (sub_le_self _ (hy j))
    linarith only [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₂),ih,h₁]

theorem point_high (n : ι → ℕ) {x : ι → ℝ} (hx : ∀ k, 1 ≤ x k) :
    omitted n x ≤ ∑ j ∈ used n, (n j : ℝ) * all (drop n j) x := by
  have hp (j) := zero_lt_one.trans_le (hx j)
  have he : omitted n x = all n x * (1 - ∏ i, (1-(x i)⁻¹)^n i) := by
    rw [omitted,mul_sub,mul_one]
    congr 1
    unfold all
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← mul_pow,mul_sub,mul_one,mul_inv_cancel₀ (hp i).ne']
  rw [he]
  have hn : 0 ≤ all n x := prod_nonneg fun i _ => pow_nonneg (hp i).le _
  apply le_trans (mul_le_mul_of_nonneg_left (avoid univ n (y := fun i => (x i)⁻¹)
    (fun i => (inv_pos.mpr (hp i)).le) (fun i => inv_le_one_of_one_le₀ (hx i))) hn)
  rw [mul_sum,← sum_filter_of_ne (p := fun i => 0 < n i) (by
    intro i _ hh
    by_contra! hn
    exact hh (by simp [Nat.eq_zero_of_le_zero hn]))]
  apply le_of_eq
  refine sum_congr rfl fun i hi => ?_
  rw [← drop_mul n x hi]
  field_simp [(hp i).ne']

end Orbits

end Relative
