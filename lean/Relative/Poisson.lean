import Relative.Budget
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Pois
variable {κ : Type*} [Fintype κ]

def atom (a : ℝ) (n : ℕ) := exp (-a) * (a^n / n.factorial)
def mass (a : κ → ℝ) (n : κ → ℕ) := ∏ c, atom (a c) (n c)

theorem atom_nn {a : ℝ} (ha : 0 ≤ a) (n) : 0 ≤ atom a n := by unfold atom; positivity
theorem atom_pos {a : ℝ} (ha : 0 < a) (n) : 0 < atom a n := by unfold atom; positivity

theorem mass_nn {a : κ → ℝ} (ha : ∀ c, 0 ≤ a c) (n) : 0 ≤ mass a n :=
  prod_nonneg fun i _ => atom_nn (ha i) _

theorem factor (a : κ → ℝ) (n) :
    mass a n = exp (-(∑ i, a i)) * coeff a n := by
  simp only [mass,atom,coeff,prod_mul_distrib,← exp_sum,sum_neg_distrib]

theorem series (a : ℝ) : HasSum (atom a) 1 := by
  have h := NormedSpace.expSeries_div_hasSum_exp ℝ a
  rw [← Real.exp_eq_exp_ℝ] at h
  have hh := h.mul_left (exp (-a))
  rw [← exp_add,neg_add_cancel,exp_zero] at hh
  exact hh

theorem atom_sum {a : ℝ} (ha : 0 ≤ a) (s : Finset ℕ) :
    ∑ x ∈ s, atom a x ≤ 1 := by
  have e := (series a).summable.sum_le_tsum s (fun n _ => atom_nn ha n)
  rw [(series a).tsum_eq] at e
  exact e

theorem product_bound (s : Finset (κ → ℕ)) (f : κ → ℕ → ℝ)
    (hn : ∀ i n, 0 ≤ f i n) (h : ∀ i, ∀ V : Finset ℕ, ∑ j ∈ V, f i j ≤ 1) :
    ∑ x ∈ s, (∏ i, f i (x i)) ≤ 1 := by
  let t := fun i => s.image (fun x => x i)
  have h1 : s ⊆ Fintype.piFinset t := fun x hx =>
    Fintype.mem_piFinset.mpr (fun _ => mem_image_of_mem _ hx)
  apply (sum_le_sum_of_subset_of_nonneg h1 (fun x _ _ =>
    prod_nonneg (fun i _ => hn i (x i)))).trans
  rw [← prod_univ_sum t f]
  exact prod_le_one (fun i _ => sum_nonneg fun j _ => hn i j) (fun i _ => h i (t i))

theorem mass_sum {a : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (s : Finset (κ → ℕ)) :
    ∑ n ∈ s, mass a n ≤ 1 :=
  product_bound s (fun i => atom (a i)) (fun i => atom_nn (ha i)) (fun i => atom_sum (ha i))

theorem coeff_sum {a : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (s : Finset (κ → ℕ)) :
    ∑ n ∈ s, coeff a n ≤ exp (∑ i, a i) := by
  have e := mass_sum ha s
  simp_rw [factor,← mul_sum] at e
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one] at e
  exact e

theorem approach (a : κ → ℝ) :
    ∃ s : Finset (κ → ℕ), (3/4) * exp (∑ i, a i) ≤ ∑ n ∈ s, coeff a n := by
  have he : Tendsto (fun N : ℕ => ∏ i, ∑ n ∈ range N, atom (a i) n) atTop (𝓝 1) := by
    have h := tendsto_finset_prod univ (f := fun i N => ∑ n ∈ range N, atom (a i) n)
      (a := fun _ => (1 : ℝ)) (fun i _ => (series (a i)).tendsto_sum_nat)
    simpa only [prod_const_one] using h
  obtain ⟨N,hN⟩ := (he.eventually (lt_mem_nhds (by norm_num : (3:ℝ)/4 < 1))).exists
  let t := fun _ : κ => range N
  have hx : 3/4 ≤ ∑ n ∈ Fintype.piFinset t, mass a n := by
    unfold mass
    rw [← prod_univ_sum t (fun i => atom (a i))]
    exact le_of_lt hN
  simp_rw [factor,← mul_sum] at hx
  rw [exp_neg,le_inv_mul_iff₀ (exp_pos _),mul_comm] at hx
  exact ⟨_,hx⟩

end Pois

end Relative
