import Relative.Seeds

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Pivot

variable {κ : Type*} {I : Finset κ} {ν : κ → ℝ} {A R : ℝ}

def erase (I : Finset κ) (ν : κ → ℝ) := fun c => if c ∈ I then 0 else ν c

theorem erase_nn (I : Finset κ) (h : ∀ c, Pois.Band A R (ν c)) (i) :
    0 ≤ erase I ν i := by
  unfold erase
  split
  · exact le_rfl
  exact (h i).pos.le

variable [Fintype κ]

theorem factor (I : Finset κ) (h : ∀ c, Pois.Band A R (ν c))
    (hr : 2*A ≤ R) (n : κ → ℕ) :
    Pois.mass ν n ≤ (√(2*A)/R)^I.card * Pois.mass (erase I ν) (free I n) := by
  let f := fun i => if i ∈ I then √(2*A)/R else 1
  have he : ∏ i, f i = (√(2*A)/R)^I.card := by
    unfold f
    rw [prod_ite_mem,univ_inter,prod_const]
  rw [← he,Pois.mass,Pois.mass,← prod_mul_distrib]
  refine prod_le_prod (fun c _ => Pois.atom_nn (h c).pos.le _) fun c _ => ?_
  by_cases hi : c ∈ I
  · have h0 : Pois.atom 0 0 = 1 := by simp [Pois.atom]
    simpa only [f,erase,free,if_pos hi,h0,mul_one] using (h c).largest hr (n c)
  simp [f,erase,free,hi]

end Pivot

end Relative
