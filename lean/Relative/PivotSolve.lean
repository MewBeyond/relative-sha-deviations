import Relative.Pivot
import Relative.Seeds

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι]
variable {B : κ → ι → ℝ} {I : Finset κ} {L : ℝ}

namespace Pivot

variable {ν : κ → ℝ} {A D R : ℝ} {y : ι → ℝ}

def budget (B : κ → ι → ℝ) (L D : ℝ) := 2 + L * (D + width B)

theorem solve (p : Pivot B I L) (h : ∀ c, Pois.Band A R (ν c))
    (hy : y ∈ LinearMap.range (project B)) (hd : dist y (project B ν) ≤ D * R)
    {s : κ → ℕ} (hs : s ∈ seeds I ν R) :
    ∃ x, project B x = y ∧ (∀ c ∉ I, x c = (s c : ℝ)) ∧
      (∀ c, |x c - ν c| ≤ (budget B L D - 1) * R) := by
  let z : κ → ℝ := fun i => if i ∈ I then ν i else s i
  have hz (i) : |(z - ν) i| ≤ R := by
    by_cases hi : i ∈ I
    · simp only [z,Pi.sub_apply,if_pos hi,sub_self,abs_zero]
      exact zero_le_one.trans (h i).scale
    simp only [z,Pi.sub_apply,if_neg hi]
    exact (seed_coord hs h i).2 hi
  have hc : dist y (project B z) ≤ (D + width B) * R := by
    rw [add_mul]
    refine (dist_triangle _ (project B ν) _).trans (add_le_add hd ?_)
    rw [dist_comm,dist_eq_norm,← map_sub]
    exact project_box hz
  obtain ⟨v,hv,hvy⟩ := p.spans (y-project B z)
    (Submodule.sub_mem _ hy (LinearMap.mem_range_self _ z))
  refine ⟨v+z,by rw [map_add,hvy,sub_add_cancel],?_,?_⟩
  · intro c hc'
    simp [hv c hc',z,hc']
  intro c
  have ht := p.control v hv
  rw [hvy,← dist_eq_norm] at ht
  rw [Pi.add_apply,add_sub_assoc]
  refine (abs_add_le _ _).trans ?_
  have hl : 0 ≤ L := zero_le_one.trans p.one
  have ha := (coord_le v c).trans (ht.trans (mul_le_mul_of_nonneg_left hc hl))
  exact (add_le_add ha (hz c)).trans_eq (by unfold budget; ring)

theorem pre_round {a x D : ℝ} (h : Pois.Band A R a)
    (hr : 2 * A * D ≤ R) (hx : |x - a| ≤ (D - 1) * R) :
    |(⌊x⌋₊ : ℝ)-x| ≤ 1 ∧ |(⌊x⌋₊ : ℝ)-a| ≤ D * R := by
  have hA : 0 < A := by linarith [h.one]
  have hR : 1 ≤ R := h.scale
  have he : 2 * D * R ≤ a := by
    apply le_of_mul_le_mul_left _ hA
    linarith [h.lower,mul_le_mul_of_nonneg_right hr (show 0 ≤ R by linarith)]
  obtain ⟨hi,hj⟩ := abs_le.mp hx
  have hx0 : 0 ≤ x := by linarith [h.pos]
  have h1 := Nat.floor_le hx0
  have h2 := Nat.lt_floor_add_one x
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

end Pivot

end Relative
