import Relative.Pool

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Pool
variable {P Q κ : Type*} (A : Pool P Q κ)

theorem point (f : Finset P → P → ℝ) :
    ∑ s ∈ A.sets, ∑ p ∈ s, f s p =
      ∑ t ∈ A.sets, ∑ p ∈ A.avail t, f (insert p t) p := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1.erase x.2,x.2⟩)
    (fun y _ => ⟨insert y.2 y.1,y.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_sigma.mpr (erase_sets (mem_sigma.mp hx).1 (mem_sigma.mp hx).2)
  · intro y hy
    exact mem_sigma.mpr ⟨insert_sets (mem_sigma.mp hy).1 (mem_sigma.mp hy).2,mem_insert_self _ _⟩
  · rintro ⟨s,p⟩ hx
    have hp : p ∈ s := (mem_sigma.mp hx).2
    simp only [insert_erase hp]
  · rintro ⟨s,p⟩ hx
    have hp : p ∉ s := not_mem_of_avail (mem_sigma.mp hx).2
    simp only [erase_insert hp]
  · rintro ⟨s,p⟩ hx
    have hp : p ∈ s := (mem_sigma.mp hx).2
    simp only [insert_erase hp]

theorem point_color (n : κ → ℕ) (c : κ) (f : Finset P → P → ℝ) :
    ∑ s ∈ A.fibre (bump c n), ∑ p ∈ s with A.color p = c, f s p =
      ∑ t ∈ A.fibre n, ∑ p ∈ A.next t c, f (insert p t) p := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1.erase x.2,x.2⟩)
    (fun y _ => ⟨insert y.2 y.1,y.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hs,hp⟩ := mem_sigma.mp hx
    exact mem_sigma.mpr (erase_fibre hs (mem_filter.mp hp).1 (mem_filter.mp hp).2)
  · intro y hy
    obtain ⟨hs,hp⟩ := mem_sigma.mp hy
    exact mem_sigma.mpr ⟨insert_fibre hs hp,mem_filter.mpr ⟨mem_insert_self _ _,(mem_next.mp hp).2⟩⟩
  · rintro ⟨s,p⟩ hx
    have hp : p ∈ s := (mem_filter.mp (mem_sigma.mp hx).2).1
    simp only [insert_erase hp]
  · rintro ⟨s,p⟩ hx
    have hp : p ∉ s := not_mem_of_avail (mem_next.mp (mem_sigma.mp hx).2).1
    simp only [erase_insert hp]
  · rintro ⟨s,p⟩ hx
    have hp : p ∈ s := (mem_filter.mp (mem_sigma.mp hx).2).1
    simp only [insert_erase hp]

theorem weight_insert {s : Finset P} {p : P} (hp : p ∉ s) :
    A.weight (insert p s) = A.w p * A.weight s := prod_insert hp

theorem point_sum (n : κ → ℕ) (c : κ) (g : P → ℝ) :
    ∑ s ∈ A.fibre (bump c n), A.weight s * (∑ p ∈ s with A.color p = c, g p) =
      ∑ s ∈ A.fibre n, A.weight s * (∑ p ∈ A.next s c, A.w p * g p) := by
  simp only [mul_sum]
  rw [A.point_color n c (fun s p => A.weight s * g p)]
  refine sum_congr rfl fun s _ => sum_congr rfl fun p hp => ?_
  rw [A.weight_insert (not_mem_of_avail (mem_next.mp hp).1)]
  ring

theorem mass_bump (n : κ → ℕ) (c : κ) :
    ((n c : ℝ) + 1) * A.mass (bump c n) =
      ∑ s ∈ A.fibre n, A.weight s * ∑ p ∈ A.next s c, A.w p := by
  have e := A.point_sum n c (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at e
  rw [← e, mass,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  change _ = A.weight s * (A.count s c : ℝ)
  rw [(mem_fibre.mp hs).2,bump_self,Nat.cast_add,Nat.cast_one,mul_comm]

@[simp] theorem fibre_zero : A.fibre 0 = {∅} := by
  ext s
  rw [mem_fibre,mem_singleton]
  constructor
  · rintro ⟨_,he⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hz : A.count s (A.color p) = 0 := congrFun he _
    have hi : 0 < A.count s (A.color p) := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
    exact hi.ne' hz
  · rintro rfl
    simp [count,funext_iff]

@[simp] theorem mass_zero : A.mass 0 = 1 := by simp [mass,weight]

end Pool

end Relative
