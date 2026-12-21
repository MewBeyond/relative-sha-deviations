import Relative.Adjoint
import Relative.Isogeny

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology.Perfect
variable {G H A T : Type*} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup A] [AddCommGroup T] {c : G → H → ℂ} {d : A → T → ℂ}
    {f : A →+ G} {g : H →+ T} (hc : Perfect c) (hd : Perfect d)
    (ha : ∀ x y, c (f x) y = d x (g y))

include hc in
theorem transpose : Perfect (fun y x => c x y) :=
  ⟨fun a b x => hc.add₂ x a b,fun y x z => hc.add₁ x z y,hc.right,hc.left⟩

def annihilator (N : AddSubgroup H) : AddSubgroup G where
  carrier := {x | ∀ y : N, c x y.val = 1}
  zero_mem' := fun y => (hc.left 0).mpr rfl _
  add_mem' := by
    intro x z hx hz y
    rw [hc.add₁,hx y,hz y,one_mul]
  neg_mem' := by
    intro x hx y
    have he := (hc.left 0).mpr rfl y.val
    rwa [← neg_add_cancel x,hc.add₁,hx y,mul_one] at he

variable [Finite G] [Finite H]
include hc hd ha

theorem image_ann : f.range = hc.annihilator g.ker := by
  apply AddSubgroup.eq_of_le_of_card_ge
  · rintro _ ⟨x,rfl⟩ y
    rw [ha,AddMonoidHom.mem_ker.mp y.property]
    exact (hd.right 0).mpr rfl _
  have he := hc.transpose.ann g.ker (hc.annihilator g.ker) (fun _ => Iff.rfl)
  rw [← hc.sizes] at he
  apply le_of_mul_le_mul_left _ (Nat.card_pos (α := g.ker))
  rw [he,mul_comm (Nat.card g.ker),← hc.adjoint hd f g ha,← AddSubgroup.index_eq_card,
    AddSubgroup.card_mul_index]

theorem killed {l : ℕ} (ht : ∀ y : g.ker, l • y = 0) (u : G ⧸ f.range) :
    l • u = 0 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
  change l • QuotientAddGroup.mk' f.range x = 0
  rw [← map_nsmul,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff,
    image_ann hc hd ha]
  intro y
  have hy : l • y.val = 0 := congrArg Subtype.val (ht y)
  rw [hc.smul_swap,hy]
  exact (hc.right 0).mpr rfl _

end Cohomology.Perfect

end Relative
