import Relative.Orders

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology

variable {G H J : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]
variable (l : ℕ) (f : G →+ H)

/-- Functor on level-l subgroups. -/
def onTor : tor l G →+ tor l H :=
  (f.restrict (tor l G)).codRestrict (tor l H) (by
    intro x
    change l • f x.val = 0
    rw [← map_nsmul, (mem_tor.mp x.property), map_zero])

@[simp] theorem onTor_val (x : tor l G) : (onTor l f x).val = f x.val := rfl

theorem onTor_injective (hf : Function.Injective f) :
    Function.Injective (onTor l f) := by
  intro x y he
  exact Subtype.ext (hf (congrArg Subtype.val he))

/-- Restriction to torsion preserves the kernel when the latter is killed by l. -/
theorem tor_ker_order (hk : ∀ x : G, f x = 0 → l • x = 0) :
    Nat.card (onTor l f).ker = Nat.card f.ker := by
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨x.val.val, congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.property)⟩
    invFun := fun x => ⟨⟨x.val, hk _ x.property⟩, Subtype.ext (AddMonoidHom.mem_ker.mp x.property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem tor_rank [Finite (tor l G)] (hk : ∀ x : G, f x = 0 → l • x = 0) :
    v l f.ker + v l (onTor l f).range = v l (tor l G) := by
  rw [← v_congr (tor_ker_order l f hk)]
  exact v_map _

theorem tor_middle (g : H →+ J) (he : f.range = g.ker) :
    (onTor l f.range.subtype).range = (onTor l g).ker := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact Subtype.ext (AddMonoidHom.mem_ker.mp (show u.val.val ∈ g.ker by rw [← he]; exact u.val.property))
  · intro hx
    have hu : x.val ∈ f.range := by
      rw [he]
      exact congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx)
    exact ⟨⟨⟨x.val,hu⟩, Subtype.ext (mem_tor.mp x.property)⟩, rfl⟩

theorem tor_tail [Finite (tor l H)] [Finite J] (g : H →+ J)
    (he : f.range = g.ker) :
    v l (tor l f.range) + v l (onTor l g).range = v l (tor l H) ∧
    v l (onTor l g).range ≤ v l J := by
  have e := Nat.card_congr
    (AddMonoidHom.ofInjective (onTor_injective l f.range.subtype
      (fun _ _ h => Subtype.ext h))).toEquiv
  rw [tor_middle l f g he] at e
  rw [v_congr e]
  exact ⟨v_map _, (v_sub _).trans (v_sub _)⟩

theorem tor_exact (g : H →+ J) (hi : Function.Injective f)
    (he : f.range = g.ker) :
    (onTor l f).range = (onTor l g).ker := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have h : f x.val ∈ g.ker := by rw [← he]; exact ⟨x.val,rfl⟩
    exact Subtype.ext (AddMonoidHom.mem_ker.mp h)
  · intro hy
    have h : y.val ∈ f.range := by
      rw [he]
      exact congrArg Subtype.val (AddMonoidHom.mem_ker.mp hy)
    obtain ⟨x,hx⟩ := h
    have h0 : l • x = 0 := by
      apply hi
      rw [map_nsmul,hx,mem_tor.mp y.property,map_zero]
    exact ⟨⟨x,h0⟩,Subtype.ext hx⟩

end Cohomology

end Relative
