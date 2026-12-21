import Relative.Represent

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology.Perfect
variable {G H A T : Type*} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup A] [AddCommGroup T] {c : G → H → ℂ} {d : A → T → ℂ}
    {f : A →+ G} {g : H →+ T} (hc : Perfect c) (hd : Perfect d)
    (ha : ∀ x y, c (f x) y = d x (g y))

def onCokernel (y : g.ker) : AddChar (G ⧸ f.range) ℂ :=
  let φ : AddChar G ℂ :=
    ⟨fun x => c x y.val,(hc.left 0).mpr rfl y.val,fun x z => hc.add₁ x z y.val⟩
  charLift φ f.range (by
    rintro _ ⟨a,rfl⟩
    change c (f a) y.val = 1
    rw [ha,AddMonoidHom.mem_ker.mp y.property]
    exact (hd.right 0).mpr rfl _)

def descend : g.ker →+ AddChar (G ⧸ f.range) ℂ :=
  AddMonoidHom.mk' (onCokernel hc hd ha) (by
    intro y z
    apply AddChar.ext
    intro x
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact hc.add₂ a y.val z.val)

theorem descend_mk (y : g.ker) (x : G) :
    descend hc hd ha y (QuotientAddGroup.mk x) = c x y.val := rfl

variable [Finite G] [Finite H]

theorem descend_bijective : Function.Bijective (descend hc hd ha) := by
  constructor
  · intro y z he
    apply Subtype.ext
    apply hc.separate
    intro x
    rw [← descend_mk hc hd ha y,← descend_mk hc hd ha z,he]
  intro ψ
  let q := QuotientAddGroup.mk' f.range
  obtain ⟨y,hy⟩ := hc.represents (ψ.compAddMonoidHom q)
  have he : y ∈ g.ker := by
    rw [AddMonoidHom.mem_ker,← hd.right]
    intro a
    rw [← ha,hy,AddChar.compAddMonoidHom_apply]
    have h₀ : q (f a) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩
    rw [h₀,ψ.map_zero_eq_one]
  refine ⟨⟨y,he⟩,AddChar.ext _ _ ?_⟩
  intro x
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact hy a

def duality : g.ker ≃+ AddChar (G ⧸ f.range) ℂ :=
  AddEquiv.ofBijective (descend hc hd ha) (descend_bijective hc hd ha)

end Cohomology.Perfect

end Relative
