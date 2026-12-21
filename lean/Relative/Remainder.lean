import Relative.Torsion

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology

variable {G H J : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]
variable (l : ℕ) (f : G →+ H)

/-- A lift, with no additivity required of the choice. -/
def liftOf (x : tor l f.range) : G := Classical.choose x.val.property

theorem liftOf_spec (x : tor l f.range) : f (liftOf l f x) = x.val.val :=
  Classical.choose_spec x.val.property

variable (hk : ∀ x : G, f x = 0 → l • x = 0)

include hk in
theorem lift_independent {x y : G} (h : f x = f y) : l • x = l • y := by
  have h0 := hk (x - y) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp ((smul_sub l x y) ▸ h0)

variable (loc : G →+ J) (ht : ∀ x, l • loc x = 0)

/-- The map from the torsion in the image to the base locally trivial torsion. -/
def remainder : tor l f.range →+ tor l loc.ker := by
  let u (x : tor l f.range) : loc.ker :=
    ⟨l • liftOf l f x, by rw [AddMonoidHom.mem_ker, map_nsmul, ht]⟩
  have hu (x : tor l f.range) : u x ∈ tor l loc.ker := by
    apply mem_tor.mpr
    apply Subtype.ext
    apply hk
    change f (l • liftOf l f x) = 0
    rw [map_nsmul, liftOf_spec]
    exact congrArg Subtype.val (mem_tor.mp x.property)
  refine AddMonoidHom.mk' (fun x => ⟨u x, hu x⟩) ?_
  intro x y
  apply Subtype.ext
  apply Subtype.ext
  change l • liftOf l f (x + y) = l • liftOf l f x + l • liftOf l f y
  rw [← smul_add]
  apply lift_independent l f hk
  rw [map_add,liftOf_spec,liftOf_spec,liftOf_spec]
  rfl

theorem remainder_value (x : tor l f.range) (u : G) (hu : f u = x.val.val) :
    (remainder l f hk loc ht x).val.val = l • u :=
  lift_independent l f hk ((liftOf_spec l f x).trans hu.symm)

theorem remainder_kernel :
    (onTor l f.rangeRestrict).range = (remainder l f hk loc ht).ker := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    rw [AddMonoidHom.mem_ker]
    exact Subtype.ext (Subtype.ext ((remainder_value l f hk loc ht _ u.val rfl).trans
      (mem_tor.mp u.property)))
  · intro h
    have e : l • liftOf l f x = 0 := congrArg
      (fun a : tor l loc.ker => a.val.val) (AddMonoidHom.mem_ker.mp h)
    exact ⟨⟨liftOf l f x,e⟩,Subtype.ext (Subtype.ext (liftOf_spec l f x))⟩

theorem restricted_image_order :
    Nat.card (onTor l f.rangeRestrict).range = Nat.card (onTor l f).range := by
  let i := onTor l f.range.subtype
  have hi : Function.Injective i := onTor_injective _ _ (fun _ _ h => Subtype.ext h)
  let S := (onTor l f.rangeRestrict).range
  have e : (i.restrict S).range = (onTor l f).range := by
    ext x
    constructor
    · rintro ⟨⟨_,u,rfl⟩,rfl⟩
      exact ⟨u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨⟨_,u,rfl⟩,rfl⟩
  rw [← e]
  exact Nat.card_congr (AddMonoidHom.ofInjective (f := i.restrict S)
    (fun _ _ h => Subtype.ext (hi h))).toEquiv

theorem remainder_count [Finite (tor l H)] [Finite (tor l loc.ker)] :
    v l (tor l f.range) =
      v l (onTor l f).range + v l (remainder l f hk loc ht).range ∧
    v l (remainder l f hk loc ht).range ≤ v l (tor l loc.ker) := by
  haveI : Finite (tor l f.range) := Finite.of_injective _
    (onTor_injective l f.range.subtype (fun _ _ h => Subtype.ext h))
  have h := v_map (l := l) (remainder l f hk loc ht)
  rw [← remainder_kernel, v_congr (restricted_image_order l f)] at h
  exact ⟨h.symm,v_sub _⟩

end Cohomology

end Relative
