import Relative.Torsion

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology

variable {X H W D : Type*} [AddCommGroup X] [AddCommGroup H]
  [AddCommGroup W] [AddCommGroup D] (q : X →+ H) (i : W →+ H)

/-- The cohomology classes whose Kummer projections lie in the indicated subgroup. -/
def sel : AddSubgroup X := i.range.comap q

def selIn : q.ker →+ sel q i :=
  AddSubgroup.inclusion (by
    intro x hx
    change q x ∈ i.range
    rw [AddMonoidHom.mem_ker.mp hx]
    exact zero_mem _)

theorem selIn_injective : Function.Injective (selIn q i) :=
  fun _ _ hx => Subtype.ext (congrArg (fun u : sel q i => u.val) hx)

variable {l : ℕ} (hq : q.range = tor l H) (hi : Function.Injective i)

include hq hi in
theorem selLift (x : sel q i) : ∃ u : tor l W, i u.val = q x.val := by
  obtain ⟨w,hw⟩ := (show q x.val ∈ i.range from x.property)
  have ht : q x.val ∈ tor l H := by rw [← hq]; exact ⟨_,rfl⟩
  have he : l • w = 0 := by
    apply hi
    rw [map_nsmul,hw,mem_tor.mp ht,map_zero]
  exact ⟨⟨w,he⟩,hw⟩

def selOut : sel q i →+ tor l W := by
  let a (x : sel q i) := Classical.choose (selLift q i hq hi x)
  have e (x) : i (a x).val = q x.val := Classical.choose_spec (selLift q i hq hi x)
  refine AddMonoidHom.mk' a ?_
  intro x y
  apply Subtype.ext
  apply hi
  change i (a (x + y)).val = i ((a x).val + (a y).val)
  rw [e, map_add, e, e]
  exact map_add q x.val y.val

theorem selOut_spec (x : sel q i) : i (selOut q i hq hi x).val = q x.val :=
  Classical.choose_spec (selLift q i hq hi x)

theorem selOut_onto : Function.Surjective (selOut q i hq hi) := by
  intro u
  have hu : i u.val ∈ q.range := by
    rw [hq,mem_tor,← map_nsmul,mem_tor.mp u.property,map_zero]
  obtain ⟨x,hx⟩ := hu
  refine ⟨⟨x,u.val,hx.symm⟩, Subtype.ext (hi ?_)⟩
  rw [selOut_spec]
  exact hx

theorem sel_exact : (selIn q i).range = (selOut q i hq hi).ker := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    apply Subtype.ext
    apply hi
    rw [selOut_spec, ZeroMemClass.coe_zero, map_zero]
    exact u.property
  · intro h
    have hx := selOut_spec q i hq hi x
    rw [AddMonoidHom.mem_ker.mp h, ZeroMemClass.coe_zero, map_zero] at hx
    exact ⟨⟨x.val,hx.symm⟩,rfl⟩

include hq hi in
theorem sel_dimension [Finite (sel q i)] :
    v l q.ker + v l (tor l W) = v l (sel q i) :=
  v_exact (selIn q i) (selOut q i hq hi) (selIn_injective q i)
    (sel_exact q i hq hi) (selOut_onto q i hq hi)

variable (a : D →+ W)

def selMap : sel q (i.comp a) →+ sel q i :=
  AddSubgroup.inclusion (by
    rintro x ⟨u,h⟩
    exact ⟨a u,h⟩)

theorem sel_left_square : (selMap q i a).comp (selIn q (i.comp a)) = selIn q i := rfl

theorem sel_right_square (ha : Function.Injective a) (x : sel q (i.comp a)) :
    selOut q i hq hi (selMap q i a x) =
      onTor l a (selOut q (i.comp a) hq (hi.comp ha) x) := by
  apply Subtype.ext
  apply hi
  rw [selOut_spec]
  exact (selOut_spec q (i.comp a) hq (hi.comp ha) x).symm

theorem sel_restrict {Y V Z : Type*} [AddCommGroup Y] [AddCommGroup V] [AddCommGroup Z]
    (p : Y →+ Z) (j : V →+ Z) (r : X →+ Y) (f : W →+ V) (R : H →+ Z)
    (h1 : ∀ x, p (r x) = R (q x)) (h2 : ∀ w, R (i w) = j (f w))
    (x : sel q i) : p (r x.val) = j (onTor l f (selOut q i hq hi x)).val := by
  rw [h1, ← selOut_spec q i hq hi, h2, onTor_val]

end Cohomology

end Relative
