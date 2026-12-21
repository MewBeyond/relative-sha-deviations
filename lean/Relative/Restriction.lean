import Relative.Base

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Idele
variable {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V]
    (f : U →ₗ[k] V) (η : U →ₗ[k] k)

/-- Extension through the image of an open subgroup, at the algebraic
level. Continuity of a character is detected on that subgroup. -/
theorem restriction :
    (∃ g : V →ₗ[k] k, g.comp f = η) ↔ LinearMap.ker f ≤ LinearMap.ker η := by
  constructor
  · rintro ⟨g,rfl⟩ x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply,LinearMap.mem_ker.mp hx,map_zero]
  intro h
  let p := ((LinearMap.ker f).liftQ η h).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g,hg⟩ := LinearMap.exists_extend p
  refine ⟨g,?_⟩
  ext x
  have e := LinearMap.congr_fun hg (f.rangeRestrict x)
  change g (f x) = (LinearMap.ker f).liftQ η h
    (f.quotKerEquivRange.symm ⟨f x, _⟩) at e
  rw [LinearMap.quotKerEquivRange_symm_apply_image,Submodule.mkQ_apply,
    Submodule.liftQ_apply] at e
  exact e

abbrev lifts := {g : V →ₗ[k] k // g.comp f = η}
abbrev residual := (V ⧸ LinearMap.range f) →ₗ[k] k

def diff (g g₀ : lifts f η) : residual f :=
  (LinearMap.range f).liftQ (g.val - g₀.val) (by
    rintro _ ⟨u,rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply,sub_eq_zero]
    exact LinearMap.congr_fun (g.property.trans g₀.property.symm) u)

/-- All extensions of one assignment form a torsor for the dual of
the localized ideal class quotient. -/
def fibre (g₀ : lifts f η) : lifts f η ≃ residual f where
  toFun g := diff f η g g₀
  invFun a := ⟨a.comp (LinearMap.range f).mkQ + g₀.val,by
    ext x
    have h : (LinearMap.range f).mkQ (f x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
    rw [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.comp_apply,h,map_zero,zero_add]
    exact LinearMap.congr_fun g₀.property x⟩
  left_inv g := by
    apply Subtype.ext
    change (diff f η g g₀).comp _ + _ = _
    rw [diff,Submodule.liftQ_mkQ,sub_add_cancel]
  right_inv a := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (LinearMap.range f).mkQ_surjective x
    simp only [diff,Submodule.mkQ_apply,Submodule.liftQ_apply,LinearMap.comp_apply,add_sub_cancel_right]

end Idele

end Relative
