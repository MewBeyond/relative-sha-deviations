import Relative.DoubleAnnihilator
import Relative.CasselsTate

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology.Descent
variable {E : Descent} {D : E.Dual} {l : ℕ} (h : E.Laws l) (s : D.Square)

def Dual.embedding : (onTor l E.res).range →+ D.phiT.ker :=
  let j := (D.j.comp (tor l E.V).subtype).restrict (onTor l E.res).range
  j.codRestrict _ (by
    rintro ⟨_,w,rfl⟩
    rw [← Dual.intersection h s]
    exact ⟨w,rfl⟩)

theorem Dual.embedding_bijective : Function.Bijective (Dual.embedding h s) := by
  constructor
  · intro x y he
    exact Subtype.ext (Subtype.ext (s.ij (congrArg Subtype.val he)))
  rintro ⟨x,hx⟩
  rw [← Dual.intersection h s] at hx
  obtain ⟨w,rfl⟩ := hx
  exact ⟨⟨_,w,rfl⟩,rfl⟩

def Dual.rangeIso : (onTor l E.res).range ≃+ D.phiT.ker :=
  AddEquiv.ofBijective (Dual.embedding h s) (Dual.embedding_bijective h s)

namespace Isogeny
variable {P : E.Isogeny} {K : P.Kummer l} (p : P.Laws l K)

/-- The pairing identifies the restriction image with the character dual
of the entire cokernel. Both maps here are constructed in the proof. -/
def characterIso :
    (onTor l E.res).range ≃+ AddChar (P.over ⧸ P.phi.range) ℂ :=
  letI := p.finiteOver
  letI := p.finiteOther
  (Dual.rangeIso h p.square).trans (p.pair2.duality p.pair1 p.adjoint)

theorem characterIso_apply (x : (onTor l E.res).range) (a : P.over) :
    characterIso h p x (QuotientAddGroup.mk a) = P.ct2 a (P.dual.j x.val.val) := rfl

include h p
theorem cokernel_killed (x : P.over ⧸ P.phi.range) : l • x = 0 := by
  haveI := p.finiteOver
  haveI := p.finiteOther
  apply p.pair2.killed p.pair1 p.adjoint _ x
  intro y
  obtain ⟨u,rfl⟩ := (Dual.rangeIso h p.square).surjective y
  rw [← map_nsmul]
  have hu : l • u = 0 := Subtype.ext (Subtype.ext (mem_tor.mp u.val.property))
  rw [hu,map_zero]

end Isogeny
end Cohomology.Descent

end Relative
