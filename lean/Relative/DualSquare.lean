import Relative.DescentData

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology.Descent
variable (E : Descent)

/-- The cohomology square for the dual isogeny, together with Shapiro embeddings. -/
structure Dual where
  over : Ab
  lower : Ab
  full : Ab
  other : Ab
  restr : E.base →+ over
  j : E.V →+ full
  i : full →+ over
  target : other →+ lower
  phiT : full →+ other
  diagonal : E.classes →+ over
  below : over →+ lower

namespace Dual
variable {E} (D : E.Dual)

/-- All occurrences of exactness here concern the ambient cohomology groups.
No condition is imposed on the size of the kernel on locally trivial classes. -/
structure Square : Prop where
  ij : Function.Injective D.j
  ii : Function.Injective D.i
  it : Function.Injective D.target
  upper : ∀ x, D.restr (E.q x) = D.diagonal x
  bottom : D.diagonal.range = D.below.ker
  shapiro : ∀ w, D.restr (E.inc w) = D.i (D.j (E.res w))
  localTest : ∀ x, D.restr x ∈ D.i.range → x ∈ E.inc.range
  nat : ∀ a, D.below (D.i a) = D.target (D.phiT a)

variable {D} {l : ℕ} (h : E.Laws l) (s : D.Square)
include h s

theorem intersection :
    (D.j.comp (E.res.restrict (tor l E.W))).range = D.phiT.ker := by
  ext a
  constructor
  · rintro ⟨w,rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply s.it
    change D.target (D.phiT (D.j (E.res w.val))) = _
    rw [← s.nat,← s.shapiro,map_zero]
    apply AddMonoidHom.mem_ker.mp
    rw [← s.bottom]
    have he : E.inc w.val ∈ E.q.range := by
      rw [h.kummer,mem_tor,← map_nsmul,mem_tor.mp w.property,map_zero]
    obtain ⟨x,hx⟩ := he
    exact ⟨x,(s.upper x).symm.trans (congrArg D.restr hx)⟩
  · intro ha
    have he : D.i a ∈ D.diagonal.range := by
      rw [s.bottom,AddMonoidHom.mem_ker,s.nat,AddMonoidHom.mem_ker.mp ha,map_zero]
    obtain ⟨x,hx⟩ := he
    have hx' := (s.upper x).trans hx
    obtain ⟨w,hw⟩ := s.localTest (E.q x) ⟨a,hx'.symm⟩
    have ht : E.inc w ∈ tor l E.base := by rw [← h.kummer]; exact ⟨x,hw.symm⟩
    have hw0 : l • w = 0 := by
      apply h.emb
      rw [map_nsmul,mem_tor.mp ht,map_zero]
    refine ⟨⟨w,hw0⟩,s.ii ?_⟩
    change D.i (D.j (E.res w)) = D.i a
    rw [← s.shapiro, hw, hx']

theorem kernel_card :
    Nat.card D.phiT.ker = Nat.card (onTor l E.res).range := by
  let S := (onTor l E.res).range
  let j := (D.j.comp (tor l E.V).subtype).restrict S
  have hj : Function.Injective j := by
    intro x y he
    exact Subtype.ext (Subtype.ext (s.ij he))
  have he : j.range = (D.j.comp (E.res.restrict (tor l E.W))).range := by
    ext x
    constructor
    · rintro ⟨⟨_,w,rfl⟩,rfl⟩
      exact ⟨w,rfl⟩
    · rintro ⟨w,rfl⟩
      exact ⟨⟨_,w,rfl⟩,rfl⟩
  rw [← intersection h s, ← he]
  exact (Nat.card_congr (AddMonoidHom.ofInjective hj).toEquiv).symm

end Dual
end Cohomology.Descent

end Relative
