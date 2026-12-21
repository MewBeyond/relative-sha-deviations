import Relative.Presentation

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Sheet.Presentation
variable {P Q κ F χ : Type} [AddCommGroup F] {S : Sheet P Q κ F χ}
    {M : ℝ} (a : S.Presentation M) (s : Finset P)

abbrev cell (S : Sheet P Q κ F χ) (s : Finset P) := S.chars.filter (fun x => S.support x = s)

def toLift (x : cell S s) : Idele.lifts a.f (a.target s) :=
  ⟨a.character x,by
    obtain ⟨hx,he⟩ := mem_filter.mp x.property
    exact (a.facts x hx).2.2.2.trans (congrArg a.target he)⟩

theorem toLift_inj : Function.Injective (a.toLift s) := by
  intro x y h
  exact Subtype.ext (a.unique (mem_filter.mp x.property).1
    (mem_filter.mp y.property).1 (congrArg Subtype.val h))

theorem toLift_onto (hs : s ∈ S.A.pool.sets) (hz : charge S.A.g s ≤ S.z)
    (hn : s.Nonempty) : Function.Surjective (a.toLift s) := by
  intro g
  have hg : g.val ≠ 0 := by
    intro h
    apply a.nonzero s hs hn
    change a.target s = 0
    rw [← g.property,h,LinearMap.zero_comp]
  obtain ⟨x,hx,he,hx'⟩ := (a.graph s g).mpr ⟨hs,hz,hg,g.property⟩
  exact ⟨⟨x,mem_filter.mpr ⟨hx,he⟩⟩,Subtype.ext hx'⟩

theorem exact_fibre (hs : s ∈ S.A.feasible S.t S.z) (hn : s.Nonempty) :
    (cell S s).card = Nat.card (Idele.residual a.f) := by
  obtain ⟨hm,he,hz⟩ := Letters.mem_feasible.mp hs
  obtain ⟨g,hg⟩ := (a.compatible hm).mpr he
  let e := Equiv.ofBijective (a.toLift s) ⟨a.toLift_inj s,a.toLift_onto s hm hz hn⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
    Nat.card_congr (e.trans (Idele.fibre a.f (a.target s) ⟨g,hg⟩))

theorem at_most : (cell S s).card ≤ Nat.card (Idele.residual a.f) := by
  rcases (cell S s).eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  let e := Idele.fibre a.f (a.target s) (a.toLift s ⟨x,hx⟩)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
    Nat.card_le_card_of_injective _ (e.injective.comp (a.toLift_inj s))

include a in
theorem cft : S.CFT M := by
  constructor
  · intro x hx
    obtain ⟨hm,hz,_,he⟩ := a.facts x hx
    exact Letters.mem_feasible.mpr ⟨hm,(a.compatible hm).mp ⟨_,he⟩,hz⟩
  · intro s hs hn
    obtain ⟨hm,he,hz⟩ := Letters.mem_feasible.mp hs
    obtain ⟨g,hg⟩ := (a.compatible hm).mpr he
    obtain ⟨x,_⟩ := a.toLift_onto s hm hz hn ⟨g,hg⟩
    exact ⟨x,mem_filter.mp x.property⟩
  intro s
  exact (Nat.cast_le.mpr (a.at_most s)).trans a.classBound

end Sheet.Presentation

end Relative
