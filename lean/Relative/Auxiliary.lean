import Relative.FiniteSums

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Auxiliary
variable {P M H : Type*} [AddCommGroup M] [AddCommGroup H]

/-- A finite system of relations has finitely supported lifts inside one fixed set. -/
theorem finite_columns [Finite H] (d : (P →₀ M) →+ H) :
    ∃ F : Finset P, ∀ h ∈ d.range, ∃ a : P →₀ M, a.support ⊆ F ∧ d a = h := by
  letI := Fintype.ofFinite d.range
  let e (x : d.range) := Classical.choose x.property
  refine ⟨univ.biUnion (fun x : d.range => (e x).support),?_⟩
  intro h hh
  let x : d.range := ⟨h,hh⟩
  exact ⟨e x,fun _ ha => mem_biUnion.mpr ⟨x,mem_univ _,ha⟩,Classical.choose_spec hh⟩

theorem away {F : Finset P} {b : P →₀ M} (hb : b.support ⊆ F) (p : P) (hp : p ∉ F) :
    b p = 0 := by
  by_contra h
  exact hp (hb (Finsupp.mem_support_iff.mpr h))

theorem vanish {F : Finset P} {a : P →₀ M} (ha : Disjoint a.support F) (p : P) (hp : p ∈ F) :
    a p = 0 := by
  by_contra h
  exact disjoint_left.mp ha (Finsupp.mem_support_iff.mpr h) hp

theorem split_support {F : Finset P} {a b : P →₀ M}
    (ha : Disjoint a.support F) (hb : b.support ⊆ F) :
    (a+b).support = a.support ∪ b.support := by
  refine Subset.antisymm Finsupp.support_add ?_
  intro p hp
  rw [Finsupp.mem_support_iff,Finsupp.add_apply]
  by_cases h : p ∈ F
  · rw [vanish ha p h,zero_add]
    exact Finsupp.mem_support_iff.mp
      ((mem_union.mp hp).resolve_left (fun hm => disjoint_left.mp ha hm h))
  · rw [away hb p h,add_zero]
    exact Finsupp.mem_support_iff.mp ((mem_union.mp hp).resolve_right (fun hm => h (hb hm)))

/-- The same finite reserve works for every assignment and every attainable right side. -/
theorem complete [Finite H] (d : (P →₀ M) →+ H) (h : H) (hh : h ∈ d.range) :
    ∃ (F : Finset P) (r : (P →₀ M) → P →₀ M),
      (∀ a, d (r a) = h) ∧
      (∀ a, ∀ p ∉ F, r a p = a p) ∧
      Set.InjOn r {a | Disjoint a.support F} ∧
      ∀ a, Disjoint a.support F → ∃ T ⊆ F,
        Disjoint a.support T ∧ (r a).support = a.support ∪ T := by
  obtain ⟨F,hF⟩ := finite_columns d
  have hl (a : P →₀ M) := hF (h - d a)
    (d.range.sub_mem hh (show d a ∈ d.range from ⟨a,rfl⟩))
  choose b hb he using hl
  let r (a) := a + b a
  have hout (a) (p) (hp : p ∉ F) : r a p = a p := by
    simp only [r,Finsupp.add_apply,away (hb a) p hp,add_zero]
  refine ⟨F,r,?_,hout,?_,?_⟩
  · intro a
    rw [show r a = a + b a from rfl, map_add, he, add_sub_cancel]
  · intro x hx y hy eq
    apply Finsupp.ext
    intro p
    by_cases hp : p ∈ F
    · rw [vanish hx p hp, vanish hy p hp]
    · rw [← hout x p hp,← hout y p hp,eq]
  · exact fun a ha => ⟨(b a).support,hb a,Disjoint.mono_right (hb a) ha,split_support ha (hb a)⟩

theorem multiplicity [Finite M] (F : Finset P) (s : Finset (P →₀ M))
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ p ∉ F, a p = b p) :
    s.card ≤ Nat.card M ^ F.card := by
  letI := Fintype.ofFinite M
  let f (a : P →₀ M) (p : F) := a p.val
  have hi : Set.InjOn f ↑s := by
    intro a ha b hb he
    apply Finsupp.ext
    intro p
    by_cases hp : p ∈ F
    · exact congrFun he ⟨p,hp⟩
    · exact h a ha b hb p hp
  have hc := card_le_card_of_injOn f (show Set.MapsTo f ↑s ↑(univ : Finset (F → M))
    from fun _ _ => mem_univ _) hi
  simpa only [card_univ,Fintype.card_fun,Fintype.card_coe,Nat.card_eq_fintype_card] using hc

end Auxiliary

end Relative
