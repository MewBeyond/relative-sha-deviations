import Relative.DescentData

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology

theorem local_dimension {l : ℕ} (p : Place) (h : p.defect ≤ p.kummer.range)
    [Finite p.loose] :
    v l p.loose = v l p.kummer.ker + v l p.defect := by
  let i := AddSubgroup.inclusion (show p.kummer.ker ≤ p.loose from by
    intro x hx
    change p.kummer x ∈ p.defect
    rw [AddMonoidHom.mem_ker.mp hx]
    exact zero_mem _)
  let j : p.loose →+ p.defect :=
    (p.kummer.restrict p.loose).codRestrict _ (fun x => x.property)
  have hj : Function.Surjective j := by
    intro y
    obtain ⟨x,hx⟩ := h y.property
    have hx' : x ∈ p.loose := by
      change p.kummer x ∈ p.defect
      rw [hx]
      exact y.property
    exact ⟨⟨x,hx'⟩,Subtype.ext hx⟩
  have he : i.range = j.ker := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact Subtype.ext (AddMonoidHom.mem_ker.mp u.property)
    · intro hx
      exact ⟨⟨x.val, congrArg (fun y : p.defect => y.val) (AddMonoidHom.mem_ker.mp hx)⟩,rfl⟩
  exact (v_exact i j (AddSubgroup.inclusion_injective _) he hj).symm

namespace Descent
variable {E : Descent} {l : ℕ} (h : E.Laws l)
include h

theorem emb_base : Function.Injective E.baseIn :=
  h.emb.comp (fun _ _ he => Subtype.ext he)

theorem finite_points : Finite E.q.ker := by
  haveI : Finite (sel E.q E.inc) := h.finH
  exact Finite.of_injective _ (selIn_injective E.q E.inc)

theorem finite_relaxed : Finite (tor l E.W) := by
  haveI : Finite (sel E.q E.inc) := h.finH
  exact Finite.of_surjective _ (selOut_onto E.q E.inc h.kummer h.emb)

theorem finite_base : Finite (tor l E.loc.ker) := by
  haveI : Finite (sel E.q E.baseIn) := h.finF
  exact Finite.of_surjective _ (selOut_onto E.q E.baseIn h.kummer (emb_base h))

theorem finite_h2 : Finite E.H2 := by
  haveI := finite_points h
  exact Finite.of_surjective _ h.normOnto

theorem finite_inflation : Finite E.res.ker := by
  haveI := finite_relaxed h
  apply Nat.finite_of_card_ne_zero
  rw [← tor_ker_order l E.res h.groupTorsion]
  exact Nat.card_pos.ne'

theorem regular : v l E.q.ker + E.fC l = E.sC l := by
  haveI : Finite (sel E.q E.baseIn) := h.finF
  exact sel_dimension E.q E.baseIn h.kummer (emb_base h)

theorem relaxed : v l E.q.ker + v l (tor l E.W) = v l E.H := by
  haveI : Finite (sel E.q E.inc) := h.finH
  exact sel_dimension E.q E.inc h.kummer h.emb

theorem relaxation :
    v l (tor l E.W) + E.sA l = E.deltaAll l + E.fC l + v l E.strict := by
  have hh := h.gwH
  have he : (∑ p ∈ E.finiteSet, v l (E.data p).loose) =
      ∑ p ∈ E.finiteSet, (v l (E.data p).kummer.ker + v l (E.data p).defect) := by
    apply sum_congr rfl
    intro p hp
    haveI := h.localFinite p hp
    exact local_dimension _ (h.localLift p hp)
  rw [he, sum_add_distrib] at hh
  have hf := h.gwF
  have hb := regular h
  have hr := relaxed h
  unfold sC at hb
  unfold sA deltaAll
  omega

theorem norm_bounds : E.hC l ≤ E.sC l ∧ E.r₀ ≤ E.sC l ∧ E.fC l ≤ E.sC l ∧
    v l E.strict ≤ E.sA l := by
  haveI := finite_points h
  haveI := h.finDual
  have hn := v_onto (l := l) E.normQuot h.normOnto
  have hr := regular h
  have hk := h.rankBound
  refine ⟨?_,by omega,by omega,v_sub _⟩
  unfold hC
  omega

theorem herbrand : E.hC l + E.r = v l E.res.ker + E.r₀ := by
  haveI := finite_h2 h
  haveI := finite_inflation h
  have he := congrArg (fun n : ℕ => n.factorization l) h.lattice
  have hn := h.prime.ne_zero
  simp only [Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero _ hn),
    Finsupp.add_apply,Nat.factorization_pow_self h.prime] at he
  exact he

theorem image_dimension :
    E.d l + E.r + E.hC l + E.sA l =
      E.deltaAll l + E.r₀ + E.fC l + v l E.strict := by
  haveI := finite_relaxed h
  have ht := tor_rank l E.res h.groupTorsion
  have h₁ := relaxation h
  have h₂ := herbrand h
  unfold d
  omega

end Descent
end Cohomology

end Relative
