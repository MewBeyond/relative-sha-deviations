import Relative.PrimalData
import Relative.Relaxation

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology.Descent.Isogeny

variable {E : Descent} {P : E.Isogeny} {l : ℕ} {K : P.Kummer l}
  (h : E.Laws l) (p : P.Laws l K)

include p

theorem phiSel_strict : P.phiSel = E.strict := by
  ext u
  rw [phiSel_iff,p.perp]
  exact forall_congr' (fun v => (p.localDuality v _).symm)

theorem injectNorm : Function.Injective K.injectNorm := by
  intro x y he
  apply Subtype.ext
  apply p.ordinary
  rw [← p.pointSquare,← p.pointSquare,he]

theorem perfect_base : E.fC l = v l (tor l P.A) := by
  haveI := p.finiteA
  haveI := p.finiteC
  exact v_congr (p.pairBase.torsion_orders l).symm

theorem cokernel_adjoint :
    Nat.card (P.over ⧸ P.phi.range) = Nat.card P.dual.phiT.ker := by
  haveI := p.finiteOver
  haveI := p.finiteOther
  exact p.pair2.adjoint p.pair1 P.phi P.dual.phiT p.adjoint

include h

theorem cokernel_card :
    Nat.card (P.over ⧸ P.phi.range) = Nat.card (onTor l E.res).range :=
  (cokernel_adjoint p).trans (Dual.kernel_card h p.square)

theorem cokernel_dim : P.D l = E.d l := v_congr (cokernel_card h p)

theorem cokernel_power :
    Nat.card (P.over ⧸ P.phi.range) = l ^ P.D l := by
  haveI := h.finV
  rw [cokernel_card h p,cokernel_dim h p]
  apply v_killed h.prime
  intro x
  exact Subtype.ext (Subtype.ext (mem_tor.mp x.val.property))

omit h in
theorem ker_killed (y : P.phi.ker) : l • y = 0 := by
  obtain ⟨x,rfl⟩ := p.isoOnto y
  rw [← map_nsmul]
  have hx : l • x = 0 := Subtype.ext (p.killed x.val)
  rw [hx,map_zero]

theorem kernel_power :
    Nat.card P.phi.ker = l ^ P.k l := by
  haveI := p.finiteA
  haveI := p.finiteB
  exact v_killed h.prime (ker_killed p)

theorem primal_dimensions :
    v l P.points + E.fC l = E.sA l ∧
    v l P.normImage + P.hA l = v l P.points ∧
    v l P.normImage + P.k l = v l E.strict := by
  haveI := h.finDual
  haveI := Finite.of_injective _ p.ordinary
  rw [perfect_base p,← phiSel_strict p]
  refine ⟨v_exact _ _ p.ordinary p.baseExact p.baseOnto,?_,
    v_exact _ _ (injectNorm p) p.isoExact p.isoOnto⟩
  exact v_count (by rw [← AddSubgroup.index_eq_card,AddSubgroup.card_mul_index])

theorem norm_bounds_A : P.hA l ≤ E.sA l ∧ P.k l ≤ E.sA l := by
  obtain ⟨he,he',he''⟩ := primal_dimensions h p
  have hj := (norm_bounds h).2.2.2
  omega

theorem relative_order :
    Nat.card P.over * l ^ P.k l = (Nat.card P.A * Nat.card P.B) * l ^ P.D l := by
  rw [← kernel_power h p,← cokernel_power h p,← Nat.card_prod P.A P.B,
    ← AddSubgroup.index_eq_card, ← order_map P.phi, ← P.phi.range.card_mul_index]
  ac_rfl

end Cohomology.Descent.Isogeny

end Relative
