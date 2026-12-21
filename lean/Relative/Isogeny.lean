import Relative.Orthogonality

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology.Perfect
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {c : G → H → ℂ}

theorem smul_swap (hc : Perfect c) (l : ℕ) (x : G) (y : H) :
    c (l • x) y = c x (l • y) := by
  induction l with
  | zero =>
    rw [zero_smul,zero_smul,(hc.left 0).mpr rfl,(hc.right 0).mpr rfl]
  | succ l ih =>
    rw [succ_nsmul,succ_nsmul,hc.add₁,hc.add₂,ih]

theorem torsion_orders [Finite G] [Finite H] (hc : Perfect c) (l : ℕ) :
    Nat.card (tor l G) = Nat.card (tor l H) := by
  let f := nsmulAddMonoidHom (α := G) l
  let g := nsmulAddMonoidHom (α := H) l
  have he : Nat.card (G ⧸ f.range) = Nat.card g.ker := hc.adjoint hc f g (hc.smul_swap l)
  change Nat.card f.ker = Nat.card g.ker
  apply Nat.mul_left_cancel (Nat.card_pos (α := f.range))
  rw [mul_comm,order_map,← he,← AddSubgroup.index_eq_card,AddSubgroup.card_mul_index]

end Cohomology.Perfect

namespace Cohomology
variable {A R : Type*} [AddCommGroup A] [AddCommGroup R]
  (l : ℕ) (diag : A →+ R) (norm : R →+ A)
  (h : ∀ x : A, norm (diag x) = l • x)

/-- The addition isogeny. -/
def phi : A × norm.ker →+ R := diag.coprod norm.ker.subtype

include h in
theorem phi_kernel (x : A × norm.ker) :
    x ∈ (phi diag norm).ker ↔ l • x.1 = 0 ∧ x.2.val = -diag x.1 := by
  change diag x.1 + x.2.val = 0 ↔ _
  rw [add_eq_zero_iff_neg_eq]
  constructor
  · intro he
    have hn := AddMonoidHom.mem_ker.mp x.2.property
    rw [← he,map_neg,h,neg_eq_zero] at hn
    exact ⟨hn,he.symm⟩
  · exact fun hx => hx.2.symm

def reversePhi : R →+ A × norm.ker :=
  norm.prod ((nsmulAddMonoidHom (α := R) l - diag.comp norm).codRestrict norm.ker (by
    intro u
    change norm (l • u - diag (norm u)) = 0
    rw [map_sub,map_nsmul,h,sub_self]))

theorem phi_reverse (u : R) :
    phi diag norm (reversePhi l diag norm h u) = l • u := by
  change diag (norm u) + (l • u - diag (norm u)) = l • u
  exact add_sub_cancel _ _

theorem reverse_phi (x : A × norm.ker) :
    reversePhi l diag norm h (phi diag norm x) = l • x := by
  have hx : norm (diag x.1 + x.2.val) = l • x.1 := by
    rw [map_add,h,AddMonoidHom.mem_ker.mp x.2.property,add_zero]
  refine Prod.ext hx (Subtype.ext ?_)
  change l • (diag x.1 + x.2.val) - diag (norm (diag x.1 + x.2.val)) = l • x.2.val
  rw [hx,map_nsmul,smul_add,add_sub_cancel_left]

include h in
theorem dual_square (x : A) :
    (norm (diag x), QuotientAddGroup.mk' diag.range (diag x)) =
      (l • x, (0 : R ⧸ diag.range)) := by
  rw [h]
  congr 1
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩

end Cohomology

end Relative
