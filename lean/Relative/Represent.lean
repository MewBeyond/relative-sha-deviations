import Relative.Orthogonality
import Mathlib.Algebra.Group.AddChar

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {c : G → H → ℂ}

namespace Perfect

/-- Surjectivity onto the actual character group, by a double sum. -/
theorem represents [Finite G] [Finite H] (hc : Perfect c) (χ : AddChar G ℂ) :
    ∃ y, ∀ x, c x y = χ x := by
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite H
  by_contra! h
  let f (y : H) (x : G) := c x y * χ (-x)
  have h1 (y : H) : ∑ x, f y x = 0 := by
    have hm (x z : G) : f y (x+z) = f y x * f y z := by
      unfold f
      rw [hc.add₁,neg_add,χ.map_add_eq_mul]
      ac_rfl
    rw [char_sum _ hm,if_neg]
    intro he
    obtain ⟨x,hx⟩ := h y
    apply hx
    have he' : c x y * χ (-x) = 1 := he x
    calc
      _ = c x y * (χ (-x) * χ x) := by rw [← χ.map_add_eq_mul,neg_add_cancel,
        χ.map_zero_eq_one,mul_one]
      _ = χ x := by rw [← mul_assoc,he',one_mul]
  have h2 (x : G) : ∑ y, f y x = if x = 0 then (Nat.card H : ℂ) else 0 := by
    simp only [f,← sum_mul,char_sum _ (hc.add₂ x),hc.left]
    split
    · next he => rw [he,neg_zero,χ.map_zero_eq_one,mul_one]
    rw [zero_mul]
  have he : (∑ y, ∑ x, f y x) = ∑ x, ∑ y, f y x := sum_comm
  simp only [h1,h2,sum_const_zero,sum_ite_eq',mem_univ,if_true] at he
  exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne') he.symm

theorem separate (hc : Perfect c) {a b : H} (h : ∀ x, c x a = c x b) : a = b := by
  rw [← sub_eq_zero,← hc.right]
  intro x
  rw [sub_eq_add_neg,hc.add₂,h,← hc.add₂,add_neg_cancel]
  exact (hc.right 0).mpr rfl x

end Perfect

/-- Descend a character through an arbitrary subgroup in its kernel. -/
def charLift (χ : AddChar G ℂ) (N : AddSubgroup G) (h : ∀ x ∈ N, χ x = 1) :
    AddChar (G ⧸ N) ℂ :=
  AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift N χ.toAddMonoidHom (fun x hx => h x hx))

theorem charLift_mk (χ : AddChar G ℂ) (N : AddSubgroup G) (h : ∀ x ∈ N, χ x = 1) (x : G) :
    charLift χ N h (QuotientAddGroup.mk x) = χ x := rfl

end Cohomology

end Relative
