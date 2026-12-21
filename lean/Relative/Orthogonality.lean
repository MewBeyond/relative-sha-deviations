import Relative.Orders
import Mathlib.Analysis.Complex.Basic

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology
variable {G H A T : Type*} [AddCommGroup G] [AddCommGroup H]
  [AddCommGroup A] [AddCommGroup T]

/-- Multiplicative notation after mapping the Cassels--Tate values to roots of unity. -/
structure Perfect (c : G → H → ℂ) : Prop where
  add₁ : ∀ a b y, c (a + b) y = c a y * c b y
  add₂ : ∀ x a b, c x (a + b) = c x a * c x b
  left : ∀ x, (∀ y, c x y = 1) ↔ x = 0
  right : ∀ y, (∀ x, c x y = 1) ↔ y = 0

theorem char_sum [Fintype G] (χ : G → ℂ) (hc : ∀ x y, χ (x+y) = χ x * χ y) :
    ∑ x, χ x = if ∀ x, χ x = 1 then (Nat.card G : ℂ) else 0 := by
  split
  · rename_i h
    simp [h,Nat.card_eq_fintype_card]
  · rename_i h
    obtain ⟨x,hx⟩ := not_forall.mp h
    have he : χ x * (∑ y, χ y) = 1 * (∑ y, χ y) := by
      rw [one_mul, mul_sum]
      simp_rw [← hc]
      exact Equiv.sum_comp (Equiv.addLeft x) χ
    by_contra hn
    exact hx (mul_right_cancel₀ hn he)

variable {c : G → H → ℂ}

namespace Perfect

theorem sizes [Finite G] [Finite H] (hc : Perfect c) : Nat.card G = Nat.card H := by
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite H
  have h1 (x : G) : ∑ y, c x y = if x = 0 then (Nat.card H : ℂ) else 0 := by
    simp only [char_sum (c x) (hc.add₂ x), hc.left]
  have h2 (y : H) : ∑ x, c x y = if y = 0 then (Nat.card G : ℂ) else 0 := by
    simp only [char_sum (fun x => c x y) (fun a b => hc.add₁ a b y), hc.right]
  have he : (∑ x, ∑ y, c x y) = ∑ y, ∑ x, c x y := sum_comm
  simp only [h1,h2] at he
  simp only [sum_ite_eq',mem_univ,if_true] at he
  exact_mod_cast he.symm

theorem ann [Finite G] [Finite H] (hc : Perfect c) (B : AddSubgroup G)
    (N : AddSubgroup H) (he : ∀ y, (∀ x : B, c x.val y = 1) ↔ y ∈ N) :
    Nat.card B * Nat.card N = Nat.card G := by
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite H
  letI := Fintype.ofFinite B
  letI := Fintype.ofFinite N
  have h1 (x : B) : ∑ y, c x.val y = if x = 0 then (Nat.card H : ℂ) else 0 := by
    simp only [char_sum (c x.val) (hc.add₂ x.val), hc.left]
    simp
  have h2 (y : H) : ∑ x : B, c x.val y =
      (Nat.card B : ℂ) * if y ∈ N then 1 else 0 := by
    simp only [char_sum (fun x : B => c x.val y) (fun a b => hc.add₁ a.val b.val y), he]
    simp
  have ht : (∑ x : B, ∑ y, c x.val y) = ∑ y, ∑ x : B, c x.val y := sum_comm
  simp only [h1,h2,sum_ite_eq',mem_univ,if_true,← mul_sum, sum_boole] at ht
  have eq : Nat.card N = #{y | y ∈ N} := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype (· ∈ N)
  rw [hc.sizes,eq]
  exact_mod_cast ht.symm

theorem adjoint [Finite G] [Finite H] (hc : Perfect c) {d : A → T → ℂ} (hd : Perfect d)
    (f : A →+ G) (g : H →+ T) (ha : ∀ x y, c (f x) y = d x (g y)) :
    Nat.card (G ⧸ f.range) = Nat.card g.ker := by
  have he : ∀ y, (∀ x : f.range, c x.val y = 1) ↔ y ∈ g.ker := by
    intro y
    rw [AddMonoidHom.mem_ker,← hd.right]
    constructor
    · intro h x
      rw [← ha]
      exact h ⟨_,x,rfl⟩
    · rintro h ⟨_,x,rfl⟩
      exact (ha x y).trans (h x)
  apply Nat.mul_left_cancel (Nat.card_pos (α := f.range))
  rw [hc.ann _ _ he,← AddSubgroup.index_eq_card,AddSubgroup.card_mul_index]

end Perfect
end Cohomology

end Relative
