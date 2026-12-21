import Relative.Base
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology

variable {G H J : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]

/-- The exponent of the specified prime in the group order. -/
def v (l : ℕ) (M : Type*) : ℕ := (Nat.card M).factorization l

/-- Torsion of level l. -/
def tor (l : ℕ) (M : Type*) [AddCommGroup M] : AddSubgroup M :=
  (nsmulAddMonoidHom (α := M) l).ker

@[simp] theorem mem_tor {l : ℕ} {x : G} : x ∈ tor l G ↔ l • x = 0 := Iff.rfl

theorem order_map (f : G →+ H) :
    Nat.card f.ker * Nat.card f.range = Nat.card G := by
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv,
      ← AddSubgroup.index_eq_card, AddSubgroup.card_mul_index]

theorem order_onto (f : G →+ H) (hf : Function.Surjective f) :
    Nat.card f.ker * Nat.card H = Nat.card G := by
  convert order_map f using 2
  rw [AddMonoidHom.range_eq_top.mpr hf, AddSubgroup.card_top]

theorem order_exact (f : G →+ H) (g : H →+ J) (hi : Function.Injective f)
    (he : f.range = g.ker) (hs : Function.Surjective g) :
    Nat.card G * Nat.card J = Nat.card H := by
  rw [Nat.card_congr (AddMonoidHom.ofInjective hi).toEquiv, he]
  exact order_onto g hs

variable {l : ℕ}

theorem v_congr {M N : Type*} (h : Nat.card M = Nat.card N) : v l M = v l N :=
  congrArg (fun n : ℕ => n.factorization l) h

theorem v_count {M N L : Type*} [Finite L] [Nonempty L]
    (h : Nat.card M * Nat.card N = Nat.card L) :
    v l M + v l N = v l L := by
  have e : Nat.card M * Nat.card N ≠ 0 := h.symm ▸ Nat.card_pos.ne'
  unfold v
  rw [← h, Nat.factorization_mul (left_ne_zero_of_mul e) (right_ne_zero_of_mul e)]
  rfl

theorem v_map [Finite G] (f : G →+ H) :
    v l f.ker + v l f.range = v l G := v_count (order_map f)

theorem v_onto [Finite G] (f : G →+ H) (hf : Function.Surjective f) :
    v l f.ker + v l H = v l G := v_count (order_onto f hf)

theorem v_exact [Finite H] (f : G →+ H) (g : H →+ J) (hi : Function.Injective f)
    (he : f.range = g.ker) (hs : Function.Surjective g) :
    v l G + v l J = v l H := v_count (order_exact f g hi he hs)

theorem v_sub [Finite G] (S : AddSubgroup G) : v l S ≤ v l G := by
  exact (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
    S.card_addSubgroup_dvd_card l

theorem v_inj [Finite H] (f : G →+ H) (h : Function.Injective f) : v l G ≤ v l H := by
  have e : v l G = v l f.range := v_congr (Nat.card_congr (AddMonoidHom.ofInjective h).toEquiv)
  rw [e]
  exact v_sub _

theorem v_killed [Finite G] (hl : l.Prime) (h : ∀ x : G, l • x = 0) :
    Nat.card G = l ^ v l G := by
  letI : Fact l.Prime := ⟨hl⟩
  have hP : IsPGroup l (Multiplicative G) := by
    intro x
    refine ⟨1, ?_⟩
    rw [pow_one]
    exact h x.toAdd
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
  rw [← Nat.card_congr (Multiplicative.ofAdd (α := G))] at hn
  unfold v
  rw [hn, Nat.factorization_pow_self hl]

theorem v_tor_zero [Finite G] (hl : l.Prime) (h : v l (tor l G) = 0) : v l G = 0 := by
  letI : Fact l.Prime := ⟨hl⟩
  letI := Fintype.ofFinite G
  have hs : Nat.card (tor l G) = 1 := by
    rw [v_killed hl (fun x : tor l G => by
      apply Subtype.ext
      exact x.property), h, pow_zero]
  haveI := (Nat.card_eq_one_iff_unique.mp hs).1
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [Nat.card_eq_fintype_card]
  intro hd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card l hd
  have hx0 : x ∈ tor l G := (mem_tor.mpr (hx ▸ addOrderOf_nsmul_eq_zero x))
  have hz : x = 0 := congrArg Subtype.val (Subsingleton.elim (⟨x,hx0⟩ : tor l G) 0)
  rw [hz, addOrderOf_zero] at hx
  exact hl.ne_one hx.symm

end Cohomology

end Relative
