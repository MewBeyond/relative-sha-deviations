import Relative.PrimeBox

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Letters
variable {P Q κ F : Type*} [AddCommGroup F] (A : Letters P Q κ F)
variable [Fintype κ] [Nonempty κ]

def sectionAt (y : ℝ) (s : Finset P) (c : κ) :=
  (A.big y s).filter fun p => A.color p = c

def largest (y : ℝ) (s : Finset P) : κ :=
  Classical.choose (exists_max_image univ (fun c => charge A.g (A.sectionAt y s c))
    univ_nonempty)

def marked (y : ℝ) (s : Finset P) := A.sectionAt y s (A.largest y s)

def residue (y : ℝ) (s : Finset P) : κ → ℕ :=
  fun i => A.pool.count s i - if i = A.largest y s then 1 else 0

def part (t : F) (y z : ℝ) (n : κ → ℕ) :=
  (A.regular t y z).filter fun s => A.residue y s = n

theorem tag_charge {t : F} {y z : ℝ} {s : Finset P} (hs : s ∈ A.regular t y z) :
    z / 4 ≤ (Fintype.card κ : ℝ) * charge A.g (A.marked y s) := by
  have he := (Classical.choose_spec
    (exists_max_image univ (fun c => charge A.g (A.sectionAt y s c)) univ_nonempty)).2
  have hu : ∑ c, charge A.g (A.sectionAt y s c) ≤ ∑ _ : κ, charge A.g (A.marked y s) :=
    sum_le_sum he
  have hd : ∑ c, charge A.g (A.sectionAt y s c) = charge A.g (A.big y s) :=
    sum_fiberwise (A.big y s) A.color A.g
  rw [hd,sum_const,card_univ,nsmul_eq_mul] at hu
  exact (mem_filter.mp hs).2.trans hu

@[simp] theorem mem_marked {s : Finset P} {p : P} {y : ℝ} :
    p ∈ A.marked y s ↔ (p ∈ s ∧ y < A.g p) ∧ A.color p = A.largest y s := by
  simp only [marked,sectionAt,big,mem_filter]

theorem marked_nonempty {t : F} {y z : ℝ} (hz : 0 < z) {s : Finset P}
    (hs : s ∈ A.regular t y z) : (A.marked y s).Nonempty := by
  by_contra he
  have hu := A.tag_charge hs
  rw [not_nonempty_iff_eq_empty.mp he,charge,sum_empty,mul_zero] at hu
  linarith

theorem marked_fibre {t : F} {y z : ℝ} {s : Finset P} {n : κ → ℕ}
    (hs : s ∈ A.part t y z n) {p : P} (hp : p ∈ A.marked y s) :
    s.erase p ∈ A.pool.fibre n ∧ A.pool.count s = bump (A.color p) n := by
  obtain ⟨hs0,hn0⟩ := mem_filter.mp hs
  subst n
  obtain ⟨⟨hp,_⟩,he⟩ := (A.mem_marked).mp hp
  have hs' := (mem_feasible.mp (mem_filter.mp hs0).1).1
  have hb : A.pool.count s = bump (A.color p) (A.residue y s) := by
    have hn : 0 < A.pool.count s (A.largest y s) :=
      card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,he⟩⟩
    rw [he]
    funext i
    by_cases h : i = A.largest y s
    · subst i
      simp only [residue,bump,if_true]
      omega
    · simp [residue,bump,h]
  exact ⟨(Pool.erase_fibre (Pool.mem_fibre.mpr ⟨hs',hb⟩) hp rfl).1,hb⟩

theorem count_residue {t : F} {y z : ℝ} (hz : 0 < z) {s : Finset P}
    (hs : s ∈ A.regular t y z) :
    A.pool.count s = bump (A.largest y s) (A.residue y s) := by
  obtain ⟨p,hp⟩ := A.marked_nonempty hz hs
  rw [← (A.mem_marked.mp hp).2]
  exact (A.marked_fibre (mem_filter.mpr ⟨hs,rfl⟩) hp).2

end Letters

end Relative
