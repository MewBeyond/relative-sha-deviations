import Relative.Pivot
import Relative.Seeds

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι]
variable {B : κ → ι → ℝ} {I : Finset κ} {L : ℝ}

namespace Pivot

variable {ν : κ → ℝ} {A D R : ℝ} {y : ι → ℝ}

theorem diameter_card (s : Finset (κ → ℕ)) {D : ℝ}
    (hd : ∀ n ∈ s, ∀ m ∈ s, ∀ c, |(n c : ℝ) - m c| ≤ D) :
    s.card ≤ (2*⌈D⌉₊+1)^Fintype.card κ := by
  rcases s.eq_empty_or_nonempty with h|⟨m,hm⟩
  · simp [h]
  let a (c : κ) := Icc (m c - ⌈D⌉₊) (m c + ⌈D⌉₊)
  have hs : s ⊆ Fintype.piFinset a := by
    intro n hn
    refine Fintype.mem_piFinset.mpr fun c => ?_
    obtain ⟨hl,hu⟩ := abs_le.mp ((hd n hn m hm c).trans (Nat.le_ceil D))
    unfold a
    rw [mem_Icc,tsub_le_iff_right]
    constructor
    · apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_add]; linarith
    · apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_add]; linarith
  apply (card_le_card hs).trans
  rw [Fintype.card_piFinset,← card_univ,← prod_const]
  refine prod_le_prod' fun i _ => ?_
  unfold a
  rw [Nat.card_Icc]
  omega

def boxes (κ : Type*) [Fintype κ] (L H : ℝ) : ℝ :=
  ((2*⌈L*(H+H)⌉₊+1 : ℕ) : ℝ)^Fintype.card κ

theorem boxes_pos (κ : Type*) [Fintype κ] (L H : ℝ) : 0 < boxes κ L H := by
  unfold boxes
  positivity

theorem fibre (p : Pivot B I L) {W : Finset (κ → ℕ)}
    {H : ℝ} (hw : ∀ n ∈ W, dist (grid B n) y ≤ H) (s) :
    (#{n ∈ W | free I n = s} : ℝ) ≤ boxes κ L H := by
  rw [boxes,← Nat.cast_pow,Nat.cast_le]
  refine diameter_card _ ?_
  intro n hn m hm c
  obtain ⟨h1,h2⟩ := mem_filter.mp hn
  obtain ⟨h3,h4⟩ := mem_filter.mp hm
  let x := (fun i => (n i:ℝ)) - (fun i => (m i:ℝ))
  have h5 : Supported I x := by
    intro i hi
    have h6 : n i = m i := by simpa [free,hi] using congrFun (h2.trans h4.symm) i
    simp [x,h6]
  apply (coord_le x c).trans
  refine (p.control x h5).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans p.one))
  rw [show project B x = grid B n - grid B m from map_sub _ _ _,← dist_eq_norm]
  exact (dist_triangle _ y _).trans (add_le_add (hw _ h1) (by rw [dist_comm]; exact hw _ h3))

end Pivot

end Relative
