import Relative.Central

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Pivot

variable {κ : Type*} {I : Finset κ} {ν : κ → ℝ} {A R : ℝ}

def free (I : Finset κ) (n : κ → ℕ) (c : κ) := if c ∈ I then 0 else n c

def choices (I : Finset κ) (ν : κ → ℝ) (R : ℝ) (c : κ) : Finset ℕ :=
  if c ∈ I then {0} else (range (⌊R⌋₊+1)).image (fun j => ⌊ν c⌋₊ + j)

variable [Fintype κ]

def seeds (I : Finset κ) (ν : κ → ℝ) (R : ℝ) :=
  Fintype.piFinset (choices I ν R)

theorem many_seeds (hr : 0 ≤ R) :
    R ^ Fintype.card κ ≤ (seeds I ν R).card * R ^ I.card := by
  have h (i : κ) : R ≤ (choices I ν R i).card * (if i ∈ I then R else 1 : ℝ) := by
    by_cases hi : i ∈ I
    · simp [hi,choices]
    simp only [choices,if_neg hi,mul_one,card_image_of_injective _ (add_right_injective _)]
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one R).le
  have hp := prod_le_prod (s := univ) (fun _ _ => hr) (fun i _ => h i)
  rw [prod_const,card_univ,prod_mul_distrib,← prod_filter,filter_mem_eq_inter,univ_inter,
    prod_const] at hp
  rw [seeds,Fintype.card_piFinset,Nat.cast_prod]
  exact hp

theorem seed_coord {s : κ → ℕ} (hs : s ∈ seeds I ν R) (h : ∀ c, Pois.Band A R (ν c))
    (i : κ) : (i ∈ I → s i = 0) ∧ (i ∉ I → |(s i : ℝ) - ν i| ≤ R) := by
  have hi := Fintype.mem_piFinset.mp hs i
  constructor
  · intro hi'
    simpa [choices,hi'] using hi
  intro hi'
  rw [choices, if_neg hi',mem_image] at hi
  obtain ⟨m,hm,he⟩ := hi
  have hr := (h i).scale
  have hm' : (m : ℝ) ≤ R := (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hm))).trans
    (Nat.floor_le (by linarith))
  rw [← he,Nat.cast_add,abs_le]
  constructor <;> linarith [Nat.floor_le (h i).pos.le,Nat.lt_floor_add_one (ν i),
    Nat.cast_nonneg (α := ℝ) m]

end Pivot

end Relative
