import Relative.EulerUpper
import Relative.Intensity

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- For one fixed tuple, log norm is g and the functional is value.
Each letter is a pair consisting of a prime and a nonzero local mark. -/
structure Letters (P Q κ F : Type*) [AddCommGroup F] where
  all : Finset P
  base : P → Q
  color : P → κ
  g : P → ℝ
  nn : ∀ p, 0 ≤ g p
  same : ∀ p q, base p = base q → g p = g q
  value : P → F

namespace Letters
variable {P Q κ F : Type*} [AddCommGroup F] (A : Letters P Q κ F)

def pool : Pool P Q κ where
  all := A.all
  base := A.base
  color := A.color
  w := fun p => exp (- A.g p)
  nn := fun _ => (exp_pos _).le

def sumVal (s : Finset P) : F := ∑ p ∈ s, A.value p

def feasible (b : F) (z : ℝ) :=
  A.pool.sets.filter (fun s => A.sumVal s = b ∧ charge A.g s ≤ z)

def aim (v : F) := A.all.filter (fun p => A.value p = v)

def small (y : ℝ) (s : Finset P) := s.filter fun p => A.g p ≤ y

def big (y : ℝ) (s : Finset P) := s.filter fun p => y < A.g p

def tiny (b : F) (z : ℝ) := (A.feasible b z).filter fun s => charge A.g s ≤ z / 2

def excess (b : F) (y z : ℝ) :=
  (A.feasible b z).filter fun s => z / 4 < charge A.g (A.small y s)

def regular (b : F) (y z : ℝ) :=
  (A.feasible b z).filter fun s => z / 4 ≤ charge A.g (A.big y s)

theorem weight_exp (s : Finset P) : A.pool.weight s = exp (-charge A.g s) := by
  simp only [Pool.weight,pool,charge,← exp_sum,sum_neg_distrib]

theorem split (y : ℝ) (s : Finset P) :
    charge A.g (A.small y s) + charge A.g (A.big y s) = charge A.g s := by
  unfold charge small big
  rw [← sum_union]
  · have he : s.filter (fun p => A.g p ≤ y) ∪ s.filter (fun p => y < A.g p) = s := by
      ext p
      simp only [mem_union,mem_filter,← and_or_left,le_or_gt, and_true]
    rw [he]
  · exact disjoint_left.mpr (fun p hp hq => (mem_filter.mp hq).2.not_ge (mem_filter.mp hp).2)

variable {A} {b : F} {y z : ℝ} {s : Finset P}

@[simp] theorem mem_feasible :
    s ∈ A.feasible b z ↔ s ∈ A.pool.sets ∧ A.sumVal s = b ∧ charge A.g s ≤ z :=
  mem_filter

theorem subset (h : s ∈ A.feasible b z) : s ⊆ A.all :=
  (Pool.mem_sets.mp (mem_feasible.mp h).1).1

theorem cover (h : s ∈ A.feasible b z) :
    s ∈ A.regular b y z ∨ s ∈ A.tiny b z ∪ A.excess b y z := by
  by_cases ht : charge A.g s ≤ z/2
  · exact Or.inr (mem_union.mpr (Or.inl (mem_filter.mpr ⟨h,ht⟩)))
  by_cases hu : z/4 < charge A.g (A.small y s)
  · exact Or.inr (mem_union.mpr (Or.inr (mem_filter.mpr ⟨h,hu⟩)))
  exact Or.inl (mem_filter.mpr ⟨h,by linarith [A.split y s]⟩)

end Letters

end Relative
