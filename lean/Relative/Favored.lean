import Relative.Quotients

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Smith.Quotients
variable {Ω χ ι : Type*} [Fintype ι] (Q : Quotients χ ι)

/-- ν is the product of local fixed-space orders at the ramified primes
outside the enlarged set. The layer of the quotient by a maximizing
submodule is represented somewhere in the same list. -/
def ClosedList : Prop :=
  Nonempty ι ∧ ∃ ν : χ → ι → ℝ, (∀ w i, 0 < ν w i) ∧
    ∀ w i, ∃ j, Q.maximum i w = ν w j / ν w i

variable {Q}

theorem ClosedList.select (c : Q.ClosedList) (w : χ) : ∃ i, Q.maximum i w = 1 := by
  obtain ⟨h,ν,hν,hs⟩ := c
  haveI := h
  obtain ⟨i,_,hi⟩ := exists_max_image univ (ν w) univ_nonempty
  obtain ⟨j,hj⟩ := hs w i
  refine ⟨i,le_antisymm ?_ (Q.trivial i w)⟩
  rw [hj]
  exact (div_le_one (hν w i)).mpr (hi j (mem_univ _))

theorem ClosedList.favored (c : Q.ClosedList)
    {s : Finset Ω} {η : Ω → χ} {rank : Ω → ℝ} {r k L : ℝ}
    (h : ∀ w ∈ s, ∀ i, rank w - r ≤ k * log (Q.sel i (η w)) / L) :
    Q.Favored s η rank r k L := by
  intro w hw
  obtain ⟨i,hi⟩ := c.select (η w)
  exact ⟨i,hi,h w hw i⟩

end Smith.Quotients

end Relative
