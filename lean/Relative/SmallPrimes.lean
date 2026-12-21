import Relative.Counting

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Letters
variable {P Q κ F : Type*} [AddCommGroup F] (A : Letters P Q κ F)

variable (V : Finset P)

/-- Bound the collision sum by a prime-square tail. -/
theorem scatter_bound {m : ℝ} (hm : ∀ p ∈ V, (#{q ∈ V | A.base p = A.base q} : ℝ) ≤ m) :
    (A.pool.only V).scatter ≤ m * ∑ p ∈ V, exp (-A.g p)^2 := by
  rw [Pool.scatter,mul_sum]
  refine sum_le_sum fun p hp => ?_
  change exp (-A.g p) * (∑ q ∈ V with A.base p = A.base q, exp (-A.g q)) ≤ _
  have he : (∑ q ∈ V with A.base p = A.base q, exp (-A.g q)) =
      (#{q ∈ V | A.base p = A.base q} : ℝ) * exp (-A.g p) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun q hq => by rw [A.same p q (mem_filter.mp hq).2]
  rw [he,mul_left_comm,sq]
  exact mul_le_mul_of_nonneg_right (hm p hp) (by positivity)

theorem lost (hv : V ⊆ A.all) (c : κ) :
    A.pool.rates c = (A.pool.only V).rates c +
      ∑ p ∈ (A.all \ V) with A.color p = c, exp (-A.g p) := by
  have he : (A.all.filter (fun p => A.color p = c)) \ (V.filter (fun p => A.color p = c)) =
      (A.all \ V).filter (fun p => A.color p = c) := by
    ext x
    simp only [mem_sdiff,mem_filter]
    tauto
  have hr := sum_sdiff (filter_subset_filter (fun p => A.color p = c) hv)
    (f := fun p => exp (-A.g p))
  rw [he,add_comm] at hr
  exact hr.symm

/-- Input bounds for single primes only. V is the fixed lower cutoff /
small-power upper cutoff truncation. -/
structure PrimeSums (z α D G : ℝ) : Prop where
  sub : V ⊆ A.all
  positive : 0 < α
  Dnn : 0 ≤ D
  loss : 0 ≤ G
  full : ∀ c, α + G ≤ A.pool.rates c
  deleted : ∀ c, ∑ p ∈ (A.all \ V) with A.color p = c, exp (-A.g p) ≤ G
  squareTail : ∃ m,
    (∀ p ∈ V, (#{q ∈ V | A.base p = A.base q} : ℝ) ≤ m) ∧
      4 * D^2 * (m * ∑ p ∈ V, exp (-A.g p)^2) ≤ 1
  logarithmic : 4 * D * (∑ p ∈ V, exp (-A.g p) * A.g p) ≤ z/4

variable {A V}

theorem PrimeSums.reserve {z α D G : ℝ} (h : A.PrimeSums V z α D G) :
    A.Reserve V z α D G := by
  refine ⟨h.sub,h.positive,h.loss,?_,?_,?_,h.logarithmic⟩
  · intro c
    linarith [A.lost V h.sub c,h.full c,h.deleted c]
  · intro c
    rw [A.lost V h.sub c]
    exact add_le_add le_rfl (h.deleted c)
  · obtain ⟨m,hm,he⟩ := h.squareTail
    exact (mul_le_mul_of_nonneg_left (A.scatter_bound V hm) (by positivity)).trans he

end Letters

end Relative
