import Relative.Family

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Family
variable {β Ω Γ κ ι Q : Type}
    (D : Family β Ω Γ κ ι Q)

def usable (i) := D.primes i \ D.places i

variable {P F : Type} [AddCommGroup F]

/-- Raw local multiplicities at every prime outside S and the pattern. -/
structure Marks (i : β) (A : Letters P Q κ F) : Prop where
  into : ∀ p ∈ A.all, A.base p ∈ D.usable i
  logNorm : ∀ p ∈ A.all, A.g p = D.g (A.base p)
  colour : ∀ p ∈ A.all, A.color p = D.colour (A.base p)
  count : ∀ v ∈ D.usable i, (#{p ∈ A.all | A.base p = v} : ℝ) =
    if D.norm v % D.G.l = 1 then D.G.k else 0

namespace Marks
variable {D} {i : β} {A : Letters P Q κ F} (h : D.Marks i A)
include h

theorem sum (f : Q → ℝ) :
    ∑ p ∈ A.all, exp (-A.g p) * f (A.base p) =
      ∑ v ∈ D.usable i, D.w v * f v := by
  rw [← sum_fiberwise_of_maps_to h.into]
  refine sum_congr rfl fun v hv => ?_
  have he : D.w v = (#{p ∈ A.all | A.base p = v} : ℝ) * exp (-D.g v) := by
    rw [h.count v hv,w]
    split <;> simp
  rw [he,mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun p hp => ?_
  rw [h.logNorm p (mem_filter.mp hp).1,(mem_filter.mp hp).2]

theorem restrict (R : Q → Prop) [DecidablePred R] (f : Q → ℝ) :
    ∑ p ∈ A.all with R (A.base p), exp (-A.g p) * f (A.base p) =
      ∑ v ∈ D.usable i with R v, D.w v * f v := by
  simpa only [sum_filter,mul_ite,mul_zero] using
    h.sum (fun v => if R v then f v else 0)

theorem rates : A.pool.rates = D.a i := by
  funext c
  have he := h.restrict (fun v => D.colour v = c) (fun _ => 1)
  simp only [mul_one] at he
  have hs : A.pool.batch c = A.all.filter (fun p => D.colour (A.base p) = c) := by
    refine filter_congr fun p hp => ?_
    change A.color p = c ↔ _
    rw [h.colour p hp]
  rw [Pool.rates,hs]
  exact he

theorem fibre (V : Finset P) (hs : V ⊆ A.all) (p) (hp : p ∈ V) :
    (#{q ∈ V | A.base p = A.base q} : ℝ) ≤ D.G.k := by
  have hv := h.into p (hs hp)
  have hb := Nat.cast_le (α := ℝ) |>.mpr
    (card_le_card (filter_subset_filter (fun q => A.base q = A.base p) hs))
  rw [h.count _ hv] at hb
  conv_lhs => arg 1; arg 1; arg 1; ext q; rw [eq_comm]
  exact hb.trans (by split <;> first | exact le_rfl | exact D.G.k_pos.le)

end Marks
end Family

end Relative
