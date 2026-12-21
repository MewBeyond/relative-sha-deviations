import Relative.Panel

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- Members of the family are field labels. A generator lives on one sheet,
indexed by a fixed tuple and one nonzero value at each inert prime. -/
structure Census (P Q κ F χ τ Ω : Type*) [AddCommGroup F] where
  fields : Finset Ω
  fixed : Finset τ
  mult : ℕ
  inert : ℕ
  sheet : (τ × (Fin inert → Fin mult)) → Sheet P Q κ F χ
  field : (τ × (Fin inert → Fin mult)) → χ → Ω

namespace Census
variable {P Q κ F χ τ Ω : Type*} [AddCommGroup F] (C : Census P Q κ F χ τ Ω)

def labels := C.fixed ×ˢ (univ : Finset (Fin C.inert → Fin C.mult))

structure Generators : Prop where
  fixedTuple : C.fixed.Nonempty
  positive : 0 < C.mult
  into : ∀ r ∈ C.labels, ∀ x ∈ (C.sheet r).chars, C.field r x ∈ C.fields
  exactMult : ∀ w ∈ C.fields,
    (∑ r ∈ C.labels, #{x ∈ (C.sheet r).chars | C.field r x = w}) = C.mult

theorem label_count : C.labels.card = C.fixed.card * C.mult ^ C.inert := by
  simp [labels]

variable {C}

theorem labels_pos (h : C.Generators) : 0 < C.labels.card := by
  rw [label_count]
  exact Nat.mul_pos (card_pos.mpr h.fixedTuple) (pow_pos h.positive _)

theorem tally (h : C.Generators) (f : Ω → ℝ) :
    ∑ r ∈ C.labels, ∑ x ∈ (C.sheet r).chars, f (C.field r x) =
      (C.mult : ℝ) * ∑ w ∈ C.fields, f w := by
  have he (r) (hr : r ∈ C.labels) :
      ∑ x ∈ (C.sheet r).chars, f (C.field r x) =
      ∑ w ∈ C.fields, (#{x ∈ (C.sheet r).chars | C.field r x = w} : ℝ) * f w := by
    have hf := sum_fiberwise_of_maps_to (h.into r hr) (fun x => f (C.field r x))
    rw [← hf]
    refine sum_congr rfl fun w _ => ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2
  rw [sum_congr rfl he,sum_comm,mul_sum]
  apply sum_congr rfl
  intro w hw
  rw [← sum_mul,← Nat.cast_sum,h.exactMult w hw]

def measure (C : Census P Q κ F χ τ Ω) (p : Panel) :=
  (C.fixed.card : ℝ) * (C.mult : ℝ) ^ C.inert * p.scale / C.mult

theorem measure_clear (h : C.Generators) (p : Panel) :
    C.mult * C.measure p = (C.labels.card : ℝ) * p.scale := by
  have hc : 0 < (C.mult : ℝ) := by exact_mod_cast h.positive
  rw [measure,label_count,Nat.cast_mul,Nat.cast_pow]
  field_simp

end Census

end Relative
