import Relative.Census

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Census
variable {P Q κ F χ τ Ω ι : Type*} [AddCommGroup F] [Fintype κ] [Nonempty κ] [Fintype ι]
    {C : Census P Q κ F χ τ Ω} {X : Ω → ι → ℝ} {B : κ → ι → ℝ}
    {a : κ → ℝ} {p : Panel}

/-- The full finite comparison, obtained from the idèle data, prime
bounds, and displacement bound for each tuple. -/
theorem comparison (g : C.Generators) (q : p.Valid)
    (h : ∀ r ∈ C.labels, (C.sheet r).Inputs (X ∘ C.field r) B a p) :
    Comparison C.fields X B a p.width p.capacity p.U (C.measure p) p.price (p.cost κ) := by
  have hcmp (r) (hr : r ∈ C.labels) := Sheet.compare q (h r hr)
  obtain ⟨r,hr⟩ := card_pos.mp (labels_pos g)
  have he := hcmp r hr
  have hm : 0 < (C.mult : ℝ) := by exact_mod_cast g.positive
  have hf : 0 < (C.labels.card : ℝ) := by exact_mod_cast labels_pos g
  have hp : 0 < C.measure p :=
    pos_of_mul_pos_right ((measure_clear g p).symm ▸ mul_pos hf he.scale) hm.le
  refine ⟨he.radius,hp,he.lo,he.hi,he.rates,?_,?_⟩
  · intro f w hf' hw W hn hb
    apply le_of_mul_le_mul_left _ hm
    rw [← tally g (fun ω => f (X ω)),← mul_assoc,← mul_assoc,measure_clear g p,
        mul_assoc (C.labels.card : ℝ), mul_assoc (C.labels.card : ℝ),
        ← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (hcmp i hi).lower f w hf' hw W hn hb
  · intro f w u R D env hw hb ht
    apply le_of_mul_le_mul_left _ hm
    rw [← tally g (fun ω => f (X ω)),← mul_assoc,← mul_assoc,measure_clear g p,
        mul_assoc (C.labels.card : ℝ), mul_assoc (C.labels.card : ℝ),
        ← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (hcmp i hi).upper f w u R D env hw hb ht

end Census

end Relative
