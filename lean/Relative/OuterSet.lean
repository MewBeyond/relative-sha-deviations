import Relative.PoissonLaw
import Relative.Normalization
import Relative.Source

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Census
variable {P Q κ F χ τ Ω ι : Type*} [AddCommGroup F] [Fintype κ] [Nonempty κ] [Fintype ι]
    {C : Census P Q κ F χ τ Ω} {X : Ω → ι → ℝ} {B : κ → ι → ℝ}
    {a : κ → ℝ} {p : Panel}


variable {l : ℕ} {r : Ω → ι → ℝ}

theorem Source.outer_set (h : C.Source l X r B a p) {D : ℝ}
    (hd : 0 ≤ D) (ht : 288 * (p.U*p.E + (D+1)) ≤ p.T)
    (rm : Room a p.capacity p.U) (E : Set (ι → ℝ)) :
    freq C.fields (fun x => (X+r) x ∈ E) ≤ (4*p.cost κ / p.price) *
      (Pois.prob a (fun n => grid B n ∈ Metric.cthickening p.width E) + exp (-D*p.T)) := by
  let f (x : ι → ℝ) := flag (x ∈ E)
  let A (n : κ → ℕ) := grid B n ∈ Metric.cthickening p.width E
  have hc := h.compare
  have he : Envelope B f p.width p.U 1 0 := by
    refine ⟨fun _ => flag_nn _,zero_le_one,fun i => by simpa using rm.tilt,?_⟩
    intro n x _
    simpa only [localTilt,Pi.zero_apply,mul_zero,sum_const_zero,exp_zero,mul_one] using
      (flag_le (x ∈ E))
  have hb := h.upper_cost hd ht _ (fun n => flag (A n)) _ _ _ he
    (fun n => flag_nn _) (fun n x hx => flag_mono fun hx' =>
      Metric.mem_cthickening_of_dist_le _ _ _ E hx' ((dist_comm _ _).le.trans hx))
    (Pois.bounded_sum hc.rates A)
  have hy := hc.scale
  have hm : 0 < (C.fields.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hc.realized rm))
  have hp := hc.lo
  have hh := hc.hi
  have ha := Pois.prob_nn hc.rates A
  have hl := (hc.field_count rm).1
  have hn : 1 ≤ exp (∑ i, a i) := one_le_exp_iff.mpr (sum_nonneg fun i _ => hc.rates i)
  rw [freq,avg,div_le_iff₀ hm]
  apply hb.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hl
    (by change 0 ≤ 4 * p.cost κ / p.price * (Pois.prob a A + exp _); positivity))
  refine (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (exp_pos _).le))
    (mul_pos hy hh).le).trans_eq ?_
  field_simp
  rfl

end Census

end Relative
