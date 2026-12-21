import Relative.PoissonLaw
import Relative.Normalization

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Comparison
variable {Ω κ ι : Type*} [Fintype κ] [Fintype ι]
    {s : Finset Ω} {X : Ω → ι → ℝ} {B : κ → ι → ℝ} {a : κ → ℝ}
    {H K U Y c C : ℝ} (h : Comparison s X B a H K U Y c C)

include h
theorem inner_set (room : Room a K U) {L : ℝ} (hl : L ≤ K) (E : Set (ι → ℝ)) :
    Pois.prob a (fun n => grid B n ∈ E ∧ (total n:ℝ) ≤ L) ≤
      (2*C/c) * freq s (fun x => X x ∈ Metric.cthickening H E) := by
  apply (Pois.summable_event h.rates _).tsum_le_of_sum_le
  intro W
  let V := W.filter (fun n => (total n:ℝ) ≤ L)
  let A (n) := grid B n ∈ E
  let f (x) := flag (x ∈ Metric.cthickening H E)
  have hv : ∀ n ∈ V, (total n:ℝ) ≤ K :=
    fun _ hn => (mem_filter.mp hn).2.trans hl
  have he : ∑ n ∈ W, Pois.mass a n * flag (grid B n ∈ E ∧ (total n:ℝ) ≤ L) =
      ∑ n ∈ V, Pois.mass a n * flag (A n) := by
    rw [show V = W.filter (fun n => (total n:ℝ) ≤ L) from rfl,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : (total n:ℝ) ≤ L <;> simp [hn,A,flag]
  have hs := h.lower f (fun n => flag (A n)) (fun _ => flag_nn _) (fun _ => flag_nn _)
    V hv (fun _ _ x hx => flag_mono fun hm =>
      Metric.mem_cthickening_of_dist_le _ _ _ E hm hx)
  rw [Pois.convert_sum a A] at hs
  have hc := h.lo
  have hy := h.scale
  have hm : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (h.realized room))
  have hu := (h.field_count room).2
  have hp : 0 ≤ ∑ n ∈ V, Pois.mass a n * flag (A n) :=
    sum_nonneg fun n _ => mul_nonneg (Pois.mass_nn h.rates n) (flag_nn _)
  rw [he,freq,avg,div_mul_div_comm,le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by have := h.hi; positivity : 0 ≤ 2*C))
  convert mul_le_mul_of_nonneg_left hu (mul_nonneg hp hc.le) using 1 <;> ring

end Comparison

end Relative
