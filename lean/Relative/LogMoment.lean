import Relative.Normalization

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- The unnormalised sum is between two multiples of the same exponential. -/
theorem log_strip {N Y c C v w : ℝ} (hy : 0 < Y) (hc : 0 < c) (hC : 0 < C)
    (h : Y * (c/4) * exp (v-w) ≤ N ∧ N ≤ Y * (2*C) * exp (v+w)) :
    log Y + log (c/4) + (v-w) ≤ log N ∧ log N ≤ log Y + log (2*C) + (v+w) := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) h.1
  have h1 := log_le_log (by positivity) h.1
  have h2 := log_le_log hn h.2
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul hy.ne' (by positivity)] at h1 h2
  exact ⟨h1,h2⟩

def logCost (c C : ℝ) := |log (2*C)| + |log (c/4)|

theorem logCost_nn (c C : ℝ) : 0 ≤ logCost c C := by unfold logCost; positivity

namespace Comparison
variable {Ω κ ι : Type*} [Fintype κ] [Fintype ι]
    {s : Finset Ω} {X : Ω → ι → ℝ} {B : κ → ι → ℝ} {a : κ → ℝ}
    {H K U Y c C : ℝ} (h : Comparison s X B a H K U Y c C)

variable (r : Room a K U)
include h r

theorem log_count :
    |log (s.card : ℝ) - (log Y + ∑ i, a i)| ≤ logCost c C := by
  have he := h.field_count r
  have ht := log_strip (v := ∑ i, a i) (w := 0) h.scale h.lo h.hi (by simpa using he)
  rw [abs_le,logCost]
  constructor <;> linarith [abs_nonneg (log (2*C)),abs_nonneg (log (c/4)),
    neg_le_abs (log (c/4)),le_abs_self (log (2*C))]

theorem log_mgf (t : ι → ℝ) (cap : ∀ i, exp (test B t i) ≤ U) :
    |logMoment s X t - lap B a t| ≤ logCost c C + l1 t * H := by
  have he := h.exp_total r t cap
  have ht := log_strip h.scale h.lo h.hi he
  have hh := h.field_count r
  have hn := log_strip (v := ∑ i, a i) (w := 0) h.scale h.lo h.hi (by simpa using hh)
  have hs : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (h.realized r))
  have hp : 0 < ∑ w ∈ s, expo (X w) t := sum_pos (fun _ _ => exp_pos _) (h.realized r)
  rw [logMoment,moment,avg,log_div hp.ne' hs.ne',lap_eq,abs_le,logCost]
  constructor <;> linarith [neg_le_abs (log (c/4)),le_abs_self (log (2*C))]

theorem compact_log_mgf {t : ι → ℝ} {A J : ℝ} (ht : l1 t ≤ A) (hb : ∀ i, ‖B i‖ ≤ J)
    (hu : exp (A*J) ≤ U) :
    |logMoment s X t - lap B a t| ≤ logCost c C + A*H := by
  apply le_trans (h.log_mgf r t (fun i => (exp_le_exp.mpr
    (le_of_abs_le (test_bound B t ht hb i))).trans hu))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht h.radius)

end Comparison

end Relative
