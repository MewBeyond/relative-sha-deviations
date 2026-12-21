import Relative.CasselsTate

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology.Descent.Isogeny

theorem log_ratio {a b l d k : ℕ} (ha : 0 < a) (hb : 0 < b) (hl : 1 < l)
    (he : a * l ^ k = b * l ^ d) :
    log ((a : ℝ) / b) / log l = (d : ℝ) - k := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hl' : 1 < (l : ℝ) := by exact_mod_cast hl
  have h0 : 0 < (l : ℝ) := lt_trans zero_lt_one hl'
  have he' : (a : ℝ) * (l : ℝ) ^ k = (b : ℝ) * (l : ℝ) ^ d := by exact_mod_cast he
  have ht := congrArg log he'
  rw [log_mul ha'.ne' (pow_ne_zero _ h0.ne'), log_mul hb'.ne' (pow_ne_zero _ h0.ne'),
    log_pow,log_pow] at ht
  rw [div_eq_iff (log_pos hl').ne',log_div ha'.ne' hb'.ne']
  linarith

variable {E : Descent} {P : E.Isogeny} {l : ℕ} {K : P.Kummer l}
  (h : E.Laws l) (p : P.Laws l K)
include h p

theorem ratio_dimension : P.Y l = (P.D l : ℝ) - P.k l := by
  haveI := p.finiteOver
  haveI := p.finiteA
  haveI := p.finiteB
  have he := log_ratio Nat.card_pos (Nat.mul_pos Nat.card_pos Nat.card_pos)
    h.prime.one_lt (relative_order h p)
  rw [Nat.cast_mul] at he
  exact he

theorem rank_cancellation :
    P.D l + E.r + E.hC l + P.hA l = E.deltaAll l + E.r₀ + P.k l := by
  rw [cokernel_dim h p]
  have hi := image_dimension h
  obtain ⟨ha,hb,hc⟩ := primal_dimensions h p
  omega

/-- The ratio uses the entire group orders, with both base norm defects subtracted. -/
theorem ratio_exact :
    P.Y l = (E.deltaAll l : ℝ) - E.r + E.r₀ - P.hA l - E.hC l := by
  rw [ratio_dimension h p]
  have he := congrArg (fun n : ℕ => (n : ℝ)) (rank_cancellation h p)
  push_cast at he
  linarith

theorem cokernel_bounds :
    E.deltaAll l ≤ P.D l + E.r + E.sA l + E.sC l ∧
    P.D l + E.r ≤ E.deltaAll l + 2 * E.sC l := by
  rw [cokernel_dim h p]
  have hi := image_dimension h
  obtain ⟨hn,hr,hf,hp⟩ := norm_bounds h
  omega

theorem ratio_bounds :
    |P.Y l + E.r - E.deltaAll l| ≤ (E.sA l : ℝ) + E.sC l := by
  rw [ratio_exact h p]
  have hn : (E.hC l : ℝ) ≤ E.sC l := by exact_mod_cast (norm_bounds h).1
  have hr : (E.r₀ : ℝ) ≤ E.sC l := by exact_mod_cast (norm_bounds h).2.1
  have ha : (P.hA l : ℝ) ≤ E.sA l := by exact_mod_cast (norm_bounds_A h p).1
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (E.sA l),
    Nat.cast_nonneg (α := ℝ) (E.hC l),Nat.cast_nonneg (α := ℝ) (P.hA l),
    Nat.cast_nonneg (α := ℝ) E.r₀]

theorem strict_zero (ha : E.sA l = 0) (hc : E.sC l = 0) :
    P.D l + E.r = E.deltaAll l ∧ P.Y l + E.r = E.deltaAll l := by
  have hi := cokernel_bounds h p
  have hy := ratio_bounds h p
  rw [ha,hc,Nat.cast_zero,zero_add,abs_nonpos_iff] at hy
  exact ⟨by omega,sub_eq_zero.mp hy⟩

theorem quadratic (he : P.hA l = E.hC l) :
    P.Y l = (E.deltaAll l : ℝ) - E.r + E.r₀ - 2 * P.hA l := by
  rw [ratio_exact h p,he]
  ring

end Cohomology.Descent.Isogeny

end Relative
