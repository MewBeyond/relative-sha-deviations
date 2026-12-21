import Relative.KummerSize

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Completion

/-- Density bounds before smoothing. Multiplicity is the number of marks;
d is the cyclotomic degree, not the degree of the original base field. -/
theorem density_bracket {v κ m : ℝ} (B : ℝ)
    (hv : exp B ≤ v) (hu : v ≤ κ * exp B) (hm : 1 ≤ m) :
    (1 / κ) * exp (-B) ≤ m / v ∧ m / v ≤ m * exp (-B) := by
  have hv' := lt_of_lt_of_le (exp_pos _) hv
  have hm' : 0 ≤ m := by linarith
  have hk : 0 < κ := pos_of_mul_pos_left (hv'.trans_le hu) (exp_pos _).le
  rw [exp_neg,← div_eq_mul_inv,← div_eq_mul_inv]
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right hm (mul_pos hk (exp_pos B)).le]
  · exact div_le_div_of_nonneg_left hm' (exp_pos _) hv

/-- Sum the relative different bound over the possible ramified places.
The last local term is bounded globally by the norm of the relative degree. -/
theorem discriminant {α : Type*} (s : Finset α) (cost wild size : α → ℝ)
    {D n base b T a : ℝ} (hn : 0 ≤ n)
    (tower : D ≤ n * base + ∑ i ∈ s, cost i)
    (localBound : ∀ i ∈ s, cost i ≤ n * size i + wild i)
    (wildSum : ∑ i ∈ s, wild i ≤ n * log n)
    (places : ∑ i ∈ s, size i ≤ base + a * b * exp T) :
    D ≤ n * (2 * base + a * b * exp T + log n) := by
  have e := sum_le_sum localBound
  rw [sum_add_distrib,← mul_sum] at e
  linarith only [tower,e,wildSum,mul_le_mul_of_nonneg_left places hn]

/-- A convenient single discriminant envelope. Here B=b log l. -/
theorem disc_envelope {b B T C D n : ℝ} (hB : 0 ≤ B) (hb : 0 ≤ b)
    (ht : 0 ≤ T) (hn : 1 ≤ n) (hc : 1 ≤ C) (hn' : n ≤ C * exp B)
    (hd : D ≤ n * (C + C * b * exp T + log n)) :
    D ≤ (2 * C^2) * exp (2 * (b + B + T)) := by
  have hC : 0 < C := by linarith
  have hn0 : 0 < n := by linarith
  have h1 : n ≤ C * exp (b+B+T) := hn'.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hC.le)
  have h2 : C + C * b * exp T ≤ C * exp (b+B+T) := by
    calc
      _ ≤ C * exp T + C * b * exp T :=
        add_le_add (le_mul_of_one_le_right hC.le (one_le_exp_iff.mpr ht)) le_rfl
      _ = C * (b+1) * exp T := by ring
      _ ≤ C * exp b * exp T := by gcongr; exact add_one_le_exp _
      _ ≤ _ := by
        rw [mul_assoc, ← exp_add]
        gcongr
        linarith
  have h3 : C + C * b * exp T + log n ≤ 2 * (C * exp (b+B+T)) := by
    linarith [log_le_sub_one_of_pos hn0]
  have hln := log_nonneg hn
  refine hd.trans ((mul_le_mul h1 h3 (by positivity) (by positivity)).trans_eq ?_)
  rw [two_mul (b + B + T), exp_add (b + B + T) (b + B + T)]
  ring

end Completion

end Relative
