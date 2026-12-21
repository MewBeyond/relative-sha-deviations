import Relative.Different

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Completion

variable {b B T a D C I m : ℝ}

/-- All the eventual constant restrictions in this lemma depend only on T.
The lower cutoff used later is even larger than 16 (b+B+T). -/
theorem growth (hb : 0 ≤ b) (hB : 0 ≤ B) (ht : 16 ≤ T)
    (ha : 16 * (b+B+T) ≤ a) :
    256 ≤ a ∧ B ≤ a/16 ∧ T ≤ a/16 ∧ a ≤ exp (a/8) := by
  have h : 256 ≤ a := by linarith
  refine ⟨h,by linarith,by linarith,?_⟩
  have he := add_one_le_exp (a/16)
  rw [show a/8 = a/16+a/16 by ring,exp_add]
  nlinarith [exp_pos (a/16),mul_le_mul_of_nonneg_left he (exp_pos (a/16)).le]

theorem log_cost (ha : 16 * (b+B+T) ≤ a) (h0 : 0 ≤ a) (ht : T ≤ a/16) (hc : C ≤ exp T)
    (hD : D ≤ C * exp (2 * (b+B+T))) : D ≤ exp (a/4) := by
  calc
    _ ≤ exp T * exp (2 * (b+B+T)) := hD.trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
    _ ≤ _ := by rw [← exp_add,exp_le_exp]; linarith

theorem smooth_error (ha : 0 ≤ a) (ht : T ≤ a/16) (hc : C ≤ exp T)
    (hI : 8 ≤ I * exp T) (hi : 0 ≤ I) (hd : 0 ≤ D) (hD : D ≤ exp (a/4)) :
    C * D * exp (a/2) ≤ I * exp a / 8 := by
  have hu : C * D * exp (a/2) ≤ exp (13*a/16) := by
    calc
      _ ≤ exp T * exp (a/4) * exp (a/2) := by gcongr
      _ ≤ _ := by rw [← exp_add,← exp_add,exp_le_exp]; linarith
  have h : 8 * exp (13*a/16) ≤ I * exp a := by
    calc
      _ ≤ I * exp T * exp (13*a/16) := by gcongr
      _ ≤ _ := by rw [mul_assoc,← exp_add]; gcongr; linarith
  linarith

theorem discard_error {L : ℝ} (ha : 0 ≤ a) (ht : T ≤ a/16) (hb : B ≤ a/16)
    (hc : C ≤ exp T) (h0 : 0 ≤ C) (hI : 16 ≤ m * I * exp T) (hi : 0 ≤ m * I)
    (h : a ≤ exp (a/8)) (hL : L ≤ exp (a/4)) :
    C * (a * exp (a/2) + L) ≤ m * I / 8 * exp (-B) * exp a := by
  have he : a * exp (a/2) + L ≤ 2 * exp (10*a/16) := by
    have h1 : a * exp (a/2) ≤ exp (10*a/16) := by
      refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]
      linarith
    have h2 : exp (a/4) ≤ exp (10*a/16) := exp_le_exp.mpr (by linarith)
    linarith
  have hu : C * (a * exp (a/2) + L) ≤ 2 * exp (11*a/16) := by
    calc
      _ ≤ exp T * (2 * exp (10*a/16)) :=
        (mul_le_mul_of_nonneg_left he h0).trans (mul_le_mul_of_nonneg_right hc (by positivity))
      _ ≤ _ := by rw [mul_left_comm,← exp_add]; gcongr; linarith
  have hv : 16 * exp (11*a/16) ≤ m * I * exp (-B) * exp a := by
    calc
      _ ≤ m * I * exp T * exp (11*a/16) := mul_le_mul_of_nonneg_right hI (exp_pos _).le
      _ ≤ _ := by
        rw [mul_assoc, mul_assoc (m*I) (exp (-B)), ← exp_add,← exp_add]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hi
  linarith

end Completion

end Relative
