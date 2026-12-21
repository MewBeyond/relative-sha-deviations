import Relative.Absorb
import Relative.Smoothed
import Relative.ExceptionalPrimes

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Completion

variable {P : Type*} (r s : Finset P) (g : P → ℝ)

/-- Prime-by-prime disagreement between the rational-prime sum and
the actual marked alphabet, only on the shell being tested. -/
def diff (a : ℝ) :=
  (shell r g a \ shell s g a) ∪ (shell s g a \ shell r g a)

theorem difference (hg : ∀ p, 0 ≤ g p) (a : ℝ) :
    |rough r g a - rough s g a| ≤ ∑ p ∈ diff r s g a, g p := by
  have hl := sum_split_le (shell r g a) (shell s g a) (diff r s g a) g (by
    intro p hp
    by_cases h : p ∈ shell s g a
    · exact Or.inl h
    exact Or.inr (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hp,h⟩)))) hg
  have hr := sum_split_le (shell s g a) (shell r g a) (diff r s g a) g (by
    intro p hp
    by_cases h : p ∈ shell r g a
    · exact Or.inl h
    exact Or.inr (mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hp,h⟩)))) hg
  unfold rough
  rw [abs_le]
  constructor <;> linarith

variable {r s g}

/-- A single call to the moving prime argument. No restriction on the
torsion-field colour is placed on the last prime. -/
theorem supply (q : P → ℕ) (hg : ∀ p, 0 ≤ g p)
    {b B a T m M C D : ℝ} {F : Bump} {A : Classes P} {low : Finset ℕ}
    (h0 : 0 ≤ b) (hB : 0 ≤ B) (ht : 16 ≤ T) (ha : 16 * (b+B+T) ≤ a)
    (hm : 0 < m) (hM : m * exp (-B) ≤ A.d) (hM' : A.d ≤ M * exp (-B))
    (hc : 0 ≤ C) (hC : C ≤ exp T) (hi : 8 ≤ F.I * exp T) (hi' : 16 ≤ m * F.I * exp T)
    (hd : 0 ≤ D) (hD : D ≤ C * exp (2*(b+B+T)))
    (hL : ∑ i ∈ low, log (i : ℝ) ≤ C * exp (2*(b+B+T)))
    (hr : A.R F r g a D C) (gap : Gap q g (diff r s g a) low a C) :
    m * F.I / 8 * exp (-B) * exp a ≤ rough s g a ∧
    rough s g a ≤ (4 * M + m * F.I / 8) * exp (-B) * exp a := by
  obtain ⟨h1,h2,h3,h4⟩ := growth h0 hB ht ha
  have ha0 : 0 ≤ a := by linarith
  have h5 := smooth_error ha0 h3 hC hi F.positive.le hd (log_cost ha ha0 h3 hC hD)
  obtain ⟨hl,hu⟩ := Classes.sharp hr hg hc hd h5
  have he := (difference r s g hg a).trans
    ((gap.weight ha0 hc hg).trans (discard_error ha0 h3 h2 hC hc hi'
      (mul_pos hm F.positive).le h4 (log_cost ha ha0 h3 hC hL)))
  have hx := mul_le_mul_of_nonneg_right hM (mul_pos F.positive (exp_pos a) |>.le)
  have hy := mul_le_mul_of_nonneg_right hM' (exp_pos a).le
  constructor <;> linarith [abs_le.mp he]

end Completion

end Relative
