import Relative.Poisson

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Pois

theorem recursion (a : ℝ) (n : ℕ) :
    ((n : ℝ)+1) * atom a (n+1) = a * atom a n := by
  unfold atom
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

theorem raises {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : (n : ℝ) + 1 ≤ a) :
    atom a n ≤ atom a (n+1) := by
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ)+1 by positivity)
  rw [recursion]
  exact mul_le_mul_of_nonneg_right hn (atom_nn ha n)

theorem falls {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : a ≤ (n : ℝ)+1) :
    atom a (n+1) ≤ atom a n := by
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ)+1 by positivity)
  rw [recursion]
  exact mul_le_mul_of_nonneg_right hn (atom_nn ha n)

theorem mode {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : atom a n ≤ atom a ⌊a⌋₊ := by
  have h1 : ∀ m, n ≤ m → m ≤ ⌊a⌋₊ → atom a n ≤ atom a m := by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ m _ ih =>
      intro he
      exact (ih (by omega)).trans (raises ha (by exact_mod_cast Nat.le_floor_iff ha |>.mp he))
  rcases le_or_gt n ⌊a⌋₊ with he | he
  · exact h1 _ he le_rfl
  have h2 : ∀ m, ⌊a⌋₊ ≤ m → atom a m ≤ atom a ⌊a⌋₊ := by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have he' : (⌊a⌋₊ : ℝ) ≤ m := by exact_mod_cast hm
      exact (falls ha (by linarith [Nat.lt_floor_add_one a])).trans ih
  exact h2 _ he.le

end Pois

end Relative
