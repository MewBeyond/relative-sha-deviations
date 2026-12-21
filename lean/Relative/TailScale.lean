import Relative.Union

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Tail

theorem geometric {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    u * ∑ i ∈ range N, exp (-u) ^ i ≤ 1 + u := by
  have h : u ≤ (1 - exp (-u)) * (1 + u) := by
    have h' : exp (-u) * (1+u) ≤ 1 := by
      rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one,add_comm]
      exact add_one_le_exp _
    linarith
  have hn := sum_nonneg (s := range N) (f := fun i => exp (-u)^i) (fun i _ => by positivity)
  apply (mul_le_mul_of_nonneg_right h hn).trans
  rw [mul_comm,← mul_assoc,geom_sum_mul_neg]
  exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))

def length (u R : ℝ) := R / (1 + u*R)

def step (J : ℝ) (j : ℕ) := J + 1 + j * (2*J+1)

def cost (F J : ℝ) := F*(J+1) + (2*J+1)

def offset (J : ℝ) := (J+1) + (2*J+1)

theorem length_pos {u R : ℝ} (hu : 0 ≤ u) (hr : 1 ≤ R) : 0 < length u R := by
  unfold length
  have : 0 < R := by linarith
  positivity

theorem length_le {u R : ℝ} (hu : 0 ≤ u) (hr : 1 ≤ R) :
    length u R ≤ R ∧ u * length u R ≤ 1 := by
  have hr' : 0 < R := by linarith
  unfold length
  constructor
  · exact div_le_self hr'.le (le_add_of_nonneg_right (by positivity))
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith

theorem step_sep {J : ℝ} (hj : 0 ≤ J) {i j : ℕ} (h : i < j) :
    2*J < step J j - step J i := by
  unfold step
  have he : (i:ℝ) + 1 ≤ j := by exact_mod_cast (show i+1 ≤ j from h)
  linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ 2*J+1 by positivity)]

theorem step_size {J R u F : ℝ} (hj : 0 ≤ J) (hr : 1 ≤ R)
    (hu : 0 ≤ u) (hf : u ≤ F)
    {i : ℕ} (hi : i ∈ range (⌊length u R⌋₊+1)) :
    J ≤ step J i ∧ step J i ≤ offset J * R ∧ u * step J i ≤ cost F J := by
  have he : (i:ℝ) ≤ length u R :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))).trans
      (Nat.floor_le (length_pos hu hr).le)
  obtain ⟨h1,h2⟩ := length_le hu hr
  unfold step offset cost
  refine ⟨le_trans (le_add_of_nonneg_right zero_le_one)
    (le_add_of_nonneg_right (by positivity)),?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right (he.trans h1) (show 0 ≤ 2*J+1 by positivity),
      mul_le_mul_of_nonneg_left hr (show 0 ≤ J+1 by positivity)]
  · have he' := (mul_le_mul_of_nonneg_left he hu).trans h2
    linarith [mul_le_mul_of_nonneg_right he' (show 0 ≤ 2*J+1 by positivity),
      mul_le_mul_of_nonneg_right hf (show 0 ≤ J+1 by positivity)]

end Tail

end Relative
