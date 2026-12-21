import Relative.PoissonEntropy

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Pois

/-- R is the square root of time. -/
structure Band (A R a : ℝ) : Prop where
  one : 1 ≤ A
  scale : 1 ≤ R
  lower : R^2 ≤ A * a
  upper : a ≤ A * R^2

def floorMass (A D : ℝ) := exp (-(1+A*D^2)) / √(2*A)

theorem floorMass_pos {A : ℝ} (h : 1 ≤ A) (D) : 0 < floorMass A D := by
  have h0 : 0 < A := by linarith
  unfold floorMass
  positivity

namespace Band

variable {A R a D : ℝ} (h : Band A R a)
include h

theorem pos : 0 < a := by
  have h0 : 0 < A := by linarith [h.one]
  have hr : 0 < R := by linarith [h.scale]
  exact pos_of_mul_pos_right ((sq_pos_of_pos hr).trans_le h.lower) h0.le

theorem central {n : ℕ} (hn : |(n : ℝ) - a| ≤ D * R) (hr : 2 * A * D ≤ R) :
    R ^ 2 ≤ 2 * A * (n : ℝ) ∧ (n : ℝ) ≤ 2 * A * R ^ 2 := by
  have hA : 0 < A := by linarith [h.one]
  have hR : 0 < R := by linarith [h.scale]
  have he : 2 * D * R ≤ a := by
    apply le_of_mul_le_mul_left _ hA
    linarith [h.lower,mul_le_mul_of_nonneg_right hr hR.le]
  obtain ⟨hi,hj⟩ := abs_le.mp hn
  constructor
  · nlinarith [h.lower]
  · linarith [h.upper,h.pos]

theorem local_atom {n : ℕ} (hn : |(n : ℝ) - a| ≤ D * R) (hr : 2 * A * D ≤ R) :
    floorMass A D / R ≤ atom a n ∧ atom a n ≤ √(2*A) / R := by
  obtain ⟨hl,hu⟩ := h.central hn hr
  have hA : 0 < A := by linarith [h.one]
  have hR : 0 < R := by linarith [h.scale]
  have ha := h.pos
  have hn0 : 0 < (n : ℝ) := pos_of_mul_pos_right ((sq_pos_of_pos hR).trans_le hl) (by positivity)
  have hf := atom_pos ha n
  obtain ⟨hb,hc⟩ := atom_exponential ha (show 0 < n by exact_mod_cast hn0)
  have ht : ((n:ℝ)-a)^2/a ≤ A * D^2 := by
    rw [div_le_iff₀ ha]
    have he := pow_le_pow_left₀ (abs_nonneg _) hn 2
    rw [sq_abs,mul_pow] at he
    linarith only [he,mul_le_mul_of_nonneg_left h.lower (sq_nonneg D)]
  have h1 := Real.sqrt_le_sqrt hl
  have h2 := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hR.le] at h1 h2
  constructor
  · rw [floorMass, div_le_iff₀ hR,div_le_iff₀ (by positivity)]
    apply (exp_le_exp.mpr (show -(1+A*D^2) ≤ -(1+((n:ℝ)-a)^2/a) by linarith)).trans
    exact hb.trans ((mul_le_mul_of_nonneg_right h2 hf.le).trans_eq (by ring))
  · rw [le_div_iff₀ hR, mul_comm]
    apply (mul_le_mul_of_nonneg_right h1 hf.le).trans
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hc

theorem largest (hr : 2*A ≤ R) (n : ℕ) : atom a n ≤ √(2*A) / R := by
  have hn : |(⌊a⌋₊ : ℝ)-a| ≤ 1 * R := by
    rw [abs_le]
    constructor <;> linarith [h.scale,Nat.floor_le h.pos.le,Nat.lt_floor_add_one a]
  exact (mode h.pos.le n).trans (h.local_atom hn (by linarith)).2

end Band
end Pois

end Relative
