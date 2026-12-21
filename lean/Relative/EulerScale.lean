import Relative.EulerLower

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Euler
variable {P : Type*} (s : Finset P) (w g : P → ℝ)

/-- The constants do not depend on z or on the particular tilt within
the given one-prime bounds. z is the logarithm of the norm cutoff. -/
theorem two_sided {z α A c C J E : ℝ} (hw : ∀ p, 0 ≤ w p) (hg : ∀ p, 0 ≤ g p)
    (ha : α ≤ A) (hc : 0 ≤ c) (hC : 0 ≤ C) (hj : 0 ≤ J)
    (hz : 4 * log 2 < z) (hd : 1+8*J ≤ z)
    (hp : ∀ u : ℝ, ∑ p ∈ s with g p ≤ u, w p * g p ≤ C * exp u)
    (hs : ∀ u ∈ Set.Icc (3*z/4) z, c * exp u ≤ ∑ p ∈ shell s g u, w p * g p)
    (ht : ∀ p ∈ s, g p ≤ z)
    (hm : ∀ u ∈ Set.Icc 1 z,
      |(∑ p ∈ s with g p ≤ u, harm w g p) - α * log u| ≤ J)
    (hl : ∀ u ∈ Set.Icc 1 z, ∑ p ∈ s with g p ≤ u, harm w g p * g p ≤ J*u)
    (hq : ∑ p ∈ s, harm w g p ^ 2 ≤ E) :
    (c/2)*exp (-(J+E+A*log (1+8*J))) * (exp z * z^(α-1)) ≤ tally s w g z ∧
    tally s w g z ≤ (C+1)*exp J * (exp z * z^(α-1)) := by
  let d := 1+8*J
  have h1 : 1 ≤ d := by unfold d; linarith
  have hd' := zero_lt_one.trans_le h1
  have hz' := hd'.trans_le hd
  have hu : z/d ∈ Set.Icc 1 z := ⟨(one_le_div hd').mpr hd,div_le_self hz'.le h1⟩
  let t := s.filter fun p => g p ≤ z/d
  have hsub : t ⊆ s := filter_subset _ _
  have he : z * (exp z * z^(α-1)) = exp z * exp (α * log z) := by
    rw [mul_left_comm,rpow_def_of_pos hz',show log z*(α-1) = α*log z - log z by ring,
      exp_sub,exp_log hz']
    field_simp
  have h₁ := (abs_le.mp (hm (z/d) hu)).1
  rw [log_div hz'.ne' hd'.ne'] at h₁
  have h₂ : ∑ p ∈ t, harm w g p ^ 2 ≤ E :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans hq
  have h₃ := mul_le_mul_of_nonneg_right ha (log_nonneg h1)
  have hs' : -(J+E+A*log d) + α*log z ≤
      (∑ p ∈ t, harm w g p) - ∑ p ∈ t, harm w g p^2 := by
    unfold t at *
    linarith only [h₁,h₂,h₃]
  have hb : 2 * ∑ p ∈ t, harm w g p * g p ≤ z / 4 := by
    refine (mul_le_mul_of_nonneg_left (hl _ hu) zero_le_two).trans ?_
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hd']
    unfold d
    linarith
  constructor
  · have hv := lower_box s w g t hsub hz hw hg hc hs hb
    have hx := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs')
      (mul_nonneg hc (exp_pos z).le)).trans hv
    rw [exp_add] at hx
    apply le_of_mul_le_mul_left _ hz'
    rw [mul_left_comm z _ (exp z * _),he]
    unfold d at hx
    linarith only [hx]
  have hm' := (abs_le.mp (hm z ⟨h1.trans hd,le_rfl⟩)).2
  rw [filter_true_of_mem ht] at hm'
  apply le_of_mul_le_mul_left _ hz'
  rw [mul_left_comm z _ (exp z * _),he]
  apply (upper_box s w g z hw hg hC hp).trans
  have ht' := exp_le_exp.mpr (show ∑ p ∈ s, harm w g p ≤ J+α*log z by linarith)
  rw [exp_add] at ht'
  exact (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ (C+1)*exp z)).trans_eq (by ring)

end Euler

end Relative
