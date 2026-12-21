import Relative.Base
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Stirling

theorem increases {f : ℝ → ℝ} (h : ∀ x : ℝ, 1 ≤ x → ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d)
    {x : ℝ} (hx : 1 ≤ x) : f 1 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro u hu
      obtain ⟨_,hd,_⟩ := h u hu
      exact hd.continuousAt.continuousWithinAt
    · intro u hu
      obtain ⟨_,hd,_⟩ := h u (interior_subset hu)
      exact hd.differentiableAt.differentiableWithinAt
    · intro u hu
      obtain ⟨_,hd,he⟩ := h u (interior_subset hu)
      rw [hd.deriv]
      exact he
  exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx

theorem midpoint {x : ℝ} (hx : 1 ≤ x) :
    2*(x-1)/(x+1) ≤ log x := by
  let f (y : ℝ) := (y+1) * log y - 2*(y-1)
  have h (y : ℝ) (hy : 1 ≤ y) : ∃ d : ℝ, HasDerivAt f d y ∧ 0 ≤ d := by
    have hp : 0 < y := by linarith
    refine ⟨_,(((hasDerivAt_id' y).add_const 1).mul
      (hasDerivAt_log hp.ne')).sub (((hasDerivAt_id' y).sub_const 1).const_mul 2),?_⟩
    have hu := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at hu
    linarith [mul_inv_cancel₀ hp.ne']
  have he := increases h hx
  simp only [f,log_one,mul_zero,sub_self] at he
  rw [div_le_iff₀ (by linarith : 0 < x+1)]
  linarith

theorem endpoints {x : ℝ} (hx : 1 ≤ x) :
    log x ≤ (x^2-1)/(2*x) := by
  let f (y : ℝ) := y*y-1-2*(y*log y)
  have h (y : ℝ) (hy : 1 ≤ y) : ∃ d : ℝ, HasDerivAt f d y ∧ 0 ≤ d := by
    have hp : 0 < y := by linarith
    have hi := hasDerivAt_id' y
    refine ⟨_,((hi.mul hi).sub_const 1).sub ((hi.mul (hasDerivAt_log hp.ne')).const_mul 2),?_⟩
    dsimp
    linarith [log_le_sub_one_of_pos hp,mul_inv_cancel₀ hp.ne']
  have he := increases h hx
  simp only [f,log_one,mul_zero,one_mul,sub_self] at he
  rw [le_div_iff₀ (by linarith : 0 < 2*x)]
  linarith

theorem two_sided {x : ℝ} (hx : 0 < x) :
    0 ≤ (x+1/2)*log ((x+1)/x)-1 ∧
    (x+1/2)*log ((x+1)/x)-1 ≤ 1/(4*x) - 1/(4*(x+1)) := by
  have h : 1 ≤ (x+1)/x := (one_le_div hx).mpr (by linarith)
  have he : 0 ≤ x + 1/2 := by positivity
  constructor
  · rw [sub_nonneg]
    apply le_trans _ (mul_le_mul_of_nonneg_left (midpoint h) he)
    exact le_of_eq (by field_simp; ring)
  · rw [sub_le_iff_le_add]
    apply (mul_le_mul_of_nonneg_left (endpoints h) he).trans
    exact le_of_eq (by field_simp; ring)

end Stirling

end Relative
