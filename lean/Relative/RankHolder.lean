import Relative.ThreeWeights
import Relative.RankData

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω ι : Type*} [Fintype ι] {s : Finset Ω}
  {X r : Ω → ι → ℝ} {T b M d : ℝ}
variable {q F : ℝ} {t : ι → ℝ}

namespace Holder

theorem numerators {x y z : ℝ} (hq : 4 ≤ q) (hz : |z| ≤ y) :
    x ≤ (1-2/q)*(x+z) + (1/q)*(2*(x+z)) + (1/q)*(q*y) ∧
    x+z ≤ (1-2/q)*x + (1/q)*(2*(x+z)) + (1/q)*(q*y) := by
  have hp : 0 < q := by linarith
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have hn := (abs_nonneg _).trans hz
  constructor <;> field_simp <;> nlinarith

theorem gap {x y z u : ℝ} (hq : 4 ≤ q)
    (h1 : x ≤ (1-2/q)*y + (1/q)*z + (1/q)*u)
    (h2 : y ≤ (1-2/q)*x + (1/q)*z + (1/q)*u) :
    |x-y| ≤ 2*(z-2*y+u)/q := by
  have hp : 0 < q := by linarith
  field_simp at h1 h2
  rw [le_div_iff₀ hp]
  rcases _root_.le_total y x with h|h
  · rw [abs_of_nonneg (by linarith)]
    nlinarith
  rw [abs_of_nonpos (by linarith)]
  nlinarith

end Holder

theorem RankMoments.holder (a : RankMoments s r T b M d) (hs : s.Nonempty)
    (X : Ω → ι → ℝ) (hq : 4 ≤ q) (hf : 1 ≤ F) (ht : l1 t ≤ F)
    (hu : q*F ≤ d*log T) :
    |logMoment s X t - logMoment s (X+r) t| ≤
    2*(logMoment s (X+r) ((2:ℝ) • t) - 2*logMoment s (X+r) t + M*((q*F)^2+b))/q := by
  have hh := a.upper (q*F) (one_le_mul_of_one_le_of_one_le (by linarith) hf) hu
  let g := fun w => q*F*‖r w‖
  have he (w) : |pair t (r w)| ≤ F*‖r w‖ :=
    (pair_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  apply Holder.gap hq
  · apply Holder.extrapolate hs g hq hh
    intro w _
    rw [Pi.add_apply,pair_smul_left,pair_add]
    unfold g
    rw [mul_assoc q F]
    exact (Holder.numerators hq (he w)).1
  apply Holder.extrapolate hs g hq hh
  intro w _
  rw [Pi.add_apply,pair_smul_left,pair_add]
  unfold g
  rw [mul_assoc q F]
  exact (Holder.numerators hq (he w)).2

end Relative
