import Relative.Transfer
import Relative.Packing
import Relative.Rounding

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω κ ι : Type*} [Fintype κ] [Fintype ι]
    {s : Finset Ω} {X : Ω → ι → ℝ} {B : κ → ι → ℝ} {a : κ → ℝ}
    {H K U Y c C : ℝ} {t y : ι → ℝ} {F : ℝ}

variable {I : Finset κ} {L A R D J : ℝ}

/-- Numerical conditions at the tilted means, with R the square root of time. -/
structure Slice (B : κ → ι → ℝ) (a : κ → ℝ) (t : ι → ℝ)
    (K U F A R : ℝ) : Prop where
  room : Room a K U
  bounded : l1 t ≤ F
  cap : ∀ i, exp (test B t i) ≤ U
  one : 1 ≤ A
  large : 2*A ≤ R
  band : ∀ i, Pois.Band A R (tilt B a t i)
  size : Fintype.card κ * (2*A*R^2) ≤ K

namespace Slice

variable (v : Slice B a t K U F A R)
include v
theorem scale : 1 ≤ R := by linarith [v.one,v.large]
theorem pos : 0 < R := zero_lt_one.trans_le v.scale
theorem bound_nn : 0 ≤ F := (l1_nn _).trans v.bounded

omit v in
theorem from_rates (r : Room a K U) (hF : l1 t ≤ F) (hb : ∀ i, ‖B i‖ ≤ J)
    (hu : exp (F*J) ≤ U) {M : ℝ} (ha : ∀ i, Pois.Band M R (a i))
    (hM : 1 ≤ M) (hr : 2*(M*U) ≤ R)
    (hk : Fintype.card κ * (2*(M*U)*R^2) ≤ K) :
    Slice B a t K U F (M*U) R := by
  have h1 : 1 ≤ M*U := one_le_mul_of_one_le_of_one_le hM r.tilt
  have hc i : exp (test B t i) ≤ U :=
    (exp_le_exp.mpr (abs_le.mp (test_bound B t hF hb i)).2).trans hu
  refine ⟨r,hF,hc,h1,hr,fun i => ⟨h1,(ha i).scale,?_,?_⟩,hk⟩
  · have hl : exp (-(test B t i)) ≤ U :=
      (exp_le_exp.mpr (by linarith [(abs_le.mp (test_bound B t hF hb i)).1])).trans hu
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)] at hl
    apply (ha i).lower.trans
    have hp : 0 ≤ M * a i := mul_nonneg (zero_le_one.trans hM) (ha i).pos.le
    unfold tilt
    exact (le_mul_of_one_le_right hp hl).trans_eq (by ring)
  · unfold tilt
    exact (mul_le_mul (ha i).upper (hc i) (exp_pos _).le (by linarith [(ha i).pos,
      (ha i).upper])).trans_eq (by ring)

end Slice

end Relative
