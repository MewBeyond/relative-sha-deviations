import Relative.Holder

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Holder
variable {Ω : Type*} {s : Finset Ω} {α β q : ℝ}

theorem three (f g h u : Ω → ℝ) {A B C : ℝ}
    (ha : 0 ≤ α) (hb : 0 < β) (he : α+2*β = 1)
    (hf : avg s (fun w => exp (f w)) ≤ exp A)
    (hg : avg s (fun w => exp (g w)) ≤ exp B)
    (hh : avg s (fun w => exp (h w)) ≤ exp C)
    (hu : ∀ w ∈ s, u w ≤ α * f w + β * g w + β * h w) :
    avg s (fun w => exp (u w)) ≤ exp (α*A+β*B+β*C) := by
  have hl := average g h (fun w => (1/2)*g w + (1/2)*h w)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) hg hh (fun _ _ => le_rfl)
  rw [show α*A+β*B+β*C = α*A+(2*β)*((1/2)*B+(1/2)*C) by ring]
  apply average f _ u ha (by positivity) he hf hl
  exact fun w hw => (hu w hw).trans_eq (by ring)

variable {ι : Type*} [Fintype ι]

theorem extrapolate {X Y Z : Ω → ι → ℝ} {t : ι → ℝ} (hs : s.Nonempty)
    (g : Ω → ℝ) {B : ℝ} (hq : 4 ≤ q)
    (hg : avg s (fun w => exp (g w)) ≤ exp B)
    (hh : ∀ w ∈ s, pair t (X w) ≤
      (1-2/q) * pair t (Y w) + (1/q) * pair ((2:ℝ) • t) (Z w) + (1/q) * g w) :
    logMoment s X t ≤
      (1-2/q)*logMoment s Y t + (1/q)*logMoment s Z ((2:ℝ) • t) + (1/q)*B := by
  have hp : 0 < q := by linarith
  rw [← exp_le_exp,exp_logMoment hs]
  apply three (fun w => pair t (Y w)) (fun w => pair ((2:ℝ) • t) (Z w)) g
    (fun w => pair t (X w)) _ (by positivity) _ (exp_logMoment hs Y t).symm.le
    (exp_logMoment hs Z _).symm.le hg hh
  · exact sub_nonneg.mpr (by rw [div_le_iff₀ hp]; linarith)
  ring

end Holder

end Relative
