import Relative.Base

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Scale

def C₀ (L : ℝ) := 16 * (1+L)

def c₀ (k L : ℝ) := 1 / (32 * √(k * C₀ L * (1+L)))

def cut (L b T : ℝ) := C₀ L * (b+T)

def ratio (L b T z : ℝ) := z / cut L b T

/-- k = l-1, L = log l, Z = log x, z = log of the tuple cutoff. -/
structure Range (k L b T Z z : ℝ) : Prop where
  k1 : 1 ≤ k
  L0 : 0 ≤ L
  b0 : 0 ≤ b
  time : 16 ≤ T
  cap : b ≤ c₀ k L * √(exp T * T)
  anchor : Z = exp T / k
  lower : Z ≤ 2 * z
  upper : z ≤ Z

variable {k L b T Z z : ℝ}

theorem C_pos (hL : 0 ≤ L) : 0 < C₀ L := by unfold C₀; positivity

theorem c_pos (hk : 0 < k) (hL : 0 ≤ L) : 0 < c₀ k L := by
  have := C_pos hL
  unfold c₀
  positivity

theorem scale_id (hk : 0 < k) (hL : 0 ≤ L) :
    1024 * k * C₀ L * (1 + L) * c₀ k L ^ 2 = 1 := by
  have hd := C_pos hL
  have h : 0 < k * C₀ L * (1 + L) := by positivity
  unfold c₀
  rw [div_pow,mul_pow,Real.sq_sqrt h.le]
  field_simp
  ring

theorem cut_bound (b : ℝ) (hL : 0 ≤ L) (ht : 0 ≤ T) :
    16 * (b + b*L + T) ≤ cut L b T := by
  unfold cut C₀
  nlinarith

namespace Range
variable (h : Range k L b T Z z)
include h

theorem kp : 0 < k := by linarith [h.k1]

theorem origin : 0 < Z ∧ Z ≤ exp T := by
  rw [h.anchor]
  exact ⟨div_pos (exp_pos _) h.kp, div_le_self (exp_pos _).le h.k1⟩

theorem Tpos : 0 < T := by linarith [h.time]
theorem zpos : 0 < z := by linarith [h.origin.1,h.lower]

theorem ylarge : 256 ≤ cut L b T := by
  have hc := cut_bound b h.L0 h.Tpos.le
  linarith [h.time,h.b0,mul_nonneg h.b0 h.L0]

theorem ypos : 0 < cut L b T := by linarith [h.ylarge]

theorem upos : 0 < ratio L b T z := div_pos h.zpos h.ypos

theorem zy : ratio L b T z * cut L b T = z := div_mul_cancel₀ _ h.ypos.ne'

theorem anchor_lower : exp T ≤ 2 * k * z := by
  have he := h.lower
  rw [h.anchor,div_le_iff₀ h.kp] at he
  linarith

theorem x_condition (l : ℝ) (he : z = Z + l) : -Z/2 ≤ l := by linarith [h.lower]

end Range
end Scale

end Relative
