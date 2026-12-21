import Relative.Family

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- Fixed arithmetic constants. No slot for a probability or count. -/
structure Constants where
  M : ℝ
  O : ℝ
  J : ℝ
  H : ℝ
  lo : ℝ
  hi : ℝ
  err : ℝ
  loss : ℝ
  tuples : ℕ
  classPos : 0 < M
  offset : 0 ≤ O
  col : 0 ≤ J
  fixed : 0 ≤ H
  lower : 0 < lo
  upper : 0 ≤ hi
  error : 0 ≤ err
  mertens : 0 ≤ loss

namespace Constants
variable (C : Constants)
def U (F : ℝ) := exp (F*C.J)
def H₀ := C.H + C.J
def lowerBound (M G : ℝ) := exp (-C.O) * (C.lo / (2 * exp (M*G)))
def upperBound (κ : Type*) [Fintype κ] :=
  C.M * (16 * (Fintype.card κ : ℝ) * C.hi + 2)

theorem H₀_nn : 0 ≤ C.H₀ := add_nonneg C.fixed C.col
theorem U_one {F : ℝ} (h : 1 ≤ F) : 1 ≤ C.U F :=
  one_le_exp_iff.mpr (mul_nonneg (zero_le_one.trans h) C.col)
theorem lower_pos (M G : ℝ) : 0 < C.lowerBound M G := by
  have := C.lower
  unfold lowerBound
  positivity
theorem upper_pos (κ : Type*) [Fintype κ] : 0 < C.upperBound κ := by
  have := C.upper
  have := C.classPos
  unfold upperBound
  positivity

end Constants

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ]
    (D : Family β Ω Γ κ ι Q)
    (C : Constants) (F G : ℝ) (i : β)

def E := Fintype.card κ * D.G.A
def factor := 4 * D.G.A * D.E * C.U F
def drift := C.err + D.G.k + 2*C.loss

def panel : Panel where
  k := D.G.k
  L := D.G.L
  T := D.T i
  Z := D.Z i
  b := D.b i
  M := C.M
  O := C.O
  H := C.H
  J := C.J
  U := C.U F
  E := D.E
  α := D.T i / (2*D.G.A)
  D := D.factor C F
  G := G
  l₁ := C.lo
  l₂ := C.hi

theorem E_pos : 0 < D.E := by
  haveI : Nonempty κ := ⟨D.G.cl D.G.identity⟩
  exact mul_pos (by positivity) D.G.A_pos

theorem factor_pos : 0 < D.factor C F :=
  mul_pos (mul_pos (mul_pos (by norm_num) D.G.A_pos) D.E_pos) (exp_pos _)

theorem capacity :
    (D.panel C F G i).capacity = 2 * C.U F * D.E * D.T i := by
  change 4 * D.G.A * D.E * C.U F * (D.T i / (2*D.G.A)) = _
  have := D.G.A_pos
  field_simp
  ring

theorem cap_size (ht : 0 ≤ D.T i) :
    Fintype.card κ * (2*(D.G.A*C.U F)*(√(D.T i))^2) = (D.panel C F G i).capacity := by
  rw [D.capacity,Real.sq_sqrt ht,E]
  ring

end Family

end Relative
