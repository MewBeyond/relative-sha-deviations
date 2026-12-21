import Relative.Line

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω κ : Type*} [Fintype κ]
    {s : Finset Ω} {X : Ω → Unit → ℝ} {B : κ → Unit → ℝ} {a : κ → ℝ}
    {H K U Y c C F J A R L : ℝ} {I : Finset κ} {t y : Unit → ℝ} {σ : ℝ}

structure Directed (σ : ℝ) (t : Unit → ℝ) : Prop where
  sign : σ = 1 ∨ σ = -1
  side : 0 ≤ σ * t ()

def advance (σ : ℝ) (y : Unit → ℝ) (d : ℝ) := line (y () + σ*d)
def coordinate (σ : ℝ) (y x : Unit → ℝ) := σ * (x () - y ())
def half (σ : ℝ) (y x : Unit → ℝ) := 0 ≤ coordinate σ y x

namespace Directed
variable (e : Directed σ t)
include e

theorem abs_t : σ * t () = |t ()| := by
  rw [← abs_of_nonneg e.side,abs_mul]
  rcases e.sign with h|h <;> simp [h]

theorem position (x y) (d) : dist x (advance σ y d) = |coordinate σ y x - d| := by
  rw [dist_line,coordinate,advance,line]
  rcases e.sign with h|h
  · rw [h,one_mul,one_mul,sub_add_eq_sub_sub]
  rw [h,neg_one_mul,neg_one_mul,← abs_neg (x () - _)]
  congr 1
  ring

theorem separation (y) (d f) : dist (advance σ y d) (advance σ y f) = |d-f| := by
  rw [e.position,coordinate,advance,line,add_sub_cancel_left]
  rcases e.sign with h|h <;> simp [h]

theorem shift (y) (d) : dist (advance σ y d) y = |d| := by
  rw [dist_comm,e.position,coordinate]
  simp

theorem shift_exp (B : κ → Unit → ℝ) (a : κ → ℝ) (y) (d) :
    exp (lap B a t - pair t (advance σ y d)) =
      exp (lap B a t - pair t y) * exp (-|t ()| * d) := by
  rw [← exp_add, pair_line, pair_line, advance, line,← e.abs_t]
  congr 1
  ring

theorem half_weight (y x) : weight t y (half σ y) x ≤ 1 := by
  by_cases h : half σ y x
  · rw [weight,flag_eq h,mul_one,exp_le_one_iff,pair_line,pair_line]
    have he := mul_nonneg (abs_nonneg (t ())) h
    change 0 ≤ |t ()| * (σ * (x ()-y ())) at he
    rw [← e.abs_t] at he
    rcases e.sign with hs|hs <;> rw [hs] at he <;> linarith
  rw [weight,flag_off h,mul_zero]
  exact zero_le_one

end Directed

end Relative
