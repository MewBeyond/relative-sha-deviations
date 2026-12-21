import Relative.Bumps

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Completion

/-- Split the (marked) rational-prime alphabet among the target
conjugacy classes. Each density includes the fixed mark multiplicity. -/
structure Classes (P : Type*) where
  J : Type
  [finite : Fintype J]
  label : P → J
  density : J → ℝ
  nn : ∀ j, 0 ≤ density j

attribute [instance] Classes.finite

namespace Classes
variable {P : Type*} (A : Classes P) (B : Bump) (s : Finset P) (g : P → ℝ)

def d := ∑ j, A.density j

theorem d_nn : 0 ≤ A.d := sum_nonneg fun j _ => A.nn j

/-- The fixed three dilations of a single test, eta=1. The variable D
denotes log(2 times the absolute discriminant). Multiplying the
density-normalised estimate by the density removes all divisions. -/
def R (a D C : ℝ) : Prop :=
  ∀ j, ∀ y ∈ Set.Icc (exp a/4) (exp a),
    |smooth B (s.filter (fun p => A.label p = j)) g y - A.density j * (y * B.I)| ≤
      A.density j * (C * D * √y)

variable {A B s g} {a C D : ℝ}

theorem sum_R (h : A.R B s g a D C) {y : ℝ} (hy : y ∈ Set.Icc (exp a/4) (exp a)) :
    |smooth B s g y - A.d * (y * B.I)| ≤ A.d * (C * D * √y) := by
  have ht := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s := univ) (fun j _ => h j y hy))
  simp only [sum_sub_distrib,← sum_mul] at ht
  have he : (∑ j, smooth B (s.filter (fun p => A.label p = j)) g y) = smooth B s g y :=
    sum_fiberwise s A.label (fun p => B.w (exp (g p) / y) * g p)
  rw [he] at ht
  exact ht

theorem sharp (h : A.R B s g a D C) (hg : ∀ p, 0 ≤ g p) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hs : C * D * exp (a/2) ≤ B.I * exp a / 8) :
    A.d * (B.I * exp a / 4) ≤ rough s g a ∧ rough s g a ≤ 4 * A.d * exp a := by
  have hh (y : ℝ) (h1 : exp a / 4 ≤ y) (h2 : y ≤ exp a) :
      |smooth B s g y - A.d * (y * B.I)| ≤ A.d * (B.I * exp a / 8) := by
    have ht : √y ≤ exp (a/2) := by
      apply Real.sqrt_le_iff.mpr
      rw [sq,← exp_add,add_halves]
      exact ⟨(exp_pos _).le,h2⟩
    exact (sum_R h ⟨h1,h2⟩).trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left ht (mul_nonneg hc hd)).trans hs) A.d_nn)
  have he := exp_pos a
  have hh' (y : ℝ) (h1 : exp a / 4 ≤ y) (h2 : y ≤ exp a) :
      smooth B s g y ≤ A.d * (exp a + exp a/8) := by
    have hy : 0 ≤ y := by linarith
    have hb := (abs_le.mp (hh y h1 h2)).2
    have ht := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right hy B.small).trans h2) A.d_nn
    have hu := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left he.le B.small) A.d_nn
    linarith
  constructor
  · apply le_trans _ (minorant B s g hg a)
    have hb := (abs_le.mp (hh (exp a/2) (by linarith) (by linarith))).1
    linarith [mul_nonneg A.d_nn (mul_pos B.positive he).le]
  · apply le_trans (majorant B s g hg a)
    linarith [hh' (2*exp a/5) (by linarith) (by linarith),
      hh' (exp a/2) (by linarith) (by linarith),
      hh' (3*exp a/5) (by linarith) (by linarith),mul_nonneg A.d_nn he.le]

end Classes
end Completion

end Relative
