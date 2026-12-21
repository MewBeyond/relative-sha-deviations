import Relative.SheetUpper
import Relative.SheetLower

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω κ ι : Type*} [Fintype κ] [Fintype ι]

/-- A finite testing formulation. H is a displacement radius, K a total-count
cutoff, U a bound for one prime's exponential tilt. The scale Y is not
normalised. The last summand in the upper bound pays for bad supports. -/
structure Comparison (s : Finset Ω) (X : Ω → ι → ℝ) (B : κ → ι → ℝ)
    (a : κ → ℝ) (H K U Y c C : ℝ) : Prop where
  radius : 0 ≤ H
  scale : 0 < Y
  lo : 0 < c
  hi : 0 < C
  rates : ∀ i, 0 ≤ a i
  lower : ∀ (f : (ι → ℝ) → ℝ) (g : (κ → ℕ) → ℝ)
    (_ : ∀ x, 0 ≤ f x) (_ : ∀ n, 0 ≤ g n)
    (W : Finset (κ → ℕ)) (_ : ∀ n ∈ W, (total n : ℝ) ≤ K),
    (∀ n ∈ W, ∀ x, dist x (grid B n) ≤ H → g n ≤ f x) →
    Y * c * (∑ n ∈ W, coeff a n * g n) ≤ ∑ x ∈ s, f (X x)
  upper : ∀ (f : (ι → ℝ) → ℝ) (g : (κ → ℕ) → ℝ) (u : κ → ℝ) (R D : ℝ)
    (_ : Envelope B f H U R u) (_ : ∀ n, 0 ≤ g n)
    (_ : ∀ n x, dist x (grid B n) ≤ H → f x ≤ g n),
    (∀ W : Finset (κ → ℕ), ∑ n ∈ W, coeff a n * g n ≤ D) →
    ∑ x ∈ s, f (X x) ≤ Y * C * (D + R)

theorem Envelope.shrink {B : κ → ι → ℝ} {f : (ι → ℝ) → ℝ} {H J U R : ℝ} {u : κ → ℝ}
    (h : Envelope B f H U R u) (hj : J ≤ H) : Envelope B f J U R u where
  nn := h.nn
  positive := h.positive
  cap := h.cap
  bound := fun n x he => h.bound n x (he.trans hj)

theorem star_mono {D Z a b : ℝ} (hz : 0 < Z) (he : a ≤ b) : star D Z a ≤ star D Z b := by
  unfold star
  gcongr

theorem star_floor {D Z a b R : ℝ} (hz : 0 < Z) (he : b - a ≤ R) :
    star D Z b * exp (-R) ≤ star D Z a := by
  unfold star
  rw [div_mul_eq_mul_div,← exp_add]
  gcongr
  linarith

end Relative
