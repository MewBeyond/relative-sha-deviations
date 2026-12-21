import Relative.Averages

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Smith
variable {Ω χ ι : Type*} [Fintype ι]

/-- The indices name the finite list of quotient modules. The maximum
contains the zero submodule; a character is favored if this maximum is one. -/
structure Quotients (χ ι : Type*) where
  layer : ι → ℕ
  sel : ι → χ → ℕ
  maximum : ι → χ → ℝ
  layer_pos : ∀ i, 0 < layer i
  order_pos : ∀ i w, 0 < sel i w
  trivial : ∀ i w, 1 ≤ maximum i w

namespace Quotients
variable (Q : Quotients χ ι) (V : Finset χ) (s : Finset Ω)
  (η : Ω → χ) (rank : Ω → ℝ) (r k L Z C : ℝ)

def index (i : ι) (w : χ) := (Q.sel i w : ℝ) / Q.maximum i w

/-- Theorem 2.6, at H = exp Z. -/
def IntegerMoments : Prop :=
  30 < exp Z → ∀ i (g : ℕ), 0 < g → (Q.layer i : ℝ)^(200*g) ≤ log Z →
    ∑ w ∈ V, Q.index i w ^ g ≤ exp (C*g^2) * V.card

/-- The finite list and the rank inequality on favored characters. -/
def Favored : Prop :=
  ∀ w ∈ s, ∃ i, Q.maximum i (η w) = 1 ∧
    rank w - r ≤ k * log (Q.sel i (η w)) / L

omit [Fintype ι] in
theorem index_pos (i) (w) : 0 < Q.index i w := div_pos
  (Nat.cast_pos.mpr (Q.order_pos i w)) (zero_lt_one.trans_le (Q.trivial i w))

end Quotients

def order (k L u : ℝ) := ⌈u*k/L⌉₊
def mult (k L : ℝ) := k/L + 1

variable {k L u Z C r : ℝ}

theorem order_pos (hk : 0 < k) (hl : 0 < L) (hu : 1 ≤ u) : 0 < order k L u := by
  have : 0 < u := by linarith
  exact Nat.ceil_pos.mpr (by positivity)

theorem order_size (hk : 0 < k) (hl : 0 < L) (hu : 1 ≤ u) :
    (order k L u : ℝ) ≤ mult k L * u := by
  have h : 0 < u := by linarith
  have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ u*k/L)
  unfold order mult
  apply hh.le.trans
  rw [add_mul,one_mul,mul_comm (k/L),← mul_div_assoc]
  exact add_le_add le_rfl hu

theorem favored_weight {m : ℕ} (hm : 0 < m) {z : ℝ}
    (hu : 1 ≤ u) (hr : z ≤ k * log (m : ℝ) / L) :
    exp (u*z) ≤ (m : ℝ)^order k L u := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (u*k/L)) (log_nonneg hm')
  have hp : 0 < (m:ℝ) := by linarith
  rw [← log_le_log_iff (exp_pos _) (pow_pos hp _),log_pow,log_exp]
  exact ((mul_le_mul_of_nonneg_left hr (zero_le_one.trans hu)).trans_eq
    (show _ = u*k/L*log (m:ℝ) by ring)).trans h

end Smith

end Relative
