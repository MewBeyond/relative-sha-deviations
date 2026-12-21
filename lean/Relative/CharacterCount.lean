import Relative.CharacterHeight

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Smith
variable {Ω χ ι κ P Q F : Type*} [AddCommGroup F]

variable [Fintype κ] {A : Letters P Q κ F} {s : Finset Ω} {V : Finset χ}
  {η : Ω → χ} {Z M G : ℝ}

def front (M G k c : ℝ) := M * (G+1) * (4*k/c)

theorem front_pos {k c : ℝ} (hm : 0 < M) (hg : 0 ≤ G) (hk : 0 < k) (hc : 0 < c) :
    0 < front M G k c := by unfold front; positivity

theorem harmonic_cost {V : Type*} (m : Finset V) (w g : V → ℝ) (col : V → κ)
    {k b : ℝ} {a : κ → ℝ} (hk : 0 ≤ k) (hb : (m.card:ℝ) = b)
    (hw : ∀ v ∈ m, w v ≤ k)
    (he : ∀ i, A.pool.rates i = a i +
      ∑ v ∈ (m.filter fun v => g v ≤ Z) with col v = i, w v) :
    ∑ i, A.pool.rates i ≤ (∑ i, a i) + b*k := by
  rw [Pattern.mass_balance m w g Z col he]
  refine add_le_add le_rfl ?_
  apply (sum_le_sum (s := m.filter (fun v => g v ≤ Z)) fun v hv =>
    hw v (mem_filter.mp hv).1).trans
  rw [sum_const,nsmul_eq_mul,← hb]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hk

theorem Height.relative {k c b L Y : ℝ} {a : κ → ℝ} (h : Height A s V η Z M G)
    (hz : 0 < Z) (hc : 0 < c) (hk : 0 < k)
    (ha : ∑ i, A.pool.rates i ≤ (∑ i, a i) + b*k)
    (hl : star (b*L) Z Z ≤ k * Y)
    (hs : Y * (c/4) * exp (∑ i, a i) ≤ (s.card : ℝ)) :
    (V.card : ℝ) ≤ front M G k c * exp (b*(L+k)) * s.card := by
  have hm := h.classBound
  have hg := h.primeBound
  have hp := front_pos hm hg hk hc
  have hw := exp_le_exp.mpr ha
  have he : exp (Z-b*L) ≤ k*Y*Z := by rwa [star,div_le_iff₀ hz] at hl
  apply le_of_mul_le_mul_left _ hz
  refine h.count.trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
    (mul_pos hp (exp_pos _)).le) hz.le)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity))
    hm.le).trans ?_
  have hu := mul_le_mul_of_nonneg_right he
    (show 0 ≤ M*(G+1)*exp (b*(L+k))*exp (∑ i, a i) by positivity)
  rw [mul_add b L k,exp_add] at hu
  rw [exp_add,front,mul_add b L k,exp_add]
  rw [show exp (Z-b*L) = exp Z / exp (b*L) from exp_sub _ _] at hu
  convert hu using 1 <;> field_simp

end Smith

end Relative
