import Relative.Density

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Pattern

theorem mass_balance {κ P : Type*} [Fintype κ] {a₀ a : κ → ℝ}
    (m : Finset P) (w g : P → ℝ) (Z : ℝ) (col : P → κ)
    (removed : ∀ i, a₀ i = a i +
      ∑ p ∈ (m.filter fun p => g p ≤ Z) with col p = i, w p) :
    (∑ i, a₀ i) = (∑ i, a i) + ∑ p ∈ m with g p ≤ Z, w p := by
  simp_rw [removed,sum_add_distrib]
  rw [sum_fiberwise _ col w]

theorem transfer (ℓ b : ℕ) (hl : 1 < ℓ) :
    exp (-(b : ℝ) * log ℓ) = ((ℓ : ℝ) ^ b)⁻¹ := by
  have h : 0 < (ℓ : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hl
  rw [neg_mul,exp_neg,exp_nat_mul,exp_log h]

theorem price_linear {P : Type*} (m : Finset P) (w : P → ℝ)
    {L k : ℝ} (hk : 1 ≤ k) (hw : ∀ p ∈ m, 0 ≤ w p) (hu : ∀ p ∈ m, w p ≤ k) (j : ℕ) :
    -(m.card : ℝ) * (L+k) ≤ log (factor m w k L m.card j) := by
  rw [log_factor m w hw (by linarith)]
  have hv := sum_le_sum (s := m) fun p hp => (Euler.log_defect (hw p hp)).2.trans (hu p hp)
  rw [sum_const,nsmul_eq_mul] at hv
  have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (log_nonneg hk)
  linarith

end Pattern
namespace Census

variable {P Q κ F χ τ Ω P₀ Q₀ F₀ χ₀ τ₀ ι : Type*}
    [AddCommGroup F] [AddCommGroup F₀]
    {C : Census P Q κ F χ τ Ω} {C₀ : Census P₀ Q₀ κ F₀ χ₀ τ₀ Ω}
    {X r : Ω → ι → ℝ} {B : κ → ι → ℝ} {a a₀ : κ → ℝ} {l : ℕ} {p p₀ : Panel}

theorem relative_scale (fixed : C.fixed.card = C₀.fixed.card)
    (hm : C.mult = C₀.mult) (hj : C₀.inert = 0) (hk : (C.mult : ℝ) = p.k)
    (hb : p₀.b = 0) (hz : p₀.Z = p.Z) :
    C.measure p = C₀.measure p₀ * (p.k^C.inert * exp (-p.b*p.L)) := by
  unfold measure Panel.scale star
  rw [fixed,← hm,hj,pow_zero,hk,hb,hz,zero_mul,sub_zero,sub_eq_add_neg,exp_add,neg_mul]
  ring

variable [Fintype κ] [Nonempty κ] [Fintype ι]

theorem configuration (h₀ : C₀.Source l X r B a₀ p₀) (h : C.Source l X r B a p)
    (r₀ : Room a₀ p₀.capacity p₀.U) (rm : Room a p.capacity p.U)
    (fixed : C.fixed.card = C₀.fixed.card) (hj : C₀.inert = 0)
    (hb : p₀.b = 0) (hz : p₀.Z = p.Z)
    {V : Type*} (m : Finset V) (w g : V → ℝ) (col : V → κ)
    (hm : (m.card : ℝ) = p.b) (hw : ∀ v ∈ m, 0 ≤ w v)
    (hu : ∀ v ∈ m, w v ≤ p.k * exp (-g v)) {E : ℝ} (he : ∑ v ∈ m, w v ^ 2 ≤ E)
    (removed : ∀ i, a₀ i = a i +
      ∑ v ∈ (m.filter fun v => g v ≤ p.Z) with col v = i, w v)
    (event : Ω → Prop) (hs : C.fields = C₀.fields.filter event) :
    let price := Pattern.factor m w p.k p.L p.b C.inert
    let error := logCost p.price (p.cost κ) + logCost p₀.price (p₀.cost κ) + (E+p.k)
    C.fields.Nonempty ∧ exp (-error) * price ≤ freq C₀.fields event ∧
      freq C₀.fields event ≤ exp error * price := by
  obtain ⟨i,hi⟩ := card_pos.mp (labels_pos h.gen)
  have hr := h.range i hi
  have hl := relative_scale fixed (h.mult.trans h₀.mult.symm) hj h.order hb hz
  exact Pattern.density h₀.compare h.compare r₀ rm m w g hr.kp
    (Pattern.count_condition m hr h.valid.large hm) hw hu he hl
    (Pattern.mass_balance m w g p.Z col removed) event hs

end Census

end Relative
