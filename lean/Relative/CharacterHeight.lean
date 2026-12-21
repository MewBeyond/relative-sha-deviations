import Relative.Configuration

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Smith
variable {Ω χ ι κ P Q F : Type*} [AddCommGroup F]

/-- Unrestricted characters of bounded Smith height. The bad set may be
larger than the fixed set, so supports may use only part of the alphabet. -/
structure Height (A : Letters P Q κ F) (s : Finset Ω) (V : Finset χ)
    (η : Ω → χ) (Z M G : ℝ) : Prop where
  marked : ∃ support : χ → Finset P,
    (∀ u ∈ V, support u ⊆ A.all ∧ charge A.g (support u) ≤ Z) ∧
    (∀ b, (#{u ∈ V | support u = b} : ℝ) ≤ M)
  lift : ∀ w ∈ s, η w ∈ V
  unique : Set.InjOn η ↑s
  classBound : 0 < M
  primeBound : 0 ≤ G
  chebyshev : ∀ u : ℝ, ∑ p ∈ A.all with A.g p ≤ u, A.g p ≤ G * exp u

variable [Fintype κ] {A : Letters P Q κ F} {s : Finset Ω} {V : Finset χ}
  {η : Ω → χ} {Z M G : ℝ}

theorem Height.count (h : Height A s V η Z M G) :
    Z * (V.card : ℝ) ≤ M * ((G+1)*exp Z * exp (∑ i, A.pool.rates i)) := by
  obtain ⟨support,hs,hf⟩ := h.marked
  have hm : ∀ u ∈ V, support u ∈ Euler.box A.all A.g Z := fun u hu =>
    mem_filter.mpr ⟨mem_powerset.mpr (hs u hu).1,(hs u hu).2⟩
  have ht := bounded_lifts V (Euler.box A.all A.g Z) support (K := M)
    (fun b _ => by convert hf b using 5) (fun _ => 1) (fun _ => 1)
    (fun _ _ => zero_le_one) hm (fun _ _ => le_rfl)
  have he := Euler.upper_box A.all (fun _ => 1) A.g Z (fun _ => zero_le_one)
    A.nn h.primeBound (by simpa only [one_mul] using h.chebyshev)
  have hq : ∑ i, A.pool.rates i = ∑ x ∈ A.all, exp (- A.g x) :=
    sum_fiberwise _ A.color _
  simp only [Euler.tally,prod_const_one,harm,one_mul] at he
  rw [hq]
  rw [sum_const,nsmul_eq_mul,mul_one] at ht
  rcases _root_.le_total Z 0 with hz|hz
  · exact (mul_nonpos_of_nonpos_of_nonneg hz (Nat.cast_nonneg _)).trans
      (by have := h.primeBound; have := h.classBound; positivity)
  exact (mul_le_mul_of_nonneg_left ht hz).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left he h.classBound.le)

end Smith

end Relative
