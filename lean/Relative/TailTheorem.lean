import Relative.Adjusted
import Relative.TailLower

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    {D : Family β Ω Γ κ ι Q} {C : Constants} {f : Filter β}
    {i : β} {F G : ℝ}

namespace Evidence
variable (h : D.Evidence C f)
include h


/-- Inclusive one-sided estimates with either orientation at zero. -/
theorem tails (j : ι) {F : ℝ} (hf : 1 ≤ F) :
    let B := along j ∘ D.G.B
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ᶠ i in f,
      ∀ t : Unit → ℝ, l1 t ≤ F → ∀ σ : ℝ, Directed σ t →
      let y := centre B (D.a i) t
      let m := tailRate B (D.a i) t y (√(D.T i))
      let prob := freq (D.fields i) (half σ y ∘ (along j ∘ D.plus i))
      u * m ≤ prob ∧ prob ≤ v * m := by
  intro B
  obtain ⟨G,r⟩ := h.ready F hf
  obtain ⟨I,L,p⟩ := has_pivot B
  let R := C.H₀ + width B
  have ha := one_le_mul_of_one_le_of_one_le D.G.A_one (C.U_one hf)
  have hc := C.lower_pos (D.factor C F) G
  have hC := C.upper_pos κ
  have hb : ∃ c, B c () ≠ 0 := ⟨D.G.cl D.G.identity,(D.G.id_pos j).ne'⟩
  refine ⟨_,_,tailLo_pos B hc hC ha F C.H₀ R L,
    tailHi_pos B hc hC (zero_le_one.trans hf) ha C.H₀ L,?_⟩
  filter_upwards [r,h.records,(root_top h.time).eventually (eventually_ge_atTop
    (2*(D.G.A*C.U F) * Pivot.budget B L (Tail.offset R)))] with i v a ht t ht' σ he
  obtain ⟨_,o⟩ := a
  have hw : ∀ c, ‖B c‖ ≤ C.J := by
    intro c
    rw [pi_norm_le_iff_of_nonneg C.col]
    intro q
    exact (norm_le_pi_norm (D.G.B c) j).trans (o.columns c)
  exact ((o.compare v).along_coord j).tails (v.slice hw ht') he p hb le_rfl ht

end Evidence
end Family

end Relative
