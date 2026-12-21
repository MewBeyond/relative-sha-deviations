import Relative.Adjusted
import Relative.Window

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


/-- Uniform in the tilt and centre, with time-independent constants.
The pivot count is the image dimension, including singular cases. -/
theorem window {F R D₀ : ℝ} (hf : 1 ≤ F) (_hd : 0 < D₀)
    (hr : C.H₀ + width D.G.B ≤ R) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ᶠ i in f,
      ∀ t, l1 t ≤ F → ∀ y ∈ LinearMap.range (project D.G.B),
      dist y (centre D.G.B (D.a i) t) ≤ D₀ * √(D.T i) →
      let m := windowRate D.G.B (D.a i) t y (√(D.T i))
      u * m ≤ freq (D.fields i) (ballTest y R ∘ D.plus i) ∧
      freq (D.fields i) (ballTest y R ∘ D.plus i) ≤ v * m := by
  obtain ⟨G,r⟩ := h.ready F hf
  obtain ⟨I,L,p⟩ := has_pivot D.G.B
  have ha := one_le_mul_of_one_le_of_one_le D.G.A_one (C.U_one hf)
  have hc := C.lower_pos (D.factor C F) G
  have hC := C.upper_pos κ
  refine ⟨_,_,windowLo_pos D.G.B hc hC ha F C.H₀ R L D₀,
    windowHi_pos D.G.B hc hC ha F C.H₀ R L,?_⟩
  filter_upwards [r,h.records,(root_top h.time).eventually (eventually_ge_atTop
    (2*(D.G.A * C.U F) * Pivot.budget D.G.B L D₀))] with i v a ht t ht' y hy he
  obtain ⟨_,o⟩ := a
  have hn := v.slice o.columns ht'
  exact (o.compare v).window hn p hr ht hy he

end Evidence
end Family

end Relative
