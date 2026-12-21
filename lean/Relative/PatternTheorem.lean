import Relative.Unspecified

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

theorem density {s : β → Finset Ω} (h₀ : (D.original s).Evidence C f)
    (event : β → Ω → Prop)
    (hs : ∀ᶠ i in f, D.fields i = (s i).filter (event i)) :
    ∃ M, ∀ᶠ i in f, (D.fields i).Nonempty ∧
      exp (-M) * D.price i ≤ freq (s i) (event i) ∧
      freq (s i) (event i) ≤ exp M * D.price i := by
  haveI : Nonempty κ := ⟨D.G.cl D.G.identity⟩
  obtain ⟨G,r⟩ := h.ready 1 le_rfl
  obtain ⟨G₀,r₀⟩ := h₀.ready 1 le_rfl
  obtain ⟨_,p⟩ := h.parameters
  let cost := fun w => logCost (C.lowerBound (D.factor C 1) w) (C.upperBound κ)
  refine ⟨cost G + cost G₀ + (D.G.k^2 * D.G.base + D.G.k),?_⟩
  filter_upwards [r,r₀,h.records,h₀.records,hs] with i v v₀ a a₀ he
  obtain ⟨R,o⟩ := a
  obtain ⟨R₀,o₀⟩ := a₀
  have h0 : R₀.data.fields = s i := o₀.fields
  have h1 : R.data.fields = R₀.data.fields.filter (event i) := by rw [o.fields,h0,he]
  have hw := p.base.degree.total (D.places i) p.base.norms
  have hr := D.loss v.prescribed.segment
  have hy := Census.configuration (o₀.source v₀) (o.source v) v₀.room v.room
    (o.fixed.trans o₀.fixed.symm) (o₀.inert.trans (D.original_inert s i))
    ((D.original_fixed s).b_zero i) rfl (D.places i) D.w D.g D.colour rfl
    (fun v _ => (D.weights v).1) (fun v _ => (D.weights v).2) hw
    (fun c => (congrFun (D.original_a s i) c).trans (hr c)) (event i) h1
  rw [o.fields,h0,o.inert] at hy
  exact hy

end Evidence
end Family

end Relative
