import Relative.Archive
import Relative.ClassDeviation
import Relative.UniformMoments

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    (D : Family β Ω Γ κ ι Q)

/-- Common input for counts and adjusted statistics. A nontrivial filter
expresses the desired notion of uniformity, for example the filter of all
permitted indices with discriminant cutoff tending to infinity. -/
structure Evidence (C : Constants) (f : Filter β) : Prop where
  coordinates : Nonempty ι
  proper : f.NeBot
  parameters : ∃ J, D.Parameters C f J
  records : ∀ᶠ i in f, ∃ R, D.Archive C i R

variable {D} {C : Constants} {f : Filter β}
    {i : β} {F G : ℝ}

omit [Fintype ι] in
theorem Ready.room (v : D.Ready C i F G) :
    Room (D.a i) (D.panel C F G i).capacity (C.U F) :=
  v.threshold.reserve v.prescribed v.tilt

omit [Fintype ι] in
theorem Ready.slice (v : D.Ready C i F G) {τ : Type*} [Fintype τ]
    {B : κ → τ → ℝ} (hb : ∀ c, ‖B c‖ ≤ C.J) {t : τ → ℝ} (ht : l1 t ≤ F) :
    Slice B (D.a i) t (D.panel C F G i).capacity (C.U F) F
      (D.G.A * C.U F) (√(D.T i)) :=
  Slice.from_rates v.room ht hb le_rfl (v.threshold.bands v.prescribed)
    D.G.A_one v.threshold.slice (D.cap_size C F G i v.threshold.pos.le).le

namespace Evidence
variable (h : D.Evidence C f)
include h

theorem size : Tendsto D.X f atTop := by
  obtain ⟨_,e⟩ := h.parameters
  exact e.size

theorem time : Tendsto D.T f atTop := time_top h.size

theorem ready (F : ℝ) (hf : 1 ≤ F) : ∃ G, ∀ᶠ i in f, D.Ready C i F G := by
  obtain ⟨_,e⟩ := h.parameters
  exact e.ready F hf

theorem realized : ∀ᶠ i in f, (D.fields i).Nonempty := by
  obtain ⟨_,r⟩ := h.ready 1 le_rfl
  filter_upwards [r,h.records] with i v a
  obtain ⟨R,e⟩ := a
  exact (e.compare v).realized v.room

theorem rates : ∀ᶠ i in f, Mertens (D.a i) D.G.α (D.T i) (C.err+D.G.k) C.loss := by
  obtain ⟨_,r⟩ := h.ready 1 le_rfl
  filter_upwards [r] with i v
  exact v.prescribed.estimate v.threshold.time

theorem compact (F : ℝ) (hf : 1 ≤ F) :
    ∃ M, ∀ᶠ i in f, ∀ t, l1 t ≤ F →
      |logMoment (D.fields i) (D.plus i) t - D.K i t| ≤ M := by
  obtain ⟨G,r⟩ := h.ready F hf
  refine ⟨logCost (C.lowerBound (D.factor C F) G) (C.upperBound κ) + F*C.H₀,?_⟩
  filter_upwards [r,h.records] with i v a t ht
  obtain ⟨R,e⟩ := a
  exact (e.compare v).compact_log_mgf v.room ht e.columns le_rfl

theorem approx : Approximation f D.fields D.plus D.G.B D.G.α D.a D.T := by
  refine ⟨h.time,h.realized,⟨D.drift C,?_⟩,h.compact⟩
  filter_upwards [h.rates] with i v
  exact v.drift

end Evidence
end Family

end Relative
