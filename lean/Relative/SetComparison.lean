import Relative.Evidence
import Relative.InnerSet
import Relative.OuterSet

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

theorem column_pos : 0 < C.J := by
  haveI := h.proper
  obtain ⟨_,_,o⟩ := h.records.exists
  obtain ⟨j⟩ := h.coordinates
  have hp : 0 < ‖D.G.B (D.G.cl D.G.identity)‖ := by
    apply norm_pos_iff.mpr
    intro he
    exact (D.G.id_pos j).ne' (congrFun he j)
  exact hp.trans_le (o.columns _)

theorem room_for (W : ℝ) :
    ∃ F, 1 ≤ F ∧ W ≤ 2 * C.U F * D.E := by
  have he := D.E_pos
  have hj := h.column_pos
  have hm := Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hj)
  obtain ⟨F,hf,hv⟩ := ((eventually_ge_atTop 1).and
    (hm.eventually (eventually_ge_atTop (W/(2*D.E))))).exists
  refine ⟨F,hf,?_⟩
  have hv' : W / (2*D.E) ≤ C.U F := hv
  exact ((div_le_iff₀ (by positivity : 0 < 2*D.E)).mp hv').trans_eq (by ring)

/-- The order of the two truncation choices is independent of the set.
One neighborhood width works for all events and all cutoffs. -/
theorem sets (D₁ : ℝ) {D₂ : ℝ} (hd : 0 ≤ D₂) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ᶠ i in f, ∀ E : Set (ι → ℝ),
      Pois.prob (D.a i) (fun n => grid D.G.B n ∈ E ∧ (total n:ℝ) ≤ D₁*D.T i) ≤
        u * freq (D.fields i) (fun x => D.plus i x ∈ Metric.cthickening C.H₀ E) ∧
      freq (D.fields i) (fun x => D.plus i x ∈ E) ≤ v *
        (Pois.prob (D.a i) (fun n => grid D.G.B n ∈ Metric.cthickening C.H₀ E) +
          exp (-D₂*D.T i)) := by
  haveI : Nonempty κ := ⟨D.G.cl D.G.identity⟩
  obtain ⟨F,hf,he⟩ := h.room_for D₁
  obtain ⟨G,hr⟩ := h.ready F hf
  have := C.lower_pos (D.factor C F) G
  have := C.upper_pos κ
  refine ⟨2*C.upperBound κ / C.lowerBound (D.factor C F) G,
    4*C.upperBound κ / C.lowerBound (D.factor C F) G,by positivity,by positivity,?_⟩
  filter_upwards [hr,h.records,h.time.eventually
    (eventually_ge_atTop (288 * (C.U F*D.E+(D₂+1))))] with i r a z E
  obtain ⟨R,o⟩ := a
  have ht : D₁ * D.T i ≤ (D.panel C F G i).capacity := by
    rw [D.capacity]
    exact mul_le_mul_of_nonneg_right he r.threshold.pos.le
  refine ⟨(o.compare r).inner_set r.room ht E,?_⟩
  rw [← o.fields]
  exact (o.source r).outer_set hd z r.room E

end Evidence
end Family

end Relative
