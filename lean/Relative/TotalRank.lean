import Relative.RankProof

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Census

variable {P Q κ F χ τ Ω ι : Type*} [AddCommGroup F] [Fintype κ] [Nonempty κ] [Fintype ι]
    {C : Census P Q κ F χ τ Ω} {X r : Ω → ι → ℝ} {B : κ → ι → ℝ}
    {a : κ → ℝ} {p : Panel} {l : ℕ}

namespace Source

variable (h : C.Source l X r B a p)
include h

variable {χ₁ J P₁ Q₁ F₁ : Type*} [AddCommGroup F₁] [Fintype J]
    {S : Smith.Record Ω ι χ₁ J P₁ Q₁ κ F₁}


theorem top_rank (hr : Room a p.capacity p.U)
    (i : S.Input C.fields r a p) (ht : 2 * log p.k ≤ p.T)
    {u : ℝ} (hu : 1 ≤ u) (hub : u ≤ S.span p * log p.T) :
    avg C.fields (fun w => exp (u*S.top w)) ≤ exp (S.cost p * (u^2+p.b)) := by
  obtain ⟨j,hj⟩ := card_pos.mp (labels_pos h.gen)
  have hs := h.range j hj
  have hh := i.height
  have hc := h.compare
  have hm := Smith.front_pos hh.classBound hh.primeBound hs.kp hc.lo
  have hb : 0 ≤ S.base := sum_nonneg (fun n _ => i.rankBase n)
  obtain ⟨m,w,g,col,hb',hw,ha⟩ := i.removed
  have he := Smith.harmonic_cost m w g col hs.kp.le hb' hw ha
  have hl := hh.relative hs.origin.1 hc.lo hs.kp he h.scale_le (hc.field_count hr).1
  exact Smith.rank_average i.favored i.selmer hh.lift hh.unique hs h.valid.large
    i.layerPos i.layers h.log_pos ht hb i.selBound hm.le hl (hc.realized hr) hu hub

end Source
end Census

end Relative
