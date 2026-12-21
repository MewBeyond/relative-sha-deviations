import Relative.RankData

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

omit [Nonempty κ] in
theorem scale_le : star (p.b*p.L) p.Z p.Z ≤ p.k * C.measure p := by
  rw [← h.order,measure_clear h.gen p]
  have hp : (1:ℝ) ≤ C.labels.card := by exact_mod_cast (labels_pos h.gen)
  obtain ⟨i,hi⟩ := card_pos.mp (labels_pos h.gen)
  have hz := (h.range i hi).origin.1
  exact le_mul_of_one_le_left (by unfold star; positivity) hp

omit [Nonempty κ] in
theorem log_pos : 0 < p.L := by
  rw [h.logarithm]
  exact Real.log_pos (by exact_mod_cast h.prime.one_lt)

variable {χ₁ J P₁ Q₁ F₁ : Type*} [AddCommGroup F₁] [Fintype J]
    {S : Smith.Record Ω ι χ₁ J P₁ Q₁ κ F₁}

theorem rank_moments (hr : Room a p.capacity p.U)
    (i : S.Input C.fields r a p) (ht : 2 * log p.k ≤ p.T) :
    RankMoments C.fields r p.T p.b (S.cost p) (S.span p) := by
  obtain ⟨j,hj⟩ := card_pos.mp (labels_pos h.gen)
  have hs := h.range j hj
  have hh := i.height
  have hc := h.compare
  have hm := Smith.front_pos hh.classBound hh.primeBound hs.kp hc.lo
  have hb : 0 ≤ S.base := sum_nonneg (fun n _ => i.rankBase n)
  refine ⟨Smith.radius_pos hs.kp h.log_pos i.layerPos,by linarith [hs.time],
    Smith.cost_nn hb (mul_nonneg (Nat.cast_nonneg _) hm.le) hs.kp h.log_pos i.selBound,hs.b0,?_⟩
  intro u hu hub
  obtain ⟨m,w,g,col,hb',hw,ha⟩ := i.removed
  have he := Smith.harmonic_cost m w g col hs.kp.le hb' hw ha
  have hl := hh.relative hs.origin.1 hc.lo hs.kp he h.scale_le (hc.field_count hr).1
  apply le_trans _ (Smith.rank_average i.favored i.selmer hh.lift hh.unique hs h.valid.large
    i.layerPos i.layers h.log_pos ht hb i.selBound hm.le hl (hc.realized hr) hu hub)
  exact avg_mono fun x hx => exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (jump_norm (r x) hs.k1 i.rankBase (i.extension x hx) (i.jump x hx)) (zero_le_one.trans hu))

end Source
end Census

end Relative
