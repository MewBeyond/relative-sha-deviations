import Relative.TotalRank
import Relative.RankTransfer

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    {D : Family β Ω Γ κ ι Q} {C : Constants} {f : Filter β}
    {i : β} {F G : ℝ}
    {S : Smith.Layout β Ω ι κ Q} {h : β → ℝ}

namespace Evidence
variable (e : D.Evidence C f) (s : D.SmithInputs S f)
include e s

/-- Exponential moments of the actual sum of the top ranks on the
conditional field set. The lower endpoint is one. -/
theorem total_rank :
    ∃ M d, 0 < d ∧ ∀ᶠ i in f, ∀ u, 1 ≤ u → u ≤ d * log (D.T i) →
      avg (D.fields i) (fun w => exp (u * ∑ j, S.topRank w j)) ≤
        exp (M * (u^2 + D.b i)) := by
  haveI : Nonempty κ := ⟨D.G.cl D.G.identity⟩
  obtain ⟨G,r⟩ := e.ready 1 le_rfl
  let M := Smith.cost (∑ j, S.baseRank j)
    (Fintype.card S.J * Smith.front S.fibre S.prime D.G.k
      (C.lowerBound (D.factor C 1) G)) D.G.k D.G.L S.selCost
  refine ⟨M,Smith.radius D.G.k D.G.L S.layerSize,
    Smith.radius_pos D.G.k_pos D.G.L_pos s.layerPos,?_⟩
  filter_upwards [r,e.records,s.input e 1 G] with i v a z u hu hv
  obtain ⟨R,o⟩ := a
  rw [← o.fields] at z ⊢
  exact (o.source v).top_rank v.room z v.threshold.smith hu hv

theorem fixed_sum (g : D.Fixed) :
    ∃ M d, 0 < d ∧ ∀ᶠ i in f, ∀ u, 1 ≤ u → u ≤ d * log (D.T i) →
      avg (D.fields i) (fun w => exp (u * ∑ j, S.topRank w j)) ≤ exp (M * u^2) := by
  obtain ⟨M,d,hd,h⟩ := e.total_rank s
  refine ⟨M,d,hd,?_⟩
  filter_upwards [h] with i hi u hu hv
  simpa only [g.b_zero i,add_zero] using hi u hu hv

/-- No smallness condition on b beyond the pattern ceiling. -/
theorem uncorrected (F : ℝ) (hf : 1 ≤ F) :
    ∃ (L W M d : ℝ), 0 < d ∧ ∀ᶠ i in f, ∀ t, l1 t ≤ F →
      |logMoment (D.fields i) (D.stat i) t - D.K i t| ≤
        Relative.loss L W M F d (D.T i) (D.b i) := by
  obtain ⟨G,r⟩ := e.ready (2*F) (by linarith)
  obtain ⟨M,d,hd,hg⟩ := e.jumps s
  have ht := (log_top e.time).const_mul_atTop hd
  refine ⟨(C.U (2*F)+2)*D.E,
    logCost (C.lowerBound (D.factor C (2*F)) G) (C.upperBound κ)+2*F*C.H₀,
    M,d,hd,?_⟩
  filter_upwards [r,e.records,hg,ht.eventually (eventually_ge_atTop (4*F))]
    with i v a z h₂ t h₃
  obtain ⟨R,o⟩ := a
  exact Comparison.uncorrected (X := D.stat i) (r := D.rank i) (o.compare v)
    v.room z hf h₃ o.columns le_rfl (v.threshold.total v.prescribed) h₂

end Evidence
end Family

end Relative
