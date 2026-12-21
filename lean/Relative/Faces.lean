import Relative.Penalty

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {ι : Type*} [Fintype ι]
variable {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → (ι → ℝ)} {x t : ι → ℝ} {L ε : ℝ}

namespace Smooth
variable (s : Smooth H g)
include s

theorem approximate (h : Dual H x L) (he : 0 < ε) :
    ∃ t, dist x (g t) < ε ∧ pair t (g t) - H t ≤ L := by
  have hl := h.nonneg s.zero
  let c := ε^2 / (4*(1+L))
  have hc : 0 < c := by unfold c; positivity
  have he' : 4*c*L < ε^2 := by
    have eq : c * (4*(1+L)) = ε^2 := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨t,ht⟩ := s.extremum h hc
  have hs := s.stationary ht
  have hv := ht 0
  rw [penalized,zero_pair,zero_pair,s.zero,penalized] at hv
  have hm : c * pair t t ≤ L := by linarith [h t]
  refine ⟨t,?_,?_⟩
  · rw [dist_eq_norm,hs,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*c)]
    have hu := (mul_le_mul_of_nonneg_left (pair_sq t) hc.le).trans hm
    have hf : (2*c*‖t‖)^2 < ε^2 := by
      linarith only [he',mul_le_mul_of_nonneg_left hu hc.le]
    nlinarith
  have hy := congrArg (pair t) hs
  rw [pair_sub,pair_smul] at hy
  linarith only [h t,hy,mul_nonneg hc.le (pair_nn t)]

theorem in_open (h : Dual H x L) {O : Set (ι → ℝ)} (ho : IsOpen O)
    (hx : x ∈ O) : ∃ t, g t ∈ O ∧ pair t (g t) - H t ≤ L := by
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp ho _ hx
  obtain ⟨t,ht,he⟩ := s.approximate h hε
  exact ⟨t,hb (Metric.mem_ball.mpr ((dist_comm _ _).trans_lt ht)),he⟩

theorem closed_lift (h : Dual H x L) {V : Set (ι → ℝ)} (hv : IsClosed V)
    (hi : ∀ t, pair t (g t) - H t ≤ L → g t ∈ V) : x ∈ V := by
  apply hv.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨t,ht,hh⟩ := s.approximate h he
  exact ⟨g t,hi t hh,ht⟩

end Smooth

end Relative
