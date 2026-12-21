import Relative.Renorm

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


theorem any_window {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : (ι → ℝ) ≃ₗ[ℝ] V) (K : Set (ι → ℝ)) (hc : IsCompact K)
    {D₀ : ℝ} (hd : 0 < D₀) :
    ∃ Rmin : ℝ, 0 < Rmin ∧ ∀ R : ℝ, Rmin ≤ R →
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ᶠ i in f,
      ∀ t ∈ K, ∀ y ∈ LinearMap.range (project D.G.B),
      ‖e (y - centre D.G.B (D.a i) t)‖ ≤ D₀ * √(D.T i) →
      let m := D.T i ^ (-(1/2:ℝ) * (dimension D.G.B : ℝ)) * exp (D.K i t - pair t y)
      let prob := freq (D.fields i) (fun x => ‖e (D.plus i x - y)‖ ≤ R)
      u * m ≤ prob ∧ prob ≤ v * m := by
  obtain ⟨F,hf,hu⟩ := compact_tilts hc
  obtain ⟨A,ha,he⟩ := equivalent_norm e
  have hp := zero_lt_one.trans_le ha
  let J := C.H₀ + width D.G.B
  refine ⟨max 1 (A*J),zero_lt_one.trans_le (le_max_left _ _),fun R hr => ?_⟩
  have hR := (le_max_right _ _).trans hr
  obtain ⟨lo,_,hlo,_,hl⟩ := h.window hf (mul_pos hp hd) (R := J) le_rfl
  obtain ⟨_,hi,_,hhi,hh⟩ := h.window hf (mul_pos hp hd) (R := max J (A*R))
    (le_max_left _ _)
  refine ⟨lo,hi,hlo,hhi,?_⟩
  filter_upwards [hl,hh,h.time.eventually_gt_atTop 0] with i a b ht t htk y hy hg
  have h₁ := hu t htk
  have h₂ : dist y (centre D.G.B (D.a i) t) ≤ A*D₀ * √(D.T i) := by
    refine (he _ _).2.trans ?_
    rw [dist_eq_norm,← map_sub,mul_assoc]
    exact mul_le_mul_of_nonneg_left hg hp.le
  have h₃ := (a t h₁ y hy h₂).1
  have h₄ := (b t h₁ y hy h₂).2
  rw [window_time _ _ _ _ ht] at h₃ h₄
  refine ⟨h₃.trans (freq_mono ?_),(freq_mono ?_).trans h₄⟩
  · intro x _ hx
    have hx' : dist (D.plus i x) y ≤ J := hx
    rw [map_sub,← dist_eq_norm]
    exact (he _ _).1.trans ((mul_le_mul_of_nonneg_left hx' hp.le).trans hR)
  intro x _ hx
  rw [map_sub,← dist_eq_norm] at hx
  exact (he (D.plus i x) y).2.trans
    ((mul_le_mul_of_nonneg_left hx hp.le).trans (le_max_right _ _))

end Evidence
end Family

end Relative
