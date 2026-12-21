import Relative.Law

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {β Ω ι : Type*} [Fintype ι] {f : Filter β} {H : (ι → ℝ) → ℝ}
  {g : (ι → ℝ) → (ι → ℝ)} {R : (ι → ℝ) → ℝ → Prop}

theorem enlarge {E D : Set (ι → ℝ)} (he : IsClosed E) (hd : IsCompact D)
    (h : ∀ x ∈ E, x ∉ D) :
    ∃ F : Set (ι → ℝ), IsClosed F ∧ (∀ x ∈ F, x ∉ D) ∧
      ∃ ε > 0, ∀ x y, y ∈ E → dist x y ≤ ε → x ∈ F := by
  have hs : D ⊆ Eᶜ := fun x hx hy => h x hy hx
  obtain ⟨δ,hδ,hc⟩ := hd.exists_cthickening_subset_open he.isOpen_compl hs
  have h0 := half_pos hδ
  refine ⟨(Metric.thickening (δ/2) D)ᶜ,Metric.isOpen_thickening.isClosed_compl,
    fun _ hx he => hx (Metric.self_subset_thickening h0 D he),δ/2,h0,?_⟩
  intro x y hy he' hx
  obtain ⟨z,hz,hh⟩ := Metric.mem_thickening_iff.mp hx
  rw [dist_comm] at he'
  have he'' : dist y z ≤ δ := by linarith [dist_triangle y x z]
  exact hc (Metric.mem_cthickening_of_dist_le y z δ D hz he'') hy

theorem shrink {O : Set (ι → ℝ)} (ho : IsOpen O) {x : ι → ℝ} (h : x ∈ O) :
    ∃ V : Set (ι → ℝ), IsOpen V ∧ x ∈ V ∧
      ∃ ε > 0, ∀ y z, y ∈ V → dist y z ≤ ε → z ∈ O := by
  obtain ⟨δ,hδ,hc⟩ := Metric.isOpen_iff.mp ho x h
  refine ⟨Metric.ball x (δ/2),Metric.isOpen_ball,Metric.mem_ball_self (half_pos hδ),
    δ/2,half_pos hδ,?_⟩
  intro y z hy hz
  rw [dist_comm] at hz
  apply hc
  rw [Metric.mem_ball] at hy ⊢
  linarith [dist_triangle z y x]

namespace Trial
variable (P Q : Trial β Ω ι)

def outlier (i) (ε : ℝ) := freq (P.draws i) (fun w => ε < dist (P.value i w) (Q.value i w))

structure Equivalent (f : Filter β) : Prop where
  draws : P.draws = Q.draws
  speed : P.speed = Q.speed
  rare : ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, ∀ᶠ i in f, P.outlier Q i ε ≤ exp (-P.speed i*A)

variable {P Q}
theorem Equivalent.symm (h : P.Equivalent Q f) : Q.Equivalent P f := by
  refine ⟨h.draws.symm,h.speed.symm,fun ε hε A => ?_⟩
  simp_rw [outlier,← h.draws,← h.speed,dist_comm (Q.value _ _)]
  exact h.rare ε hε A

theorem Equivalent.prob (h : P.Equivalent Q f) (i) {V W : Set (ι → ℝ)} {ε : ℝ}
    (he : ∀ x y, y ∈ V → dist x y ≤ ε → x ∈ W) :
    Q.prob i V ≤ P.prob i W + P.outlier Q i ε := by
  rw [Trial.prob,← h.draws,Trial.prob,outlier]
  apply le_trans _ (freq_or _ _ _)
  refine freq_mono fun w _ hw => ?_
  exact or_iff_not_imp_left.mpr (fun h' => lt_of_not_ge (fun hd => h' (he _ _ hw hd)))

end Trial

end Relative
