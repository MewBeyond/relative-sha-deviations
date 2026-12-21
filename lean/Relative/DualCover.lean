import Relative.Law
import Relative.Faces

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {ι : Type*} [Fintype ι]
variable {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → (ι → ℝ)} {x t : ι → ℝ} {L ε : ℝ}

/-- A closed set missing the L-sublevel is covered by a finite
collection of tests, with common strictly positive slack above L. -/
theorem finite_gap {E : Set (ι → ℝ)} (he : IsClosed E)
    (h : ∀ x ∈ E, ¬ Dual H x L) :
    ∃ A > L, ∃ Q : Finset (ι → ℝ), ∀ x ∈ E, ∃ u ∈ Q, A < pair u x - H u := by
  let D := E ∩ Metric.closedBall 0 (horizon H (L+1))
  have hd : IsCompact D := (isCompact_closedBall _ _).inter_left he
  let U (a : (ι → ℝ) × Set.Ioi L) := {x | a.2.val < pair a.1 x - H a.1}
  have ho (i) : IsOpen (U i) :=
    isOpen_lt continuous_const ((pair_cont i.1).sub continuous_const)
  have hu : D ⊆ ⋃ a, U a := by
    intro y hy
    have hn := h y hy.1
    unfold Dual at hn
    push Not at hn
    obtain ⟨t,ht⟩ := hn
    obtain ⟨A,ha,hb⟩ := exists_between ht
    exact Set.mem_iUnion.mpr ⟨⟨t,A,ha⟩,hb⟩
  obtain ⟨S,hs⟩ := hd.elim_finite_subcover U ho hu
  let W := insert (L+1) (S.image (fun a => a.2.val))
  have hw : W.Nonempty := insert_nonempty _ _
  have hm : L < W.min' hw := by
    rcases mem_insert.mp (min'_mem W hw) with h1|h1
    · linarith
    obtain ⟨a,_,ha⟩ := mem_image.mp h1
    exact ha ▸ a.2.property
  refine ⟨W.min' hw,hm,S.image Prod.fst ∪ dirs ι,fun x hx => ?_⟩
  by_cases hd' : x ∈ D
  · obtain ⟨i,hi,hx'⟩ := Set.mem_iUnion₂.mp (hs hd')
    refine ⟨i.1,mem_union_left _ (mem_image_of_mem _ hi),?_⟩
    exact lt_of_le_of_lt (min'_le W i.2.val (mem_insert_of_mem (mem_image_of_mem _ hi))) hx'
  have hlarge : horizon H (L+1) < ‖x‖ := by
    by_contra! h'
    exact hd' ⟨hx,by rw [Metric.mem_closedBall, dist_zero_right]; exact h'⟩
  obtain ⟨u,hi,hv⟩ := horizon_cut H (L+1) hlarge
  exact ⟨u,mem_union_right _ hi,lt_of_le_of_lt (min'_le _ _ (mem_insert_self _ _)) hv⟩

def translate (H : (ι → ℝ) → ℝ) (t u) := H (t+u) - H t

theorem Smooth.unique (s : Smooth H g) (h : Dual (translate H t) x 0) : x = g t := by
  have he (u) : pair u x - pair u (g t) = 0 := by
    let φ := fun a : ℝ => pair (t+a • u) x - H (t+a • u)
    have hm : IsLocalMax φ 0 := by
      apply Eventually.of_forall
      intro a
      have hh := h (a • u)
      rw [translate] at hh
      simp only [φ,zero_smul,add_zero,pair_add_left,zero_pair]
      linarith
    exact hm.hasDerivAt_eq_zero ((pair_ray t u x).fun_sub (s.slope t u))
  funext i
  simpa only [pair_axis,sub_eq_zero] using he (axis i)

end Relative
