import Relative.Directions

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {ι : Type*} [Fintype ι]
variable {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → (ι → ℝ)} {x t : ι → ℝ} {L ε : ℝ}

structure Smooth (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → (ι → ℝ)) : Prop where
  zero : H 0 = 0
  cont : Continuous H
  slope : ∀ t u, HasDerivAt (fun a : ℝ => H (t + a • u)) (pair u (g t)) 0

/-- The predicate at (x,L) says that the convex dual at x is at most L.
The identically false predicate at a point represents infinite cost. -/
def Dual (H : (ι → ℝ) → ℝ) (x : ι → ℝ) (L : ℝ) := ∀ t, pair t x - H t ≤ L

theorem Dual.mono (h : Dual H x L) {K : ℝ} (he : L ≤ K) : Dual H x K :=
  fun t => (h t).trans he

theorem Dual.nonneg (h : Dual H x L) (h0 : H 0 = 0) : 0 ≤ L := by
  simpa only [zero_pair,h0,sub_zero] using h 0

theorem dual_closed (H : (ι → ℝ) → ℝ) (L : ℝ) : IsClosed {x | Dual H x L} := by
  simp only [Dual,Set.setOf_forall]
  exact isClosed_iInter fun t => isClosed_le ((pair_cont t).sub continuous_const) continuous_const

def horizon (H : (ι → ℝ) → ℝ) (L : ℝ) := |L| + ∑ u ∈ dirs ι, |H u|

theorem horizon_nn (H : (ι → ℝ) → ℝ) (L : ℝ) : 0 ≤ horizon H L :=
  add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

theorem horizon_cut (H : (ι → ℝ) → ℝ) (L : ℝ) (hx : horizon H L < ‖x‖) :
    ∃ u ∈ dirs ι, L < pair u x - H u := by
  obtain ⟨u,hu,he⟩ := dirs_cover (horizon_nn H L) hx
  have h := single_le_sum (s := dirs ι) (f := fun v => |H v|) (fun _ _ => abs_nonneg _) hu
  unfold horizon at he
  exact ⟨u,hu,by linarith [le_abs_self L,le_abs_self (H u)]⟩

theorem dual_compact (H : (ι → ℝ) → ℝ) (L : ℝ) : IsCompact {x | Dual H x L} := by
  refine (isCompact_closedBall 0 (horizon H L)).of_isClosed_subset (dual_closed H L) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  obtain ⟨u,_,he⟩ := horizon_cut H L h
  exact he.not_ge (hx u)

end Relative
