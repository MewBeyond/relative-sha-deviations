import Relative.EntropyDual
import Relative.Faces
import Relative.Tilt

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {α : κ → ℝ}
  {B : κ → ι → ℝ} {x t : ι → ℝ} {L : ℝ}

theorem smooth_lap (B : κ → ι → ℝ) (α : κ → ℝ) : Smooth (lap B α) (centre B α) where
  zero := lap_zero _ _
  cont := continuous_finset_sum _ fun i _ =>
    continuous_const.mul ((Real.continuous_exp.comp (pair_cont_left (B i))).sub continuous_const)
  slope t u := by
    rw [centre,pair_project]
    refine HasDerivAt.fun_sum (A := fun i a => α i * (exp (test B (t + a • u) i)-1)) ?_
    intro i _
    have h := ((ray_exp t u (B i)).sub_const 1).const_mul (α i)
    simpa only [tilt,test,mul_assoc] using h

/-- Entropy sublevel, expressed without an infimum over an empty set. -/
def PoissonRate (B : κ → ι → ℝ) (α : κ → ℝ) (x : ι → ℝ) (L : ℝ) : Prop :=
  ∃ u, (∀ i, 0 ≤ u i) ∧ project B u = x ∧ Entropic.score α u ≤ L

omit [Fintype ι] in
theorem entropy_compact (B : κ → ι → ℝ) (ha : ∀ i, 0 < α i) (L : ℝ) :
    IsCompact {x | PoissonRate B α x L} := by
  have he : {x | PoissonRate B α x L} =
      project B '' {u | (∀ i, 0 ≤ u i) ∧ Entropic.score α u ≤ L} := by
    ext x
    exact ⟨fun ⟨u,h,e,h'⟩ => ⟨u,⟨h,h'⟩,e⟩, fun ⟨u,⟨h,h'⟩,e⟩ => ⟨u,h,e,h'⟩⟩
  rw [he]
  exact (Entropic.compact ha _).image (project B).continuous_of_finiteDimensional

theorem entropy_tilt (ha : ∀ i, 0 < α i) (B : κ → ι → ℝ) (t) :
    Entropic.score α (tilt B α t) = pair t (centre B α t) - lap B α t := by
  rw [centre,pair_project,lap,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (tilt _ _ _ _)]
  exact Entropic.sharp (ha i) (test B t i)

theorem poisson_dual (ha : ∀ i, 0 < α i) :
    Dual (lap B α) x L ↔ PoissonRate B α x L := by
  constructor
  · intro h
    refine (smooth_lap B α).closed_lift h (entropy_compact B ha L).isClosed fun t ht =>
      ⟨tilt B α t,tilt_nn _ _ _ (fun i => (ha i).le),rfl,?_⟩
    exact (entropy_tilt ha _ _).le.trans ht
  rintro ⟨u,hu,rfl,he⟩ t
  rw [pair_project,lap,← sum_sub_distrib]
  refine (sum_le_sum (s := univ) ?_).trans he
  intro i _
  rw [mul_comm (u i)]
  exact Entropic.scalar (ha i) (hu i) (test B t i)

end Relative
