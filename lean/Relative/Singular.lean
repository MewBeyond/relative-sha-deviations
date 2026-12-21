import Relative.Covariance

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {α : κ → ℝ}
  {B : κ → ι → ℝ} {x t : ι → ℝ} {L : ℝ}

/-- This value is independent of the solution of the linear equation. -/
def GaussianRate (B : κ → ι → ℝ) (α : κ → ℝ) (x : ι → ℝ) (L : ℝ) :=
  ∃ t, cov B α t = x ∧ pair x t / 2 ≤ L

theorem same_energy {u : ι → ℝ} (ht : cov B α t = x) (hu : cov B α u = x) :
    pair x t = pair x u := by
  rw [pair_comm,pair_comm x u,← hu,cov_symm,ht,hu]

theorem quad_bound (ha : ∀ i, 0 ≤ α i) (B : κ → ι → ℝ) (t u : ι → ℝ) :
    pair u (cov B α t) - quadratic B α u ≤ quadratic B α t := by
  rw [cov_pair,quadratic,quadratic,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_nonneg (ha i) (sq_nonneg (test B t i - test B u i))]

theorem quadratic_dual (ha : ∀ i, 0 ≤ α i) :
    Dual (quadratic B α) x L ↔ GaussianRate B α x L := by
  constructor
  · intro h
    have hx : x ∈ LinearMap.range (cov B α) :=
      (smooth_quad B α).closed_lift h (LinearMap.range (cov B α)).closed_of_finiteDimensional
        (fun u _ => LinearMap.mem_range_self _ u)
    obtain ⟨u,rfl⟩ := hx
    refine ⟨u,rfl,?_⟩
    have h1 := h u
    rw [cov_energy] at h1
    rw [pair_comm]
    linarith
  rintro ⟨t,rfl,ht⟩ u
  exact (quad_bound ha B t u).trans (by rw [cov_energy,pair_comm]; exact ht)

theorem dual_of_projection (ha : ∀ i, 0 < α i) (B : κ → ι → ℝ) (v : κ → ℝ) :
    Dual (quadratic B α) (project B v) (∑ i, v i ^2 / (2*α i)) := by
  intro u
  rw [pair_project,quadratic,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  change v i * test B u i - _ ≤ _
  rw [le_div_iff₀ (by linarith [ha i])]
  linarith only [sq_nonneg (v i - α i * test B u i)]

theorem covariance_range (ha : ∀ i, 0 < α i) (B : κ → ι → ℝ) :
    LinearMap.range (cov B α) = LinearMap.range (project B) := by
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨fun i => α i * test B t i,rfl⟩
  rintro ⟨v,rfl⟩
  obtain ⟨u,hu,_⟩ :=
    (quadratic_dual (fun i => (ha i).le)).mp (dual_of_projection ha B v)
  exact ⟨u,hu⟩

theorem gaussian_compact (ha : ∀ i, 0 ≤ α i) (B : κ → ι → ℝ) (L : ℝ) :
    IsCompact {x | GaussianRate B α x L} := by
  simp only [← quadratic_dual ha]
  exact dual_compact _ _

end Relative
