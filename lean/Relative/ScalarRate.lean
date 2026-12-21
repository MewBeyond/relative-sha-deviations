import Relative.Slope

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Scalar
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
    {B : κ → ι → ℝ} {α : κ → ℝ} {j : ι} {q t L : ℝ}

/-- A closed sublevel of the one-coordinate contraction. -/
def feasible (B : κ → ι → ℝ) (α : κ → ℝ) (j : ι) (q L : ℝ) :=
  ∃ x : ι → ℝ, x j = q ∧ PoissonRate B α x L

def least (B : κ → ι → ℝ) (α : κ → ℝ) (j : ι) (q I : ℝ) :=
  ∀ L, feasible B α j q L ↔ I ≤ L

theorem test_bound (ha : ∀ i, 0 < α i) {x : ι → ℝ} (hx : PoissonRate B α x L)
    (j : ι) (t : ℝ) : t * x j - lap B α (t • axis j) ≤ L := by
  have hu := (poisson_dual ha).mpr hx (t • axis j)
  rw [pair_smul_left,pair_axis] at hu
  exact hu

theorem attained (ha : ∀ i, 0 < α i) (B : κ → ι → ℝ) (j : ι) (t : ℝ) :
    PoissonRate B α (centre B α (t • axis j)) (cost B α j t) := by
  refine ⟨_,tilt_nn _ _ _ (fun i => (ha i).le),rfl,?_⟩
  rw [entropy_tilt ha,pair_smul_left,pair_axis]
  exact le_rfl

theorem optimal (ha : ∀ i, 0 < α i) (e : slope B α j t = q) :
    least B α j q (cost B α j t) := by
  intro L
  constructor
  · rintro ⟨x,hx,hz⟩
    rw [cost,e,← hx]
    exact test_bound ha hz _ _
  intro hu
  exact ⟨_,e,(poisson_dual ha).mp (((poisson_dual ha).mpr (attained ha B j t)).mono hu)⟩

theorem positive (ha : ∀ i, 0 < α i) (e : slope B α j t < project B α j) :
    0 < cost B α j t := by
  by_contra! he
  have hz := ((poisson_dual ha).mpr (attained ha B j t)).mono he
  have hu : translate (lap B α) 0 = lap B α := by funext z; simp [translate]
  rw [← hu] at hz
  have hv := (smooth_lap B α).unique hz
  have h₀ : centre B α 0 = project B α := by simp [centre]
  exact e.ne (congrFun (hv.trans h₀) j)

theorem strict_side (h : ∀ c, 0 ≤ B c j) (hp : ∃ c, 0 < B c j)
    (ha : ∀ i, 0 < α i) (e : slope B α j t = q) (hl : cost B α j t < L) :
    ∃ (x : ι → ℝ) (A : ℝ), x j < q ∧ A < L ∧ PoissonRate B α x A := by
  have hc : Tendsto (cost B α j) (𝓝[<] t) (𝓝 (cost B α j t)) :=
    cost_cont.continuousAt.mono_left nhdsWithin_le_nhds
  have hh : ∀ᶠ u in 𝓝[<] t, u < t := self_mem_nhdsWithin
  obtain ⟨u,hu,hl'⟩ := (hh.and (hc.eventually_lt_const hl)).exists
  exact ⟨_,_,(increasing h hp ha hu).trans_eq e,hl',attained ha B j u⟩

end Scalar

end Relative
