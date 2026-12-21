import Relative.RestrictedInverse

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Symmetric

variable {ι : Type*} [Fintype ι] {S : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}

theorem proj_symm (h : On S) : On (proj h) := by
  have he (x y) : pair y (proj h x) = pair (proj h y) (proj h x) := by
    obtain ⟨z,hz⟩ := (show proj h x ∈ LinearMap.range S from (shadow h x).property)
    rw [← hz,h z y,h z,s_proj]
  intro x y
  rw [he x y,he y x,pair_comm]

structure Penrose (S G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop where
  sgs : ∀ x, S (G (S x)) = S x
  gsg : ∀ x, G (S (G x)) = G x
  sg : On (S.comp G)
  gs : On (G.comp S)

theorem penrose (h : On S) : Penrose S (inverse h) where
  sgs x := by rw [inv_s,s_proj]
  gsg x := by
    rw [inv_s]
    exact fixes h (show inverse h x ∈ LinearMap.range S from
      ((reduce h).symm (shadow h x)).property)
  sg := by rw [show S.comp (inverse h) = proj h from LinearMap.ext (s_inv h)]
           exact proj_symm h
  gs := by rw [show (inverse h).comp S = proj h from LinearMap.ext (inv_s h)]
           exact proj_symm h

theorem Penrose.solve {G} (p : Penrose S G) {x} (hx : x ∈ LinearMap.range S) :
    S (G x) = x := by
  obtain ⟨y,rfl⟩ := hx
  exact p.sgs y

end Symmetric
variable {κ ι : Type*} [Fintype κ] [Fintype ι] {α : κ → ℝ}
  {B : κ → ι → ℝ} {x t : ι → ℝ} {L : ℝ}

def pseudo (B : κ → ι → ℝ) (α : κ → ℝ) := Symmetric.inverse
  (S := cov B α) (cov_symm B α)

theorem cov_penrose (B : κ → ι → ℝ) (α : κ → ℝ) :
    Symmetric.Penrose (cov B α) (pseudo B α) := Symmetric.penrose (cov_symm B α)

theorem penrose_rate {G} (p : Symmetric.Penrose (cov B α) G) :
    GaussianRate B α x L ↔ x ∈ LinearMap.range (cov B α) ∧ pair x (G x)/2 ≤ L := by
  constructor
  · rintro ⟨u,hu,he⟩
    have hx : x ∈ LinearMap.range (cov B α) := ⟨u,hu⟩
    exact ⟨hx,by rw [same_energy (p.solve hx) hu]; exact he⟩
  exact fun h => ⟨G x,p.solve h.1,h.2⟩

theorem pseudo_dual (ha : ∀ i, 0 ≤ α i) :
    Dual (quadratic B α) x L ↔
      x ∈ LinearMap.range (cov B α) ∧ pair x (pseudo B α x)/2 ≤ L :=
  (quadratic_dual ha).trans (penrose_rate (cov_penrose _ _))

end Relative
