import Relative.Relaxation

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology.Descent
variable {E : Descent} {l : ℕ} (h : E.Laws l)
include h

theorem torsion_defects :
    ∃ e₁ e₂ : ℕ, E.Z l = E.d l + e₁ + e₂ ∧ e₁ ≤ E.fC l ∧ e₂ ≤ E.hC l := by
  haveI := h.finV
  haveI := finite_base h
  haveI := finite_h2 h
  obtain ⟨ha,hi⟩ := remainder_count l E.res h.groupTorsion E.loc h.localTorsion
  obtain ⟨hb,hj⟩ := tor_tail l E.res E.obs h.infRes
  rw [ha] at hb
  exact ⟨_,_,hb.symm,hi,hj⟩

theorem full_defects (fin : Finite E.loc.ker) :
    ∃ e₁ e₂ : ℕ, E.U l = E.d l + e₁ + e₂ ∧ e₁ ≤ v l E.loc.ker ∧ e₂ ≤ E.hC l := by
  haveI := finite_relaxed h
  haveI := finite_h2 h
  obtain ⟨he,hi,hj⟩ := invariant_order l E.loc h.localTorsion E.res E.obs h.infRes h.groupTorsion
  exact ⟨_,_,he,hi,hj⟩

theorem fixed_bounds :
    E.deltaAll l ≤ E.Z l + E.r + E.sA l + E.sC l ∧
    E.Z l + E.r ≤ E.deltaAll l + 3 * E.sC l := by
  have hi := image_dimension h
  obtain ⟨hn,hr,hf,hp⟩ := norm_bounds h
  obtain ⟨i,j,hz,h₁,h₂⟩ := torsion_defects h
  omega

theorem invariant_bounds (fin : Finite E.loc.ker) :
    E.deltaAll l ≤ E.U l + E.r + E.sA l + E.sC l ∧
    E.U l + E.r ≤ E.deltaAll l + 2 * E.sC l + v l E.loc.ker := by
  have hi := image_dimension h
  obtain ⟨hn,hr,hf,hp⟩ := norm_bounds h
  obtain ⟨i,j,hz,h₁,h₂⟩ := full_defects h fin
  omega

theorem fixed_exact (ha : E.sA l = 0) (hc : E.sC l = 0) :
    E.Z l + E.r = E.deltaAll l := by
  have hd := fixed_bounds h
  omega

theorem invariant_exact (fin : Finite E.loc.ker) (ha : E.sA l = 0) (hc : E.sC l = 0) :
    E.U l + E.r = E.deltaAll l := by
  have hf : E.fC l = 0 := Nat.eq_zero_of_le_zero (hc ▸ (norm_bounds h).2.2.1)
  have hv := v_tor_zero (G := E.loc.ker) h.prime hf
  have hd := invariant_bounds h fin
  omega

omit h in
theorem full_two_bounds (h₂ : E.Laws 2)
    {M : Type*} [AddCommGroup M] [Finite M]
    (a : tor 2 E.V →+ M) (cor : M →+ tor 2 E.loc.ker) (res : tor 2 E.loc.ker →+ M)
    (σ : M →+ M) (hi : Function.Injective a)
    (hfix : ∀ x : M, x ∈ a.range ↔ σ x = x)
    (hk : ∀ x : M, 2 • x = 0) (hn : ∀ x, res (cor x) = x + σ x) :
    E.deltaAll 2 ≤ v 2 M + E.r + E.sA 2 + E.sC 2 ∧
    v 2 M + E.r ≤ E.deltaAll 2 + 4 * E.sC 2 := by
  haveI := finite_base h₂
  have hb := fixed_bounds h₂
  have hf := (norm_bounds h₂).2.2.1
  unfold Z at hb
  unfold fC at hf
  have he := full_two a cor res σ hi hfix hk hn
  omega

end Cohomology.Descent

end Relative
