import Relative.Singular

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Symmetric
variable {ι : Type*} [Fintype ι]

def On (S : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) := ∀ x y, pair y (S x) = pair x (S y)

variable {S : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}

theorem cancel_range (h : On S) {x : ι → ℝ} (hx : x ∈ LinearMap.range S)
    (he : S x = 0) : x = 0 := by
  obtain ⟨u,rfl⟩ := hx
  have ha := h u (S u)
  rw [he,pair_zero] at ha
  have hb := pair_sq (S u)
  rw [ha] at hb
  exact norm_le_zero_iff.mp (by nlinarith)

def restriction (S : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :=
  S.rangeRestrict.comp (LinearMap.range S).subtype

theorem regular (h : On S) : Function.Bijective (restriction S) := by
  have hi : Function.Injective (restriction S) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro y he
    exact Subtype.ext (cancel_range h y.property (congrArg Subtype.val he))
  exact ⟨hi,LinearMap.surjective_of_injective hi⟩

def reduce (h : On S) : LinearMap.range S ≃ₗ[ℝ] LinearMap.range S :=
  LinearEquiv.ofBijective (restriction S) (regular h)

def shadow (h : On S) : (ι → ℝ) →ₗ[ℝ] LinearMap.range S :=
  (reduce h).symm.toLinearMap.comp S.rangeRestrict

def proj (h : On S) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  (LinearMap.range S).subtype.comp (shadow h)

def inverse (h : On S) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  (LinearMap.range S).subtype.comp ((reduce h).symm.toLinearMap.comp (shadow h))

theorem s_proj (h : On S) (x) : S (proj h x) = S x :=
  congrArg Subtype.val ((reduce h).apply_symm_apply (S.rangeRestrict x))

theorem fixes (h : On S) {x} (hx : x ∈ LinearMap.range S) : proj h x = x :=
  congrArg Subtype.val ((reduce h).symm_apply_apply ⟨x,hx⟩)

theorem s_inv (h : On S) (x) : S (inverse h x) = proj h x :=
  congrArg Subtype.val ((reduce h).apply_symm_apply (shadow h x))

theorem inv_s (h : On S) (x) : inverse h (S x) = proj h x := by
  have he : shadow h (S x) = S.rangeRestrict x :=
    Subtype.ext (fixes h (LinearMap.mem_range_self S x))
  change ((reduce h).symm (shadow h (S x))).val = _
  rw [he]
  rfl

end Symmetric

end Relative
