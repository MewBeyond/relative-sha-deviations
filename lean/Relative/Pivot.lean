import Relative.Spanning

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι]
variable {B : κ → ι → ℝ} {I : Finset κ} {L : ℝ}

def dimension (B : κ → ι → ℝ) := Module.finrank ℝ (LinearMap.range (project B))

structure Pivot (B : κ → ι → ℝ) (I : Finset κ) (L : ℝ) : Prop where
  one : 1 ≤ L
  spans : Spanning B I
  control : ∀ x, Supported I x → ‖x‖ ≤ L * ‖project B x‖
  dim : I.card = dimension B

theorem has_pivot (B : κ → ι → ℝ) : ∃ I L, Pivot B I L := by
  obtain ⟨I,h,hind⟩ := spanning_basis B
  let f := (project B).comp (extend I)
  have hr : LinearMap.range f = LinearMap.range (project B) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨extend I x,rfl⟩
    intro hy
    obtain ⟨x,hx,hxy⟩ := h y hy
    exact ⟨fun c => x c.val,by rw [LinearMap.comp_apply,extend_restrict hx,hxy]⟩
  have hk : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply extend_inj I
    rw [map_zero]
    exact hind _ (extend_supported x) hx
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hk
  let r := (extend I).comp g
  let p : (ι → ℝ) →L[ℝ] (κ → ℝ) := r.toContinuousLinearMap
  refine ⟨I,1+‖p‖,le_add_of_nonneg_right (norm_nonneg _),h,?_,?_⟩
  · intro x hx
    have hx' : p (project B x) = x := by
      let z : I → ℝ := fun c => x c.val
      have hz : extend I z = x := extend_restrict hx
      change extend I (g (project B x)) = x
      rw [← hz]
      change extend I ((g.comp f) z) = _
      rw [hg]
      rfl
    have ht := p.le_opNorm (project B x)
    rw [hx'] at ht
    exact ht.trans (by rw [add_mul]; exact le_add_of_nonneg_left (by positivity))
  · rw [dimension,← hr,LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hk),
      Module.finrank_pi,Fintype.card_coe]

def width (B : κ → ι → ℝ) := ∑ c, ‖B c‖

theorem width_nn (B : κ → ι → ℝ) : 0 ≤ width B := sum_nonneg fun _ _ => norm_nonneg _

theorem project_box {x : κ → ℝ} {R : ℝ} (hx : ∀ c, |x c| ≤ R) :
    ‖project B x‖ ≤ width B * R := by
  change ‖∑ c, x c • B c‖ ≤ _
  rw [width,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (hx c) (norm_nonneg _)

end Relative
