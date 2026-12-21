import Relative.Vectors

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι]
variable {B : κ → ι → ℝ} {I : Finset κ} {L : ℝ}

def Supported (I : Finset κ) (x : κ → ℝ) := ∀ c ∉ I, x c = 0

def Spanning (B : κ → ι → ℝ) (I : Finset κ) : Prop :=
  ∀ y ∈ LinearMap.range (project B), ∃ x, Supported I x ∧ project B x = y

omit [Fintype ι] in
theorem spanning_basis (B : κ → ι → ℝ) :
    ∃ I, Spanning B I ∧ (∀ x, Supported I x → project B x = 0 → x = 0) := by
  have hu : Spanning B univ := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,by simp [Supported],rfl⟩
  let s : Finset (Finset κ) := univ.filter (Spanning B)
  obtain ⟨I,hI,hmin⟩ := exists_min_image s card ⟨univ,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have h := (mem_filter.mp hI).2
  refine ⟨I,h,fun w hw he => ?_⟩
  funext c
  change w c = 0
  by_contra hc
  have hi : c ∈ I := by by_contra hnot; exact hc (hw c hnot)
  have hs : Spanning B (I.erase c) := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := h y hy
    refine ⟨x - (x c / w c) • w,?_,by rw [map_sub,map_smul,he,smul_zero,sub_zero,hxy]⟩
    intro i ha
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hic : i = c
    · rw [hic,div_mul_cancel₀ _ hc,sub_self]
    have hb : i ∉ I := fun h' => ha (mem_erase.mpr ⟨hic,h'⟩)
    simp [hx i hb,hw i hb]
  exact (not_le.mpr (card_erase_lt_of_mem hi)) (hmin _ (mem_filter.mpr ⟨mem_univ _,hs⟩))

def extend (I : Finset κ) : (I → ℝ) →ₗ[ℝ] (κ → ℝ) where
  toFun f c := if h : c ∈ I then f ⟨c,h⟩ else 0
  map_add' f g := by ext i; by_cases h : i ∈ I <;> simp [h]
  map_smul' a f := by ext i; by_cases h : i ∈ I <;> simp [h]

omit [Fintype κ] in
theorem extend_restrict {x : κ → ℝ} (h : Supported I x) :
    extend I (fun i => x i.val) = x := by
  funext i
  by_cases hi : i ∈ I
  · simp [extend,hi]
  · simp [extend,hi,h i hi]

omit [Fintype κ] in
theorem extend_supported (f : I → ℝ) : Supported I (extend I f) := by
  intro i hi
  simp [extend,hi]

omit [Fintype κ] in
theorem extend_inj (I : Finset κ) : Function.Injective (extend I) := by
  intro f g h
  ext i
  simpa [extend,i.property] using congrFun h i.val

end Relative
