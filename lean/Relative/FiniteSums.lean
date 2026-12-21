import Relative.Base

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {α β : Type*}

/-- A positive sum compared along an injection. -/
theorem pack (S : Finset α) (T : Finset β) (r : α → β) (f : α → ℝ) (g : β → ℝ)
    (map : ∀ x ∈ S, r x ∈ T) (inj : Set.InjOn r ↑S)
    (le : ∀ x ∈ S, f x ≤ g (r x)) (nn : ∀ y ∈ T, 0 ≤ g y) :
    ∑ x ∈ S, f x ≤ ∑ y ∈ T, g y := by
  calc
    _ ≤ ∑ x ∈ S, g (r x) := sum_le_sum le
    _ = ∑ y ∈ S.image r, g y := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr map) (fun y hy _ => nn y hy)

theorem sum_split_le (s : Finset α) (a b : Finset α) (f : α → ℝ)
    (cover : ∀ x ∈ s, x ∈ a ∨ x ∈ b) (nn : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ a, f x + ∑ x ∈ b, f x := by
  have e : s ⊆ a ∪ b := fun x hx => mem_union.mpr (cover x hx)
  have h := sum_le_sum_of_subset_of_nonneg e (f := f) (fun x _ _ => nn x)
  have h0 : 0 ≤ ∑ x ∈ a ∩ b, f x := sum_nonneg (fun x _ => nn x)
  rw [← sum_union_inter]
  exact h.trans (le_add_of_nonneg_right h0)

theorem bin_sum (s : Finset α) (q : α → β) (f : α → ℝ) {N : Finset β}
    (hn : ∀ x ∈ s, q x ∈ N) :
    ∑ x ∈ s, f x = ∑ n ∈ N, ∑ x ∈ s with q x = n, f x :=
  (sum_fiberwise_of_maps_to hn f).symm

/-- A bound for sums over the preimages of a map. -/
theorem bounded_lifts (s : Finset α) (t : Finset β) (q : α → β)
    {K : ℝ} (h : ∀ y ∈ t, (#{x ∈ s | q x = y} : ℝ) ≤ K)
    (f : α → ℝ) (g : β → ℝ) (hn : ∀ y ∈ t, 0 ≤ g y) (hm : ∀ x ∈ s, q x ∈ t)
    (he : ∀ x ∈ s, f x ≤ g (q x)) :
    ∑ x ∈ s, f x ≤ K * ∑ y ∈ t, g y := by
  rw [bin_sum s q f hm,mul_sum]
  apply sum_le_sum
  intro y hy
  apply le_trans _ (mul_le_mul_of_nonneg_right (h y hy) (hn y hy))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  rw [← (mem_filter.mp hx).2]
  exact he x (mem_filter.mp hx).1

/-- A canonical section suffices on the lower-bound side. -/
theorem one_lift (s : Finset α) (t : Finset β) (q : α → β)
    (f : α → ℝ) (g : β → ℝ) (hn : ∀ x ∈ s, 0 ≤ f x)
    (he : ∀ y ∈ t, ∃ x ∈ s, q x = y ∧ g y ≤ f x) :
    ∑ y ∈ t, g y ≤ ∑ x ∈ s, f x := by
  have hs : ∑ x ∈ s, f x = ∑ y ∈ s.image q, ∑ x ∈ s with q x = y, f x :=
    bin_sum s q f (fun _ hx => mem_image_of_mem _ hx)
  rw [hs]
  have h : t ⊆ s.image q := by
    intro y hy
    obtain ⟨x,hx,rfl,_⟩ := he y hy
    exact mem_image_of_mem _ hx
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ =>
    sum_nonneg fun x hx => hn x (mem_filter.mp hx).1))
  apply sum_le_sum
  intro y hy
  obtain ⟨x,hx,heq,hg⟩ := he y hy
  exact hg.trans (single_le_sum (fun z hz => hn z (mem_filter.mp hz).1)
    (mem_filter.mpr ⟨hx,heq⟩))

end Relative
