import Relative.Deletion
import Relative.Growth
import Relative.Vectors

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- One local tuple. Each selected character has an actual support, which
may be empty. The lower bounds will use only nonempty supports. -/
structure Sheet (P Q κ F χ : Type*) [AddCommGroup F] where
  A : Letters P Q κ F
  t : F
  z : ℝ
  chars : Finset χ
  support : χ → Finset P

namespace Sheet
variable {P Q κ F χ : Type*} [AddCommGroup F] (S : Sheet P Q κ F χ)

/-- The idèle relation, tame conductor cutoff and a class group bound
on the number of lifts, before counting supports. -/
structure CFT (M : ℝ) : Prop where
  compatible : ∀ x ∈ S.chars, S.support x ∈ S.A.feasible S.t S.z
  lift : ∀ s ∈ S.A.feasible S.t S.z, s.Nonempty → ∃ x ∈ S.chars, S.support x = s
  fibres : ∀ s, (#{x ∈ S.chars | S.support x = s} : ℝ) ≤ M

def good (y : ℝ) := S.chars.filter fun x => S.support x ∈ S.A.regular S.t y S.z
def other (y : ℝ) := S.chars.filter fun x => S.support x ∈ S.A.bad S.t y S.z
def raised (V : Finset P) (n : κ → ℕ) :=
  S.chars.filter fun x => S.support x ∈ S.A.grown S.t V S.z n

variable {S} {M y : ℝ}

theorem CFT.split_sum (h : S.CFT M) (y : ℝ) (f : χ → ℝ) (hn : ∀ x, 0 ≤ f x) :
    ∑ x ∈ S.chars, f x ≤ ∑ x ∈ S.good y, f x + ∑ x ∈ S.other y, f x := by
  apply sum_split_le _ _ _ _ _ hn
  intro x hx
  exact (Letters.cover (y := y) (h.compatible x hx)).imp
    (fun h' => mem_filter.mpr ⟨hx,h'⟩) (fun h' => mem_filter.mpr ⟨hx,h'⟩)

theorem CFT.restrict (h : S.CFT M) (s : Finset χ) (hs : s ⊆ S.chars)
    (u : Finset (Finset P)) (hu : ∀ x ∈ s, S.support x ∈ u)
    (f : χ → ℝ) (g : Finset P → ℝ)
    (hg : ∀ a, 0 ≤ g a) (hf : ∀ x ∈ s, f x ≤ g (S.support x)) :
    ∑ x ∈ s, f x ≤ M * ∑ a ∈ u, g a := by
  apply bounded_lifts s u S.support _ f g (fun a _ => hg a) hu hf
  intro a _
  have hh : (#{x ∈ s | S.support x = a} : ℝ) ≤ M :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans (h.fibres a)
  convert hh using 5

theorem CFT.raised_card (h : S.CFT M) {V : Finset P} (hv : V ⊆ S.A.all)
    (hz : 4*log 2 < S.z) (n : κ → ℕ) :
    (S.A.grown S.t V S.z n).card ≤ (S.raised V n).card := by
  have he : S.A.grown S.t V S.z n ⊆ (S.raised V n).image S.support := by
    intro s hs
    obtain ⟨hf,hn,_⟩ := Letters.grown_facts hz hv hs
    obtain ⟨x,hx,hxs⟩ := h.lift _ hf hn
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hxs.symm ▸ hs⟩,hxs⟩
  exact (card_le_card he).trans card_image_le

variable {V : Finset P} {S : Sheet P Q κ F χ}

theorem raised_pack (hv : V ⊆ S.A.all) (hz : 4*log 2 < S.z)
    (J : Finset (κ → ℕ)) (f : χ → ℝ) (g : (κ → ℕ) → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    (hl : ∀ n ∈ J, ∀ x ∈ S.raised V n, g n ≤ f x) :
    ∑ n ∈ J, ((S.raised V n).card : ℝ) * g n ≤ ∑ x ∈ S.chars, f x := by
  simp_rw [← nsmul_eq_mul,← sum_const]
  rw [sum_sigma']
  refine pack _ _ (fun x => x.2) _ _ (fun x hx =>
    (mem_filter.mp (mem_sigma.mp hx).2).1) ?_ (fun x hx =>
      hl _ (mem_sigma.mp hx).1 _ (mem_sigma.mp hx).2) (fun x _ => hf x)
  rintro ⟨n,x⟩ hx ⟨m,y⟩ hy he
  change x = y at he
  subst y
  have hx' : x ∈ S.raised V n := (mem_sigma.mp hx).2
  have hy' : x ∈ S.raised V m := (mem_sigma.mp hy).2
  have h1 := (Letters.grown_facts hz hv (mem_filter.mp hx').2).2.2.1
  have h2 := (Letters.grown_facts hz hv (mem_filter.mp hy').2).2.2.1
  have he' := h1.symm.trans h2
  rw [he']

end Sheet

end Relative
