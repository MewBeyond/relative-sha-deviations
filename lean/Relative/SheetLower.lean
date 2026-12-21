import Relative.Distance

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Sheet
variable {P Q κ F χ ι : Type*} [AddCommGroup F] [Fintype κ] [Fintype ι]
    {S : Sheet P Q κ F χ} {B : κ → ι → ℝ} {X : χ → ι → ℝ}
    {M H J k L b T Z l₁ l₂ : ℝ}

open Scale
theorem lower (c : S.CFT M)
    (h : Range k L b T Z S.z) (e : Large k L T)
    (hs : S.A.Shells (cut L b T) S.z (b*L) l₁ l₂) (hl : 0 < l₁)
    {V : Finset P} {α D G : ℝ} (r : S.A.Reserve V S.z α D G)
    (hc : S.close B X H) (hj : ∀ c, ‖B c‖ ≤ J)
    (f : (ι → ℝ) → ℝ) (g : (κ → ℕ) → ℝ) (hg : ∀ n, 0 ≤ g n)
    (hf : ∀ x, 0 ≤ f x) (W : Finset (κ → ℕ))
    (hn : ∀ n ∈ W, (total n : ℝ) ≤ D * α)
    (hfg : ∀ n ∈ W, ∀ x, dist x (grid B n) ≤ H+J → g n ≤ f x) :
    star (b*L) Z S.z * (l₁/(2*exp (D*G))) * (∑ n ∈ W, coeff S.A.pool.rates n * g n) ≤
      ∑ x ∈ S.chars, f (X x) := by
  obtain ⟨hy,hz⟩ := h.separation e
  apply le_trans _ (raised_pack r.sub hz W (fun x => f (X x)) g (fun _ => hf _)
    (fun n hn x hx => hfg n hn _ (near_raised hc hj r.sub hz hx)))
  rw [mul_sum]
  apply sum_le_sum
  intro n hw
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hg n)
  apply le_trans _ (Nat.cast_le.mpr (c.raised_card r.sub hz n))
  have he := Letters.growth_lower S.t n hs hz h.origin.1 h.upper hy hl.le r (hn n hw)
  apply le_of_mul_le_mul_left _ (show 0 < 2*exp (D*G) by positivity)
  exact le_trans (le_of_eq (by field_simp)) he

end Sheet

end Relative
