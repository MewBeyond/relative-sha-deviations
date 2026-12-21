import Relative.Sheet

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The deterministic arithmetic tolerance, before adjoining one further column. -/
def Near {χ : Type*} (S : Finset χ) (n : χ → κ → ℕ)
    (B : κ → ι → ℝ) (X : χ → ι → ℝ) (H : ℝ) : Prop :=
  ∀ x ∈ S, dist (X x) (grid B (n x)) ≤ H

def localTilt (u : κ → ℝ) (n : κ → ℕ) := exp (∑ c, (n c : ℝ) * u c)

theorem localTilt_pos (u : κ → ℝ) (n : κ → ℕ) : 0 < localTilt u n := exp_pos _

theorem count_transform {P Q : Type*} (A : Pool P Q κ) (s : Finset P) (u : κ → ℝ) :
    ∏ p ∈ s, exp (u (A.color p)) = localTilt u (A.count s) := by
  unfold localTilt
  rw [← exp_sum]
  congr 1
  have he := sum_fiberwise s A.color (fun p => u (A.color p))
  rw [← he]
  refine sum_congr rfl fun c _ => ?_
  calc
    _ = ∑ _p ∈ s with A.color _p = c, u c :=
      sum_congr rfl (fun p hp => congrArg u (mem_filter.mp hp).2)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl

/-- The only score information needed for the exceptional supports. -/
structure Envelope (B : κ → ι → ℝ) (f : (ι → ℝ) → ℝ) (H U R : ℝ) (u : κ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  positive : 0 ≤ R
  cap : ∀ c, exp (u c) ≤ U
  bound : ∀ n x, dist x (grid B n) ≤ H → f x ≤ R * localTilt u n

namespace Sheet
variable {P Q F χ : Type*} [AddCommGroup F]
    {S : Sheet P Q κ F χ} {B : κ → ι → ℝ} {X : χ → ι → ℝ}
    {H J y : ℝ}

def close (S : Sheet P Q κ F χ) (B : κ → ι → ℝ) (X : χ → ι → ℝ) (H : ℝ) :=
  Near S.chars (S.A.pool.count ∘ S.support) B X H

theorem near_raised (h : S.close B X H) (hj : ∀ c, ‖B c‖ ≤ J)
    {V : Finset P} (hv : V ⊆ S.A.all) (hz : 4 * log 2 < S.z)
    {n : κ → ℕ} {x : χ} (hx : x ∈ S.raised V n) :
    dist (X x) (grid B n) ≤ H + J := by
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  obtain ⟨c,hc⟩ := (Letters.grown_facts hz hv hh).2.2.2
  have he := h x hx
  rw [Function.comp_apply,hc] at he
  exact grid_dist c he (hj c)

variable [Nonempty κ]

theorem near_good (h : S.close B X H) (hj : ∀ c, ‖B c‖ ≤ J)
    (hz : 0 < S.z) {x : χ} (hx : x ∈ S.good y) :
    dist (X x) (grid B (S.A.residue y (S.support x))) ≤ H + J := by
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  have he := h x hx
  rw [Function.comp_apply,S.A.count_residue hz hh] at he
  exact grid_dist _ he (hj _)

end Sheet

end Relative
