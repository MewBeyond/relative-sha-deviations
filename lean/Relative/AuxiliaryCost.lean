import Relative.Auxiliary
import Relative.EulerLower

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Auxiliary
variable {P M H : Type*} [AddCommGroup M] [AddCommGroup H]

theorem charge_change {a b : P →₀ M} {F : Finset P}
    (e : ∃ T ⊆ F, Disjoint a.support T ∧ b.support = a.support ∪ T)
    (w g : P → ℝ) (hg : ∀ p, 0 ≤ g p) :
    charge g b.support ≤ charge g a.support + charge g F ∧
    |charge w b.support - charge w a.support| ≤ ∑ p ∈ F, |w p| ∧
    a.support ⊆ b.support := by
  obtain ⟨T,hT,hd,he⟩ := e
  unfold charge
  rw [he,sum_union hd,sum_union hd,add_sub_cancel_left]
  refine ⟨add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hT (fun p _ _ => hg p)),
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg hT
      (fun _ _ _ => abs_nonneg _)),subset_union_left⟩

/-- Comparison of finite weighted sets after reserving a fixed correction set.
Support weights are arbitrary real additive scores; costs are nonnegative. -/
theorem lift_weight [Finite H] (d : (P →₀ M) →+ H) (h : H) (hh : h ∈ d.range) :
    ∃ F : Finset P, ∀ (g w : P → ℝ), (∀ p, 0 ≤ g p) →
      ∀ (z : ℝ) (s t : Finset (P →₀ M)),
      (∀ a ∈ s, Disjoint a.support F ∧ a.support.Nonempty ∧
        charge g a.support ≤ z - charge g F) →
      (∀ b, d b = h → b.support.Nonempty → charge g b.support ≤ z → b ∈ t) →
      ∑ a ∈ s, exp (charge w a.support) ≤
        exp (∑ p ∈ F, |w p|) * ∑ b ∈ t, exp (charge w b.support) := by
  obtain ⟨F,r,hr,_,hi,he⟩ := complete d h hh
  refine ⟨F,?_⟩
  intro g w hg z s t hs ht
  rw [mul_sum]
  refine pack _ _ r _ _ ?_ (hi.mono (fun x hx => (hs x hx).1)) ?_
    (fun _ _ => (mul_pos (exp_pos _) (exp_pos _)).le)
  · intro x hx
    obtain ⟨hd,hn,hz⟩ := hs x hx
    obtain ⟨hc,_,hsub⟩ := charge_change (he x hd) w g hg
    exact ht (r x) (hr x) (hn.mono hsub) (by linarith)
  · intro x hx
    have hw := (abs_le.mp (charge_change (he x (hs x hx).1) w g hg).2.1).1
    rw [← exp_add, exp_le_exp]
    linarith

end Auxiliary

end Relative
