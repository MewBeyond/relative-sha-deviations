import Relative.Loss

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ]
    (D : Family β Ω Γ κ ι Q)
    (C : Constants) (i : β)

structure Parameters (f : Filter β) (J : ℝ) : Prop where
  size : Tendsto D.X f atTop
  allowed : ∀ᶠ i in f, D.Allowed i
  exponent : 0 < D.A₀
  base : D.PrimeTable C J

/-- Uniform regularity at a single cutoff, with no field counts. -/
structure Ready (F G : ℝ) : Prop where
  tilt : 1 ≤ F
  threshold : D.Threshold C F G i
  prescribed : D.Prescription C i
  small : ∃ V, D.Trim i V (D.factor C F) G

namespace Parameters
variable {D C i} {f : Filter β} {J : ℝ} (h : D.Parameters C f J)
include h

theorem prescribed : ∀ᶠ i in f, D.Prescription C i := by
  filter_upwards [h.allowed,h.size.eventually_gt_atTop 1,
    (cutoff_top h.size).eventually (eventually_ge_atTop 1),
    (time_top h.size).eventually (eventually_ge_atTop (exp 1))] with i a x z t
  exact h.base.prescribed a x z t

theorem ready (F : ℝ) (hf : 1 ≤ F) : ∃ G, ∀ᶠ i in f, D.Ready C i F G := by
  let M := D.factor C F
  have hm : 0 < M := D.factor_pos C F
  let d := 1+32*M*J
  have hj := h.base.nn
  have hd : 1 ≤ d := le_add_of_nonneg_right (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (4*M^2 * (D.G.k^2 * D.G.base))
  have hn : 0 < N := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hN)
  obtain ⟨V,hv⟩ := h.base.finite (1+log (N:ℝ))
    (le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hn)))
  let G := (∑ c, D.G.α c) * log d + 2 * Fintype.card κ * J + ∑ v ∈ V, D.w v
  refine ⟨G,?_⟩
  filter_upwards [h.allowed,h.prescribed,threshold h.size C F G,
    (cutoff_top h.size).eventually (eventually_ge_atTop d)] with i a p t z
  obtain ⟨s,hs⟩ := h.base.finite _ ((one_le_div (zero_lt_one.trans_le hd)).mpr z)
  exact ⟨hf,t,p,_,h.base.regular M hm a rfl z hs hn hN.le hv⟩

end Parameters
end Family

end Relative
