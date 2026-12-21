import Relative.Adjusted

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Family
variable {β Ω Γ κ ι Q : Type}
    (D : Family β Ω Γ κ ι Q)

/-- The same model before imposing the moving local conditions. -/
def original (s : β → Finset Ω) : Family β Ω Γ κ ι Q :=
  { D with places := fun _ => ∅, fields := s }

variable (s : β → Finset Ω)
theorem original_fixed : (D.original s).Fixed := fun _ => rfl

theorem original_a (i) : (D.original s).a i = D.full i := by
  funext c
  simp only [original,a,full,w,g,sdiff_empty]

theorem original_inert (i) : (D.original s).j i = 0 := by
  simp [j,original]

theorem weights_le (p) (hp : 1 < D.norm p) : D.w p ≤ D.G.k := by
  have hg : 0 ≤ D.g p := log_nonneg (by exact_mod_cast hp.le)
  exact (D.weights p).2.trans (mul_le_of_le_one_right D.G.k_pos.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr hg)))

theorem price_pos (i) : 0 < D.price i :=
  Pattern.positive _ _ (fun v _ => (D.weights v).1) D.G.k_pos _ _ _

theorem price_eq (i) :
    D.price i = ((D.G.l : ℝ)^(D.places i).card)⁻¹ * D.G.k ^ D.j i /
      ∏ p ∈ D.places i with D.norm p % D.G.l = 1, (1 + D.G.k/(D.norm p:ℝ))
    := by
  have hn (p) (hp : D.norm p % D.G.l = 1) : 0 < D.norm p := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.zero_mod] at hp
    contradiction
  unfold price Pattern.factor b Frobenius.L
  rw [Pattern.transfer D.G.l (D.places i).card D.G.prime.one_lt,prod_filter]
  congr 1
  refine prod_congr rfl fun p _ => ?_
  unfold w
  split
  · next he => rw [D.reciprocal p (hn p he),← mul_div_assoc,mul_one]
  simp

end Family

end Relative
