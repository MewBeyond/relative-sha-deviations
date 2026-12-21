import Relative.ActualDual
import Relative.OrderMean

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology.Descent.Isogeny
variable {E : Descent} {P : E.Isogeny} {l : ℕ} {K : P.Kummer l}

/-- The order quotient, including every prime part, is an integral
power. The exponent is signed. -/
theorem power (h : E.Laws l) (p : P.Laws l K) :
    ∃ n : ℤ, P.Y l = (n:ℝ) ∧
      (Nat.card P.over : ℝ) / (Nat.card P.A * (Nat.card P.B : ℝ)) = (l:ℝ)^n := by
  refine ⟨(P.D l:ℤ) - P.k l,?_,?_⟩
  · simp only [Int.cast_sub,Int.cast_natCast,ratio_dimension h p]
  have hl : 0 < (l:ℝ) := by exact_mod_cast h.prime.pos
  rw [← unlog h p,ratio_dimension h p,sub_eq_add_neg,mul_add,exp_add,mul_neg,exp_neg]
  rw [zpow_sub₀ hl.ne',zpow_natCast,zpow_natCast,div_eq_mul_inv]
  rw [mul_comm (log (l:ℝ)),← log_pow,exp_log (by positivity)]
  rw [mul_comm (log (l:ℝ)),← log_pow,exp_log (by positivity)]

end Cohomology.Descent.Isogeny

namespace Letters
variable {P Q κ F : Type*} [AddCommGroup F]

theorem fixed_source (A : Letters P Q κ F) (l d k : ℕ) (g : Q → ℝ) (a : ℝ) (p : Panel) (z : ℝ) :
    A.Sourcing l d k ∅ g a p z ↔ A.Fixed (Scale.cut p.L p.b p.T) z p.l₁ p.l₂ := by
  simp only [Sourcing,ne_eq,not_true_eq_false,false_and,or_false,true_and]

end Letters

namespace Frobenius
variable {Γ κ ι : Type*} [Fintype Γ] [Fintype κ] [Fintype ι] (G : Frobenius Γ κ ι)

def euler (t : ι → ℝ) := ∑ c, G.α c * exp (pair t (G.B c))

theorem origin : G.euler 0 = G.k / G.cyc := by
  simpa only [euler,zero_pair,exp_zero,mul_one] using G.sum_rate

theorem centered (t : ι → ℝ) :
    G.euler t - G.euler 0 = lap G.cols (fun _ => G.u) t := by
  rw [origin,← G.sum_rate]
  exact (lap_eq G.B G.α t).symm.trans (class_lap G.cl G.u G.B t)

theorem image :
    LinearMap.range (cov G.cols (fun _ => G.u)) = LinearMap.range (project G.B) := by
  rw [cols,← class_cov]
  exact covariance_range G.α_pos _

theorem degrees :
    Module.finrank ℝ (LinearMap.range (cov G.cols (fun _ => G.u))) = dimension G.B := by
  rw [G.image,dimension]

end Frobenius

end Relative
