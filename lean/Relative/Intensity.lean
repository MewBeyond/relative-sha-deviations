import Relative.Budget

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ : Type*} [Fintype κ]

theorem coeff_mono {a b : κ → ℝ} (ha : ∀ c, 0 ≤ a c) (he : ∀ c, a c ≤ b c) (n : κ → ℕ) :
    coeff a n ≤ coeff b n := by
  exact prod_le_prod (fun i _ => div_nonneg (pow_nonneg (ha i) _) (by positivity))
    (fun i _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ (ha i) (he i) _) (by positivity))

theorem coeff_tilt (a x : κ → ℝ) (n : κ → ℕ) :
    coeff (fun c => a c * exp (x c)) n =
      coeff a n * exp (∑ c, (n c : ℝ) * x c) := by
  unfold coeff
  rw [exp_sum,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [mul_pow, exp_nat_mul]
  ring

theorem coeff_compare {a b : κ → ℝ} {D L α : ℝ} (ha : ∀ c, 0 ≤ a c)
    (hp : 0 < α) (hb : ∀ c, α ≤ b c) (hl : 0 ≤ L)
    (he : ∀ c, a c ≤ b c + L) (n : κ → ℕ) (hn : (total n : ℝ) ≤ D * α) :
    coeff a n ≤ coeff b n * exp (D * L) := by
  have ht (c : κ) : a c ≤ b c * exp (L / α) := by
    have h0 := hp.le.trans (hb c)
    calc
      a c ≤ b c + L := he c
      _ = b c + α * (L / α) := by field_simp
      _ ≤ b c * (L / α + 1) := by
        rw [mul_add,mul_one,add_comm]
        exact add_le_add (mul_le_mul_of_nonneg_right (hb c) (by positivity)) le_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) h0
  refine (coeff_mono ha ht n).trans ?_
  rw [coeff_tilt b (fun _ => L / α),← sum_mul,← Nat.cast_sum]
  apply mul_le_mul_of_nonneg_left _ (coeff_nonneg (fun c => hp.le.trans (hb c)) n)
  apply exp_le_exp.mpr
  calc
    _ ≤ D * α * (L / α) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by field_simp

namespace Pool
variable {P Q : Type*} (A : Pool P Q κ)

/-- The reduced pool may omit small and very large primes. -/
theorem lower_harmonic {a : κ → ℝ} {D L α H : ℝ} (ha : ∀ c, 0 ≤ a c)
    (hp : 0 < α) (hb : ∀ c, α ≤ A.rates c) (hl : 0 ≤ L)
    (he : ∀ c, a c ≤ A.rates c + L) (n : κ → ℕ) (hn : (total n : ℝ) ≤ D * α)
    {g : P → ℝ} (hg : ∀ p, 0 ≤ g p) (hH : 0 < H)
    (hs : 4 * D^2 * A.scatter ≤ 1)
    (hg' : 4 * D * (∑ p ∈ A.all, A.w p * g p) ≤ H) :
    coeff a n ≤ (2 * exp (D * L)) * ∑ s ∈ A.light n g H, A.weight s := by
  refine (coeff_compare ha hp hb hl he n hn).trans ?_
  have h := A.enough n hg hH hp hb hn hs hg'
  exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq (by ring)

end Pool

end Relative
