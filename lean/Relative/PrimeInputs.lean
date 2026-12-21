import Relative.MovingPrimes

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Letters
variable {P Q κ F : Type*} [AddCommGroup F] (A : Letters P Q κ F)

open Completion

/-- In the fixed Kummer field a Chebotarev estimate on individual
dyadic prime sums is sufficient. No square-root error is needed. -/
def Fixed (y z l u : ℝ) : Prop :=
  ∀ v, ∃ d, 4*l ≤ d ∧ d ≤ u ∧ ∀ a ∈ Set.Icc (y + log 2) z,
    |rough (A.aim v) A.g a - d * exp a / 2| ≤ d * exp a / 4

/-- The alternative in which the Kummer field can vary. -/
def Growing (p : Panel) (z : ℝ) : Prop :=
  ∃ (w : Bump) (c C : ℝ), 1 ≤ c ∧ 4*c^2 ≤ C ∧ C ≤ exp p.T ∧
    8 ≤ w.I * exp p.T ∧ 16 ≤ (1/c)*w.I*exp p.T ∧
    p.l₁ = (1/c)*w.I/8 ∧ p.l₂ = 4*p.k + (1/c)*w.I/8 ∧
    ∀ v, A.Moving v w p.b (p.b*p.L) p.T (Scale.cut p.L p.b p.T) z c C p.k

def PrimeInput (p : Panel) (z : ℝ) :=
  (p.b = 0 ∧ A.Fixed (Scale.cut p.L p.b p.T) z p.l₁ p.l₂) ∨ A.Growing p z

variable {A} {p : Panel} {z : ℝ}

theorem PrimeInput.bounds (h : A.PrimeInput p z) (q : p.Valid)
    (r : Scale.Range p.k p.L p.b p.T p.Z z) :
    A.Shells (Scale.cut p.L p.b p.T) z (p.b*p.L) p.l₁ p.l₂ := by
  rcases h with ⟨he,h⟩ | h
  · intro v a ha
    obtain ⟨d,hd,hu,hc⟩ := h v
    obtain ⟨h1,h2⟩ := abs_le.mp (hc a ha)
    have hx := mul_le_mul_of_nonneg_right hd (exp_pos a).le
    have hy := mul_le_mul_of_nonneg_right hu (exp_pos a).le
    have hz := mul_pos q.lower (exp_pos a)
    rw [he,zero_mul,neg_zero,exp_zero,mul_one,mul_one]
    constructor <;> linarith
  · obtain ⟨w,c,C,hc,hC,ht,h1,h2,hl,hu,hm⟩ := h
    rw [hl,hu]
    exact A.shells_of_R r w (one_div_pos.mpr (by linarith)) (by nlinarith) ht h1 h2
      (fun v => (hm v).into r.b0 (mul_nonneg r.b0 r.L0) r.Tpos.le hc hC r.k1)

end Letters

end Relative
