import Relative.Benchmark

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Benchmark

def target (q a : ℝ) := exp (-a*(1-q+q*log q)) / √a

theorem price {q a : ℝ} (hq : 1 < q) (ha : 1 ≤ a) :
    target q a / (1+log q/2) ≤ tailRate column (line a) (arg q)
      (centre column (line a) (arg q)) (√a) ∧
    tailRate column (line a) (arg q) (centre column (line a) (arg q)) (√a) ≤
      target q a / (log q/2) := by
  have hp := positive hq
  have hs : 1 ≤ √a := by simpa using sqrt_le_sqrt ha
  have hs' : 0 < √a := by linarith
  rw [tailRate,exponent hq,show arg q () = log q/2 from rfl,abs_of_pos hp,target,
    div_div,div_div]
  constructor
  · exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity) (by linarith)
  exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity) (by linarith)

theorem quadratic {Ω : Type*} {s : Finset Ω} {X : Ω → Unit → ℝ}
    {K U H Y c C J A F L q a : ℝ} {I : Finset Unit}
    (h : Comparison s X column (line a) H K U Y c C)
    (hq : 1 < q) (ha : 1 ≤ a)
    (v : Slice column (line a) (arg q) K U F A (√a)) (p : Pivot column I L)
    (hj : H + width column ≤ J)
    (hr : 2*A*Pivot.budget column L (Tail.offset J) ≤ √a) :
    tailLo column c C F H J A L / (1+log q/2) * target q a ≤
      freq s (fun w => 2*q*a ≤ X w ()) ∧
    freq s (fun w => 2*q*a ≤ X w ()) ≤ tailHi column c C F H A L / (log q/2) * target q a := by
  have hb : ∃ i, column i () ≠ 0 := ⟨(),by norm_num [column,line]⟩
  obtain ⟨hl,hu⟩ := h.tails v (sign hq) p hb hj hr
  obtain ⟨h1,h2⟩ := price hq ha
  have ht : (half 1 (centre column (line a) (arg q)) ∘ X) = (fun w => 2*q*a ≤ X w ()) := by
    funext w
    simp [mean hq,half,coordinate,line]
  rw [ht] at hl hu
  constructor
  · exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left h1
      (tailLo_pos _ h.lo h.hi v.one _ _ _ _).le).trans hl)
  exact (hu.trans (mul_le_mul_of_nonneg_left h2
    (tailHi_pos _ h.lo h.hi v.bound_nn v.one _ _).le)).trans_eq (by ring)

end Benchmark

end Relative
