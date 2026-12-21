import Relative.PatternTheorem
import Relative.QuadraticTail

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Benchmark
open Family
variable {β Ω Q : Type} {D : Family β Ω Unit Unit Unit Q}
    {C : Constants} {f : Filter β} {q : ℝ}

/-- Q indexes odd rational primes. The fixed local choices (real and
split at two) enter through the character tuples. -/
structure RationalTwo (D : Family β Ω Unit Unit Unit Q) (f : Filter β) : Prop where
  prime : D.G.l = 2
  cyclotomic : D.G.cyc = 1
  rational : D.G.base = 1
  two : D.G.dim () () = 2
  odd : ∀ p, D.norm p % 2 = 1
  power : D.A₀ = 2
  above : ∀ᶠ i in f, ∀ p ∈ D.places i, D.X i < (D.norm p:ℝ) ∧ (D.norm p:ℝ) < D.X i^2

def harmonic (D : Family β Ω Unit Unit Unit Q) (i : β) :=
  ∑ p ∈ D.primes i, 1/(D.norm p:ℝ)

namespace RationalTwo
variable (h : RationalTwo D f)
include h

theorem k : D.G.k = 1 := by norm_num [Frobenius.k,h.prime]
theorem L : D.G.L = log 2 := by norm_num [Frobenius.L,h.prime]
theorem Z (i) : D.Z i = log (D.X i) := by rw [Family.Z,h.k,div_one]

theorem B : D.G.B = column := by
  funext c j
  cases c; cases j
  norm_num [Frobenius.B,h.two,column,line]

theorem group_rate : D.G.u = 1 := by
  simp [Frobenius.u,h.k,h.cyclotomic]

theorem reciprocal (p) : D.w p = 1/(D.norm p:ℝ) := by
  have hp : 0 < D.norm p := by
    by_contra! he
    have hu := h.odd p
    rw [Nat.eq_zero_of_le_zero he,Nat.zero_mod] at hu
    contradiction
  rw [Family.w,h.prime,if_pos (h.odd p),h.k,one_mul,D.reciprocal p hp]

theorem lambda (e : D.Evidence C f) :
    ∀ᶠ i in f, D.a i = line (harmonic D i) := by
  obtain ⟨_,v⟩ := e.parameters
  filter_upwards [h.above,v.prescribed] with i hi p
  have he : D.primes i \ D.places i = D.primes i := by
    refine sdiff_eq_self_of_disjoint (disjoint_left.mpr ?_)
    intro x hx hq
    have hh := (p.segment x).mp hx
    rw [h.Z] at hh
    exact hh.not_gt (Real.log_lt_log (zero_lt_one.trans p.Xgt) (hi x hq).1)
  funext j
  simp [Family.a,he,h.reciprocal,line,harmonic]

theorem pattern_bounds (e : D.Evidence C f) :
    ∀ᶠ i in f, exp (-1) * ((2:ℝ)^(D.places i).card)⁻¹ ≤ D.price i ∧
      D.price i ≤ ((2:ℝ)^(D.places i).card)⁻¹ := by
  obtain ⟨_,v⟩ := e.ready 1 le_rfl
  filter_upwards [h.above,v] with i hi r
  have hp := r.prescribed
  have hx := zero_lt_one.trans hp.Xgt
  have hb := Pattern.count_condition (D.places i) (hp.mainRange r.threshold.time)
    r.threshold.large rfl
  rw [h.Z,exp_log hx] at hb
  have hw (p) (ht : p ∈ D.places i) : D.w p ≤ 1/D.X i := by
    rw [h.reciprocal]
    exact one_div_le_one_div_of_le hx (hi p ht).1.le
  unfold Family.price Family.b
  rw [h.k,h.L]
  obtain ⟨hl,hu⟩ := pattern (D.places i) D.w (D.j i) (fun p _ => (D.weights p).1) hw
  refine ⟨le_trans ?_ hl,hu⟩
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    ((le_div_iff₀ hx).mpr (by linarith))) (by positivity)

end RationalTwo
end Benchmark

end Relative
