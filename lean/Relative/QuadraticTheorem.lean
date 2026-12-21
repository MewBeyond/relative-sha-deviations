import Relative.QuadraticData
import Relative.QuadraticScale
import Relative.TailTheorem

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Benchmark
open Family
variable {β Ω Q : Type} {D : Family β Ω Unit Unit Unit Q}
    {C : Constants} {f : Filter β} {q : ℝ}

namespace RationalTwo
variable (h : RationalTwo D f) (e : D.Evidence C f)
include h e

theorem density {s : β → Finset Ω} (h₀ : (D.original s).Evidence C f)
    (event : β → Ω → Prop) (hs : ∀ᶠ i in f, D.fields i = (s i).filter (event i)) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ᶠ i in f, (D.fields i).Nonempty ∧
      u * ((2:ℝ)^(D.places i).card)⁻¹ ≤ freq (s i) (event i) ∧
      freq (s i) (event i) ≤ v * ((2:ℝ)^(D.places i).card)⁻¹ := by
  obtain ⟨M,hm⟩ := e.density h₀ event hs
  refine ⟨exp (-M) * exp (-1),exp M,by positivity,exp_pos _,?_⟩
  filter_upwards [hm,h.pattern_bounds e] with i hi hb
  rw [mul_assoc]
  exact ⟨hi.1,(mul_le_mul_of_nonneg_left hb.1 (exp_pos _).le).trans hi.2.1,
    hi.2.2.trans (mul_le_mul_of_nonneg_left hb.2 (exp_pos _).le)⟩

theorem tail (hq : 1 < q) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ᶠ i in f,
      let a := harmonic D i
      let prob := freq (D.fields i) (fun w => 2*q*a ≤ D.stat i w () + D.rank i w ())
      u * target q a ≤ prob ∧ prob ≤ v * target q a := by
  let t := arg q
  obtain ⟨u,v,hu,hv,r⟩ := e.tails () (F := 1+l1 t) (le_add_of_nonneg_right (l1_nn _))
  obtain ⟨_,s⟩ := e.ready 1 le_rfl
  have ha := D.G.A_pos
  have hp := positive hq
  refine ⟨u/(D.G.A*(1+log q/2)),v/(log q/2/D.G.A),by positivity,by positivity,?_⟩
  filter_upwards [r,s,h.lambda e] with i hi hz he
  have H := hi (arg q) (le_add_of_nonneg_left one_pos.le) 1 (sign hq)
  have hi' : (along () : (Unit → ℝ) → Unit → ℝ) = id := by
    funext x a
    cases a
    rfl
  rw [hi',Function.id_comp,Function.id_comp,h.B,he] at H
  have hband := hz.threshold.bands hz.prescribed ()
  rw [he] at hband
  obtain ⟨hl,hr⟩ := benchmark_cost (a := harmonic D i) hband hq
  have hc : half 1 (centre column (line (harmonic D i)) (arg q)) ∘ D.plus i =
      fun w => 2*q*harmonic D i ≤ D.stat i w () + D.rank i w () := by
    funext w
    simp [mean hq,half,coordinate,line,Family.plus]
  simp only [hc] at H
  dsimp only
  constructor
  · exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hl hu.le).trans H.1)
  exact (H.2.trans (mul_le_mul_of_nonneg_left hr hv.le)).trans_eq (by ring)

end RationalTwo
end Benchmark

end Relative
