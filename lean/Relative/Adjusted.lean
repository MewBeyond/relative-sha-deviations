import Relative.Evidence

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    (D : Family β Ω Γ κ ι Q)

def I := PoissonRate D.G.cols (fun _ => D.G.u)
def II := NormalRate D.G.cols (fun _ => D.G.u)
def Fixed := ∀ i, D.places i = ∅

variable {D} {C : Constants} {f : Filter β}
    {h : β → ℝ}

omit [Fintype Γ] [Fintype κ] [Fintype ι] in
theorem Fixed.b_zero (s : D.Fixed) (i) : D.b i = 0 := by simp [b,s i]

omit [Fintype Γ] [Fintype κ] [Fintype ι] in
theorem Fixed.negligible (s : D.Fixed) (y : β → ℝ) : SmallAt f D.b D.T y := by
  rw [show D.b = _ from funext s.b_zero]
  exact fixed_small _ _

namespace Evidence
variable (e : D.Evidence C f)
include e

theorem adjusted_ldp :
    (large D.fields D.plus D.T).Principle f D.I :=
  Approximation.ldp (cl := D.G.cl) (u := D.G.u) e.approx D.G.u_pos

theorem adjusted_mdp (v : Moderate f D.T h) :
    (moderate D.fields D.plus D.T h D.G.μ).Principle f D.II :=
  Approximation.mdp e.approx D.G.u_pos D.G.onto v

theorem fixed_mgf (s : D.Fixed) (F : ℝ) (hf : 1 ≤ F) :
    ∃ M, ∀ᶠ i in f, ∀ t, l1 t ≤ F →
      |logMoment (D.fields i) (D.plus i) t - D.T i * D.Λ t| ≤ M := by
  obtain ⟨G,r⟩ := e.ready F hf
  refine ⟨logCost (C.lowerBound (D.factor C F) G) (C.upperBound κ) + F*C.H₀ +
    Fintype.card κ * (C.err * (C.U F+1)),?_⟩
  filter_upwards [r,e.records] with i v a t ht
  obtain ⟨R,o⟩ := a
  have hm := v.prescribed.rates.fixed_rates (s.b_zero i) (by linarith [v.threshold.time])
  have hh := (o.compare v).fixed_mgf v.room hm ht o.columns le_rfl
  rw [Frobenius.α,class_lap] at hh
  exact hh

end Evidence
end Family

end Relative
