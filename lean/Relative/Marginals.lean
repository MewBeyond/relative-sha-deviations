import Relative.TailTheorem
import Relative.Slope

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Scalar
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
    (B : κ → ι → ℝ) (α : κ → ℝ) (j : ι) (t : ℝ)

theorem derivative :
    HasDerivAt (fun u => lap B α (u • axis j)) (slope B α j t) t := by
  simp only [lap,test,pair_smul_left,pair_axis,slope_eq]
  refine HasDerivAt.fun_sum (A := fun i u => α i * (exp (u * B i j)-1)) ?_
  intro i _
  have h := ((((hasDerivAt_id' t).mul_const (B i j)).exp).sub_const 1).const_mul (α i)
  simpa only [one_mul,mul_assoc] using h

theorem line_lap : lap (along j ∘ B) α (line t) = lap B α (t • axis j) := by
  simp only [lap,test,pair_line,pair_smul_left,pair_axis,Function.comp_apply,along,line]

theorem line_mean : centre (along j ∘ B) α (line t) () = slope B α j t := by
  simp only [centre,project_apply,tilt,test,pair_line,Function.comp_apply,along,line,slope_eq]

end Scalar

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    {D : Family β Ω Γ κ ι Q} {C : Constants} {f : Filter β}
    {i : β} {F G : ℝ}


omit [Fintype Γ] in
def marginal (D : Family β Ω Γ κ ι Q) (j : ι) (i : β) (t : ℝ) := D.K i (t • axis j)

omit [Fintype Γ] in
theorem marginal_slope (j : ι) (i : β) (t : ℝ) :
    deriv (D.marginal j i) t = Scalar.slope D.G.B (D.a i) j t :=
  (Scalar.derivative _ _ _ _).deriv

theorem Evidence.scalar_tails (h : D.Evidence C f) (j : ι) {F : ℝ} (hf : 1 ≤ F) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ᶠ i in f,
      ∀ t : ℝ, |t| ≤ F → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → 0 ≤ σ*t →
      let y := deriv (D.marginal j i) t
      let m := exp (D.marginal j i t - t*y) / (1 + |t| * √(D.T i))
      let prob := freq (D.fields i) (fun w => 0 ≤ σ * (D.plus i w j - y))
      u * m ≤ prob ∧ prob ≤ v * m := by
  obtain ⟨u,v,hu,hv,e⟩ := h.tails j hf
  refine ⟨u,v,hu,hv,?_⟩
  filter_upwards [e] with i hi t ht σ hσ hs
  have he := hi (line t) (by rw [l1_line]; exact ht) σ ⟨hσ,hs⟩
  simp only [tailRate,pair_line,Scalar.line_lap] at he
  dsimp only
  rw [marginal_slope,← Scalar.line_mean]
  exact he

end Family

end Relative
