import Relative.RatioMoment

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

open Cohomology
namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    {D : Family β Ω Γ κ ι Q} {C : Constants} {f : Filter β}
    {i : β} {F G : ℝ}
    {S : Smith.Layout β Ω ι κ Q} {h : β → ℝ}

namespace Evidence
variable (e : D.Evidence C f) (s : D.SmithInputs S f)
include e s

theorem mean_quotient (g : D.Fixed) (j : ι) (hj : D.kind j = .Y) :
    (∀ᶠ i in f, ∀ w ∈ D.fields i,
      ∃ (E : Descent) (P : E.Isogeny) (K : P.Kummer D.G.l),
      E.Laws D.G.l ∧ P.Laws D.G.l K ∧ D.orderQuotient j i w =
        (Nat.card P.over : ℝ) / (Nat.card P.A * (Nat.card P.B : ℝ))) ∧
    Tendsto (fun i => log (avg (D.fields i) (D.orderQuotient j i)) / D.T i)
      f (𝓝 (D.Λ (D.G.L • axis j))) := by
  constructor
  · filter_upwards [e.records] with i a w hw
    obtain ⟨_,o⟩ := a
    obtain ⟨E,P,K,he,hp,_,hz⟩ := o.quotient hw hj
    exact ⟨E,P,K,he,hp,hz⟩
  simpa only [logMoment,moment,expo,pair_smul_left,pair_axis,orderQuotient] using
    e.rank_limit s g (D.G.L • axis j)

theorem exponent_three (g : D.Fixed) (j : ι) (hj : D.kind j = .Y)
    (hl : D.G.l = 2) (hc : D.G.cyc = 1) (hb : ∀ c, D.G.B c j = 2) :
    Tendsto (fun i => log (avg (D.fields i) (D.orderQuotient j i)) / D.T i)
      f (𝓝 3) := by
  have hE : D.Λ (D.G.L • axis j) = 3 := by
    haveI : Nonempty Γ := ⟨D.G.identity⟩
    have hn : 0 < (Fintype.card Γ:ℝ) := by positivity
    have h₁ : exp (D.G.L * 2) = 4 := by
      rw [Frobenius.L,hl,mul_two,exp_add]
      norm_num [exp_log (by norm_num : (0:ℝ)<2)]
    unfold Λ lap test
    simp only [pair_smul_left,pair_axis,Frobenius.cols,Function.comp_apply,hb,h₁,
       sum_const,card_univ,nsmul_eq_mul]
    rw [Frobenius.u,Frobenius.k,hl,hc]
    norm_num
  have t := (e.mean_quotient s g j hj).2
  rwa [hE] at t

end Evidence
end Family

end Relative
