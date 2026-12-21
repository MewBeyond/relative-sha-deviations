import Relative.SmithFamily

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    {D : Family β Ω Γ κ ι Q} {C : Constants} {f : Filter β}
    {i : β} {F G : ℝ}
    {S : Smith.Layout β Ω ι κ Q} {h : β → ℝ}

namespace Evidence
variable (e : D.Evidence C f) (s : D.SmithInputs S f)
include e s

theorem jumps : Jumps f D.fields D.rank D.T D.b := by
  haveI : Nonempty κ := ⟨D.G.cl D.G.identity⟩
  obtain ⟨G,r⟩ := e.ready 1 le_rfl
  let M := Smith.cost (∑ j, S.baseRank j)
    (Fintype.card S.J * Smith.front S.fibre S.prime D.G.k
      (C.lowerBound (D.factor C 1) G)) D.G.k D.G.L S.selCost
  refine ⟨M,Smith.radius D.G.k D.G.L S.layerSize,
    Smith.radius_pos D.G.k_pos D.G.L_pos s.layerPos,?_⟩
  filter_upwards [r,e.records,s.input e 1 G] with i v a z
  obtain ⟨R,o⟩ := a
  rw [← o.fields] at z ⊢
  exact (o.source v).rank_moments v.room z v.threshold.smith

theorem rank_ldp (b : SmallAt f D.b D.T D.T) :
    (large D.fields D.stat D.T).Principle f D.I :=
  Jumps.ldp (X := D.stat) (cl := D.G.cl) (u := D.G.u) (e.jumps s)
    e.approx D.G.u_pos b

theorem rank_mdp (v : Moderate f D.T h) (b : SmallAt f D.b D.T (fun i => h i*√(D.T i))) :
    (moderate D.fields D.stat D.T h D.G.μ).Principle f D.II :=
  Jumps.mdp (X := D.stat) (e.jumps s) e.approx D.G.u_pos D.G.onto v b

theorem fixed_ldp (g : D.Fixed) : (large D.fields D.stat D.T).Principle f D.I :=
  e.rank_ldp s (g.negligible _)

theorem fixed_mdp (g : D.Fixed) (v : Moderate f D.T h) :
    (moderate D.fields D.stat D.T h D.G.μ).Principle f D.II :=
  e.rank_mdp s v (g.negligible _)

theorem rank_mgf (F : ℝ) (hf : 1 ≤ F) {b₀ : ℝ} (hb : ∀ᶠ i in f, D.b i ≤ b₀ * D.T i) :
    ∃ M, ∀ᶠ i in f, ∀ t, l1 t ≤ F →
      |logMoment (D.fields i) (D.stat i) t - D.T i * D.Λ t| ≤ M * D.T i / log (D.T i) := by
  obtain ⟨G,r⟩ := e.ready (2*F) (by linarith)
  obtain ⟨M,d,hd,hg⟩ := e.jumps s
  have ht := (log_top e.time).const_mul_atTop hd
  refine ⟨Comparison.rankCost (C.lowerBound (D.factor C (2*F)) G) (C.upperBound κ)
    F C.H₀ (C.U (2*F)) D.E M d (C.err+D.G.k) C.loss b₀ (Fintype.card κ),?_⟩
  filter_upwards [r,e.records,e.rates,hg,hb,ht.eventually (eventually_ge_atTop (4*F))]
    with i v a m z h₁ h₂ t h₃
  obtain ⟨R,o⟩ := a
  have hh := Comparison.rank_mgf (X := D.stat i) (r := D.rank i) (o.compare v)
    v.room m z hf h₃ o.columns le_rfl (v.threshold.total v.prescribed) h₂
    (by linarith [v.threshold.time]) h₁
  rw [Frobenius.α,class_lap] at hh
  exact hh

theorem fixed_rank_mgf (g : D.Fixed) (F : ℝ) (hf : 1 ≤ F) :
    ∃ M, ∀ᶠ i in f, ∀ t, l1 t ≤ F →
      |logMoment (D.fields i) (D.stat i) t - D.T i * D.Λ t| ≤ M * D.T i / log (D.T i) :=
  e.rank_mgf s F hf (b₀ := 0) (.of_forall fun i => by rw [g.b_zero,zero_mul])

end Evidence
end Family

end Relative
