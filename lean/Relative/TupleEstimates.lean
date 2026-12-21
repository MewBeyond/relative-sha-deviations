import Relative.MarkedMeans

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Family

open Cohomology
variable {β Ω Γ κ ι Q : Type} [Group Γ] [Fintype Γ] [Fintype κ] [Fintype ι]
    {D : Family β Ω Γ κ ι Q} {C : Constants} {f : Filter β}
    {S : Smith.Layout β Ω ι κ Q}

def mass (D : Family β Ω Γ κ ι Q) (n : ι → ℕ) (i : β) :=
  avg (D.fields i) (fun w => Orbits.all n (D.sizeAt i w))

def trivialMass (D : Family β Ω Γ κ ι Q) (n : ι → ℕ) (i : β) :=
  avg (D.fields i) (fun w => Orbits.omitted n (D.sizeAt i w))

omit [Group Γ] in
theorem Evidence.torsor_size (e : D.Evidence C f) (hz : ∀ j, D.kind j = .Z) :
    ∀ᶠ i in f, ∀ w ∈ D.fields i, ∀ j, 1 ≤ D.sizeAt i w j ∧
      ∃ E : Descent, E.Laws D.G.l ∧ D.rank i w j = E.r ∧
        D.sizeAt i w j - 1 = (periodCount D.G.l E.V : ℝ) := by
  filter_upwards [e.records] with i a w hw j
  obtain ⟨R,hR⟩ := a
  obtain ⟨E,he,hr,hj⟩ := hR.actual hw j
  rw [hz j] at hr
  change D.stat i w j = (E.Z D.G.l : ℝ) at hr
  haveI := he.finV
  have hx : 0 < (D.G.l:ℝ) := by exact_mod_cast he.prime.pos
  have h₁ : D.sizeAt i w j = (periodCount D.G.l E.V:ℝ) + 1 := by
    rw [sizeAt,hr,mul_comm,exp_nat_mul,Frobenius.L,exp_log hx]
    exact_mod_cast (period_card (V := E.V.grp) he.prime).symm
  rw [h₁]
  exact ⟨le_add_of_nonneg_left (Nat.cast_nonneg _),E,he,hj,by ring⟩

theorem Evidence.monomials (e : D.Evidence C f) (s : D.SmithInputs S f)
    {b₀ : ℝ} (hb : ∀ᶠ i in f, D.b i ≤ b₀ * D.T i)
    (V : ι → Type) [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, MulAction Γ (V j)]
    (rep : Orbits.Representation D.G V) (hc : D.G.cyc ∣ D.G.l-1)
    (J : Finset (ι → ℕ)) :
    ∃ M : ℝ, ∀ᶠ i in f, ∀ n ∈ J,
      |log (D.mass n i) - D.T i * Orbits.index D.G V n| ≤ M * D.T i / log (D.T i) := by
  let F := ∑ n ∈ J, l1 (Orbits.tilt D.G n)
  have hf : 0 ≤ F := sum_nonneg fun _ _ => l1_nn _
  obtain ⟨M,hM⟩ := e.rank_mgf s (1+F) (le_add_of_nonneg_right hf) hb
  refine ⟨M,?_⟩
  filter_upwards [hM] with i h n hn
  have hn' : l1 (Orbits.tilt D.G n) ≤ F := single_le_sum (fun _ _ => l1_nn _) hn
  have hb' := h _ (hn'.trans (le_add_of_nonneg_left zero_le_one))
  rw [Family.Λ, Orbits.orbit_exponent D.G V n rep hc] at hb'
  simpa only [logMoment,moment,Orbits.tuple_exp,mass,Orbits.all,sizeAt] using hb'

end Family

end Relative
