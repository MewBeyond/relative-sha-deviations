import Relative.Orbits

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Orbits

theorem tuple_exp {Γ κ ι : Type} [Fintype ι] (G : Frobenius Γ κ ι)
    (n : ι → ℕ) (x : ι → ℝ) :
    expo x (tilt G n) = ∏ j, exp (G.L * x j) ^ n j := by
  simp only [expo,pair,exp_sum,tilt,mul_assoc,exp_nat_mul]

end Orbits

open Cohomology

namespace Family

variable {β Ω Γ κ ι Q : Type} [Group Γ] [Fintype Γ] [Fintype κ] [Fintype ι]
    {D : Family β Ω Γ κ ι Q} {C : Constants} {f : Filter β}
    {S : Smith.Layout β Ω ι κ Q}

def sizeAt (D : Family β Ω Γ κ ι Q) (i : β) (w : Ω) (j : ι) :=
  exp (D.G.L * D.stat i w j)

/-- For nonnegative integer mixed moments, the exponent of log X is an
orbit count times an integer cyclotomic factor. No independence of the
representations is imposed. -/
theorem Evidence.orbit_moments (e : D.Evidence C f) (s : D.SmithInputs S f)
    (g : D.Fixed)
    (V : ι → Type) [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, MulAction Γ (V j)]
    (rep : Orbits.Representation D.G V) (hc : D.G.cyc ∣ D.G.l-1)
    (n : ι → ℕ) :
    ∃ M N : ℝ, ∀ᶠ i in f,
      let a := Orbits.index D.G V n
      (∀ w ∈ D.fields i, ∀ j,
        ∃ E : Descent, E.Laws D.G.l ∧ D.rank i w j = E.r ∧
          (D.kind j = .Z → D.sizeAt i w j = (periodCount D.G.l E.V : ℝ) + 1) ∧
          (D.kind j = .Y →
            ∃ (P : E.Isogeny) (K : P.Kummer D.G.l), P.Laws D.G.l K ∧
              D.sizeAt i w j =
                (Nat.card P.over : ℝ) / (Nat.card P.A * (Nat.card P.B : ℝ)))) ∧
      |log (avg (D.fields i) (fun w => ∏ j, (D.sizeAt i w j *
        exp (D.G.L * D.rank i w j)) ^ n j)) - D.T i * (a:ℝ)| ≤ M ∧
      |log (avg (D.fields i) (fun w => ∏ j, D.sizeAt i w j ^ n j)) -
        D.T i * (a:ℝ)| ≤ N * D.T i / log (D.T i) := by
  let t := Orbits.tilt D.G n
  have hΛ : D.Λ t = (Orbits.index D.G V n:ℝ) :=
    Orbits.orbit_exponent D.G V n rep hc
  obtain ⟨M,hM⟩ := e.fixed_mgf g (1+l1 t) (le_add_of_nonneg_right (l1_nn _))
  obtain ⟨N,hN⟩ := e.fixed_rank_mgf s g (1+l1 t) (le_add_of_nonneg_right (l1_nn _))
  have ht : l1 t ≤ 1+l1 t := le_add_of_nonneg_left zero_le_one
  refine ⟨M,N,?_⟩
  filter_upwards [e.records,hM,hN] with i data A B
  obtain ⟨R,hR⟩ := data
  refine ⟨fun w hw j => ?_,?_,?_⟩
  · obtain ⟨E,he,hr,hj⟩ := hR.actual hw j
    refine ⟨E,he,hj,?_,?_⟩
    · intro hz
      rw [hz] at hr
      change D.stat i w j = (E.Z D.G.l:ℝ) at hr
      haveI := he.finV
      have hx : 0 < (D.G.l:ℝ) := by exact_mod_cast he.prime.pos
      rw [sizeAt,hr,mul_comm,exp_nat_mul,Frobenius.L,exp_log hx]
      exact_mod_cast (period_card (V := E.V.grp) he.prime).symm
    intro hy
    rw [hy,Reading] at hr
    obtain ⟨P,K,hp,hu⟩ := hr
    refine ⟨P,K,hp,?_⟩
    rw [sizeAt,hu]
    exact Descent.Isogeny.unlog he hp
  · have ha := A t ht
    rw [hΛ] at ha
    simpa only [t,logMoment,moment,Orbits.tuple_exp,sizeAt,plus,Pi.add_apply,
      mul_add,exp_add] using ha
  have hb := B t ht
  rw [hΛ] at hb
  simpa only [t,logMoment,moment,Orbits.tuple_exp,sizeAt] using hb

end Family

end Relative
