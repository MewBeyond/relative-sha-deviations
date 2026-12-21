import Relative.Torsors
import Relative.QuadraticTheorem

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

open Cohomology

namespace Cohomology.Descent.Isogeny
variable {E : Descent} {P : E.Isogeny} {l : ℕ} {K : P.Kummer l}

theorem unlog (h : E.Laws l) (p : P.Laws l K) :
    exp (log (l : ℝ) * P.Y l) =
      (Nat.card P.over : ℝ) / (Nat.card P.A * (Nat.card P.B : ℝ)) := by
  haveI := p.finiteOver
  haveI := p.finiteA
  haveI := p.finiteB
  have hl : 0 < log (l:ℝ) := log_pos (by exact_mod_cast h.prime.one_lt)
  rw [Y,mul_div_cancel₀ _ hl.ne',exp_log]
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos)
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos))

end Cohomology.Descent.Isogeny

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    (D : Family β Ω Γ κ ι Q)

def orderQuotient (j : ι) (i : β) (w : Ω) := exp (D.G.L * D.stat i w j)

variable {D} {C : Constants} {R : Book Ω κ Q} {i : β} {j : ι} {w : Ω}

theorem Archive.quotient (a : D.Archive C i R) (hw : w ∈ D.fields i) (hj : D.kind j = .Y) :
    ∃ (E : Descent) (P : E.Isogeny) (K : P.Kummer D.G.l),
      E.Laws D.G.l ∧ P.Laws D.G.l K ∧ D.stat i w j = P.Y D.G.l ∧
      D.orderQuotient j i w =
        (Nat.card P.over : ℝ) / (Nat.card P.A * (Nat.card P.B : ℝ)) := by
  obtain ⟨E,hv,hr,_⟩ := a.actual hw j
  rw [hj,Reading] at hr
  obtain ⟨P,K,hp,hy⟩ := hr
  exact ⟨E,P,K,hv,hp,hy,by rw [orderQuotient,hy]; exact Descent.Isogeny.unlog hv hp⟩

end Family

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ] [Fintype ι]
    {D : Family β Ω Γ κ ι Q} {C : Constants} {f : Filter β}
    {i : β} {F G : ℝ}
    {S : Smith.Layout β Ω ι κ Q} {h : β → ℝ}

namespace Evidence
variable (e : D.Evidence C f) (s : D.SmithInputs S f)
include e s

theorem rank_limit (g : D.Fixed) (t : ι → ℝ) :
    Tendsto (fun i => logMoment (D.fields i) (D.stat i) t / D.T i) f (𝓝 (D.Λ t)) := by
  obtain ⟨M,hM⟩ := e.fixed_rank_mgf s g (1+l1 t) (le_add_of_nonneg_right (l1_nn _))
  apply divide_error (b := fun i => M * D.T i / log (D.T i)) e.time
  · apply (tendsto_const_nhds (x := M) |>.div_atTop (log_top e.time)).congr'
    filter_upwards [e.time.eventually_gt_atTop 0] with i ht
    rw [div_right_comm,mul_div_cancel_right₀ _ ht.ne']
  filter_upwards [hM] with i hi
  exact hi t (le_add_of_nonneg_left zero_le_one)

end Evidence
end Family

end Relative
