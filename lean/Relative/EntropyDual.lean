import Relative.Dual
import Relative.PoissonEntropy

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Entropic
variable {κ : Type*} [Fintype κ] {a x ε : ℝ}

theorem scalar (ha : 0 < a) (hx : 0 ≤ x) (t : ℝ) :
    t*x - a*(exp t-1) ≤ entropy a x := by
  rcases hx.eq_or_lt with he|he
  · rw [← he,entropy_zero,mul_zero]
    linarith [mul_pos ha (exp_pos t)]
  have h := entropy_nn (mul_pos ha (exp_pos t)) he.le
  rw [entropy,log_div he.ne' (mul_pos ha (exp_pos t)).ne',
    log_mul ha.ne' (exp_pos _).ne',log_exp] at h
  rw [entropy,log_div he.ne' ha.ne']
  linarith

theorem sharp (ha : 0 < a) (t) :
    entropy a (a*exp t) = t*(a*exp t) - a*(exp t-1) := by
  rw [entropy,mul_div_cancel_left₀ _ ha.ne',log_exp]
  ring

/-- A finite test also approximates the face x = 0. -/
theorem test_at (ha : 0 < a) (hx : 0 ≤ x) (he : 0 < ε) :
    ∃ t, entropy a x ≤ t*x - a*(exp t-1) + ε := by
  rcases hx.eq_or_lt with h|h
  · refine ⟨log (ε/a),?_⟩
    rw [← h,exp_log (div_pos he ha),entropy_zero,mul_zero,mul_sub,mul_div_cancel₀ _ ha.ne']
    linarith
  refine ⟨log (x/a),?_⟩
  rw [entropy,exp_log (div_pos h ha),mul_sub,mul_div_cancel₀ _ ha.ne']
  linarith

def raw (α v : κ → ℝ) := ∑ i, α i * (exp (v i)-1)
def score (α u : κ → ℝ) := ∑ i, entropy (α i) (u i)

variable {α u : κ → ℝ} {L : ℝ}

theorem sublevel (ha : ∀ i, 0 < α i) (hu : ∀ i, 0 ≤ u i) :
    Dual (raw α) u L ↔ score α u ≤ L := by
  constructor
  · intro h
    by_contra! he
    let δ := (score α u-L)/(Fintype.card κ + 1)
    have hd : 0 < δ := div_pos (sub_pos.mpr he) (by positivity)
    choose v hv using (fun i => test_at (ha i) (hu i) hd)
    have hs := sum_le_sum (s := univ) fun i _ => hv i
    rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
    have hh : δ*(Fintype.card κ + 1) = score α u-L := div_mul_cancel₀ _ (by positivity)
    have hp := h v
    unfold pair raw at hp
    unfold score at hh
    linarith
  intro h v
  rw [pair,raw,← sum_sub_distrib]
  exact (sum_le_sum fun i _ => scalar (ha i) (hu i) (v i)).trans h

theorem compact (ha : ∀ i, 0 < α i) (L : ℝ) :
    IsCompact {u | (∀ i, 0 ≤ u i) ∧ score α u ≤ L} := by
  have he : {u | (∀ i, 0 ≤ u i) ∧ score α u ≤ L} =
      {u | Dual (raw α) u L} ∩ {u : κ → ℝ | ∀ i, 0 ≤ u i} := by
    ext u
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff]
    exact ⟨fun h => ⟨(sublevel ha h.1).mpr h.2,h.1⟩,fun h => ⟨h.2,(sublevel ha h.2).mp h.1⟩⟩
  rw [he]
  refine (dual_compact _ _).inter_right ?_
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

end Entropic

end Relative
