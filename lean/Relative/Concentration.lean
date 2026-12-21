import Relative.Chernoff

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {β Ω ι : Type*} [Fintype ι] {f : Filter β} {H : (ι → ℝ) → ℝ}
  {g : (ι → ℝ) → (ι → ℝ)} {R : (ι → ℝ) → ℝ → Prop}

namespace Trial.Limits
variable {P : Trial β Ω ι} (h : P.Limits f H) (s : Smooth H g)
include h s

theorem upper {E : Set (ι → ℝ)} (he : IsClosed E)
    {L A : ℝ} (hl : A < L) (hx : ∀ x ∈ E, ¬ Dual H x L) :
    ∀ᶠ i in f, P.prob i E ≤ exp (-P.speed i * A) := by
  obtain ⟨D,hd,Q,hq⟩ := finite_gap he hx
  have h0 : translate H 0 = H := by funext u; simp [translate,s.zero]
  rw [← h0] at hq
  simpa only [under_zero] using h.union_bound 0 (hl.trans hd) hq

theorem concentrate {O : Set (ι → ℝ)} (ho : IsOpen O)
    {t : ι → ℝ} (ht : g t ∈ O) :
    ∀ᶠ i in f, 1/2 ≤ P.under i t O := by
  have hd : ∀ x ∈ Oᶜ, ¬ Dual (translate H t) x 0 :=
    fun _ hx he => hx (by rw [s.unique he]; exact ht)
  obtain ⟨D,hD,Q,hq⟩ := finite_gap ho.isClosed_compl hd
  obtain ⟨A,ha,hA⟩ := exists_between hD
  have h1 := h.union_bound t hA hq
  filter_upwards [h1,h.populated,beat_constant h.speed ha 2] with i hi hp he
  rw [mul_zero,exp_zero] at he
  linarith [P.complement hp t O]

omit s in
theorem untilt {E : Set (ι → ℝ)} {t : ι → ℝ} {L A : ℝ} (ha : L < A)
    (he : ∀ x ∈ E, pair t x ≤ H t + L) (hm : ∀ᶠ i in f, 1/2 ≤ P.under i t E) :
    ∀ᶠ i in f, exp (-P.speed i * A) ≤ P.prob i E := by
  obtain ⟨J,hj,hj'⟩ := exists_between ha
  have hl := (h.limit t).eventually_const_le (show H t + L - J < H t by linarith)
  filter_upwards [h.speed.eventually (eventually_gt_atTop 0),hm,hl,
    beat_constant h.speed hj' 2] with i hs hu hz hb
  rw [logScale,le_div_iff₀ hs] at hz
  have hc : exp (P.speed i * (H t + L) - P.logZ i t) ≤ exp (P.speed i * J) :=
    exp_le_exp.mpr (by linarith)
  have he' := hu.trans ((P.unweight i t hs.le he).trans
    (mul_le_mul_of_nonneg_right hc (freq_nn _ _)))
  rw [← div_le_iff₀' (exp_pos _)] at he'
  rw [neg_mul (P.speed i) J,exp_neg] at hb
  rw [div_right_comm,one_div] at he'
  exact le_trans (by linarith) he'

end Trial.Limits

end Relative
