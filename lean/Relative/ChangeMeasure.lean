import Relative.Law

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {β Ω ι : Type*} [Fintype ι] {f : Filter β} {H : (ι → ℝ) → ℝ}
  {g : (ι → ℝ) → (ι → ℝ)} {R : (ι → ℝ) → ℝ → Prop}

namespace Trial
variable (P : Trial β Ω ι) {i : β}

def likelihood (i : β) (t : ι → ℝ) (w : Ω) :=
  exp (P.speed i * pair t (P.value i w) - P.logZ i t)

def under (i : β) (t : ι → ℝ) (E : Set (ι → ℝ)) :=
  avg (P.draws i) (fun w => P.likelihood i t w * flag (P.value i w ∈ E))

theorem under_zero (i) (E) : P.under i 0 E = P.prob i E := by
  rcases (P.draws i).eq_empty_or_nonempty with h|h
  · simp [under,avg,prob,freq,h]
  have he : P.logZ i 0 = 0 := by
    simp only [logZ,logMoment,moment,expo,smul_zero,zero_pair,exp_zero,avg_const h,log_one]
  simp only [under,likelihood,he,zero_pair,mul_zero,sub_zero,exp_zero,one_mul]
  rfl

theorem total_likelihood (hp : (P.draws i).Nonempty) (t) :
    avg (P.draws i) (P.likelihood i t) = 1 := by
  unfold likelihood
  simp_rw [sub_eq_neg_add,exp_add,avg_mul]
  rw [P.tilt_Z i t hp,← exp_add,neg_add_cancel,exp_zero]

theorem complement (hp : (P.draws i).Nonempty) (t) (E) :
    P.under i t E + P.under i t Eᶜ = 1 := by
  rw [under,under,← avg_add,← P.total_likelihood hp t]
  congr 1
  funext w
  by_cases hw : P.value i w ∈ E <;> simp [flag,hw]

theorem cover (i) (t) {J : Type*} (V : Finset J)
    {E : Set (ι → ℝ)} (O : J → Set (ι → ℝ)) (he : ∀ x ∈ E, ∃ j ∈ V, x ∈ O j) :
    P.under i t E ≤ ∑ j ∈ V, P.under i t (O j) := by
  unfold under
  rw [← avg_sum]
  refine avg_mono fun w _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  by_cases hw : P.value i w ∈ E
  · obtain ⟨j,hj,hx⟩ := he _ hw
    rw [flag_eq hw,← flag_eq hx]
    exact single_le_sum (f := fun k => flag (P.value i w ∈ O k)) (fun _ _ => flag_nn _) hj
  rw [flag_off hw]
  exact sum_nonneg fun _ _ => flag_nn _

theorem unweight (i) (t) {D : ℝ} {E : Set (ι → ℝ)}
    (hs : 0 ≤ P.speed i) (he : ∀ x ∈ E, pair t x ≤ D) :
    P.under i t E ≤ exp (P.speed i * D - P.logZ i t) * P.prob i E := by
  rw [under,prob,freq,← avg_mul]
  refine avg_mono fun w _ => ?_
  by_cases hx : P.value i w ∈ E
  · rw [flag_eq hx,mul_one,mul_one,likelihood,exp_le_exp]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (he _ hx) hs) _
  rw [flag_off hx,mul_zero,mul_zero]

end Trial

end Relative
