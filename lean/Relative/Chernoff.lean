import Relative.ChangeMeasure
import Relative.DualCover

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {β Ω ι : Type*} [Fintype ι] {f : Filter β} {H : (ι → ℝ) → ℝ}
  {g : (ι → ℝ) → (ι → ℝ)} {R : (ι → ℝ) → ℝ → Prop}

namespace Trial
variable (P : Trial β Ω ι) {i : β}

/-- An exponential half-space test under an arbitrary tilt. -/
theorem markov (hp : (P.draws i).Nonempty) (hs : 0 ≤ P.speed i)
    (t u : ι → ℝ) (D : ℝ) :
    P.under i t {x | D < pair u x} ≤
      exp (P.logZ i (t+u) - P.logZ i t - P.speed i * D) := by
  rw [show P.logZ i (t+u) - P.logZ i t - P.speed i * D =
    (-P.logZ i t - P.speed i * D) + P.logZ i (t+u) by ring,
    exp_add,← P.tilt_Z i (t+u) hp,← avg_mul,under]
  refine avg_mono fun w _ => ?_
  by_cases hw : D < pair u (P.value i w)
  · rw [flag_eq (show P.value i w ∈ {x | D < pair u x} from hw),mul_one,likelihood,
      ← exp_add,exp_le_exp,pair_add_left]
    linarith only [mul_le_mul_of_nonneg_left hw.le hs]
  rw [flag_off (show P.value i w ∉ {x | D < pair u x} from hw),mul_zero]
  positivity

variable {P}
namespace Limits
variable (h : P.Limits f H)
include h

theorem log_change (t u : ι → ℝ) :
    Tendsto (fun i => (P.logZ i (t+u) - P.logZ i t)/P.speed i)
      f (𝓝 (translate H t u)) := by
  simp_rw [sub_div]
  exact (h.limit (t+u)).sub (h.limit t)

theorem half_space (t u : ι → ℝ) {L A : ℝ} (ha : A < L) :
    ∀ᶠ i in f, P.under i t {x | L + translate H t u < pair u x} ≤ exp (-P.speed i * A) := by
  have ht := (h.log_change t u).eventually_le_const
    (show translate H t u < L + translate H t u - A by linarith)
  filter_upwards [h.populated,h.speed.eventually (eventually_gt_atTop 0),ht] with i hp hs he
  refine (P.markov hp hs.le t u _).trans (exp_le_exp.mpr ?_)
  rw [div_le_iff₀ hs] at he
  linarith

theorem union_bound (t : ι → ℝ) {E : Set (ι → ℝ)} {L A : ℝ} (ha : A < L)
    {Q : Finset (ι → ℝ)}
    (he : ∀ x ∈ E, ∃ u ∈ Q, L < pair u x - translate H t u) :
    ∀ᶠ i in f, P.under i t E ≤ exp (-P.speed i * A) := by
  obtain ⟨J,hj,hj'⟩ := exists_between ha
  have hq := (eventually_all_finset Q).mpr (fun u _ => h.half_space t u hj')
  filter_upwards [hq,beat_constant h.speed hj Q.card] with i hi hb
  apply (P.cover i t Q (fun u => {x | L + translate H t u < pair u x})
    (fun x hx => by
      obtain ⟨u,hu,hh⟩ := he x hx
      exact ⟨u,hu,lt_sub_iff_add_lt.mp hh⟩)).trans
  apply (sum_le_sum hi).trans
  rwa [sum_const,nsmul_eq_mul]

end Limits
end Trial

end Relative
