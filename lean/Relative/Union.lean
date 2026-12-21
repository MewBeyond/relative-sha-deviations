import Relative.Averages

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω ι : Type*} {s : Finset Ω} {P Q : Ω → Prop}

theorem freq_nn (s : Finset Ω) (P : Ω → Prop) : 0 ≤ freq s P :=
  avg_nn fun _ _ => flag_nn _

theorem freq_le_one (s : Finset Ω) (P : Ω → Prop) : freq s P ≤ 1 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h,freq_eq]
  exact le_trans (avg_mono (fun w _ => flag_le (P w))) (avg_const h 1).le

theorem freq_mono (h : ∀ w ∈ s, P w → Q w) : freq s P ≤ freq s Q :=
  avg_mono fun w hw => flag_mono (h w hw)

theorem avg_sum (s : Finset Ω) (J : Finset ι) (f : ι → Ω → ℝ) :
    avg s (fun x => ∑ i ∈ J, f i x) = ∑ i ∈ J, avg s (f i) := by
  unfold avg
  rw [sum_comm, sum_div]

theorem freq_union (J : Finset ι) (A : ι → Ω → Prop)
    (h : ∀ x ∈ s, P x → ∃ i ∈ J, A i x) :
    freq s P ≤ ∑ i ∈ J, freq s (A i) := by
  unfold freq
  rw [← avg_sum]
  refine avg_mono fun x hx => ?_
  by_cases hp : P x
  · obtain ⟨i,hi,he⟩ := h x hx hp
    rw [flag_eq hp,← flag_eq he]
    exact single_le_sum (fun j _ => flag_nn (A j x)) hi
  rw [flag_off hp]
  exact sum_nonneg fun _ _ => flag_nn _

theorem freq_packing (J : Finset ι) (A : ι → Ω → Prop)
    (h : ∀ x ∈ s, ∀ i ∈ J, A i x → P x)
    (hu : ∀ x ∈ s, ∀ i ∈ J, ∀ j ∈ J, A i x → A j x → i = j) :
    ∑ i ∈ J, freq s (A i) ≤ freq s P := by
  unfold freq
  rw [← avg_sum]
  refine avg_mono fun x hx => ?_
  by_cases hp : ∃ i ∈ J, A i x
  · obtain ⟨i,hi,he⟩ := hp
    rw [sum_eq_single_of_mem i hi]
    · exact flag_mono (h x hx _ hi)
    intro j hj hne
    exact flag_off (fun h' => hne (hu x hx j hj i hi h' he))
  rw [sum_eq_zero (fun i hi => flag_off (show ¬ A i x from fun h' => hp ⟨i,hi,h'⟩))]
  exact flag_nn _

theorem freq_or (s : Finset Ω) (P Q : Ω → Prop) :
    freq s (fun x => P x ∨ Q x) ≤ freq s P + freq s Q := by
  unfold freq
  rw [← avg_add]
  refine avg_mono fun x _ => ?_
  by_cases h : P x
  · rw [flag_eq h]
    exact (flag_le _).trans (le_add_of_nonneg_right (flag_nn _))
  simp [h,flag]

end Relative
