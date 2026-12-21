import Relative.Relations
import Relative.PrimeInputs

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Letters
open Completion
variable {P Q : Type*} {m : Finset Q} {g : Q → ℝ} {R : PrimeModel P}
  {n c T : ℝ}

/-- The tower formula and the local different bound, together with the
possible rational primes missing from the smooth sum. Here g is log norm,
and n is the absolute degree. -/
structure BadSet (R : PrimeModel P) (m : Finset Q) (g : Q → ℝ)
    (n c : ℝ) : Prop where
  nonneg : 0 ≤ R.disc
  different : ∃ (s : Finset Q) (cost wild : Q → ℝ),
    R.disc ≤ n * (c/2) + ∑ i ∈ s, cost i ∧
    (∀ i ∈ s, cost i ≤ n * g i + wild i) ∧
    (∑ i ∈ s, wild i ≤ n * log n) ∧
    (∑ i ∈ s \ m, g i ≤ c/2)
  omitSet : ∃ (r a b : Finset ℕ),
    R.omitted = r ∪ a ∪ b ∧
    (∑ p ∈ r, log (p:ℝ) ≤ R.disc) ∧
    (∑ p ∈ a, log (p:ℝ) ≤ c) ∧
    b.card ≤ m.card ∧ (∀ p ∈ b, ∃ q ∈ m, log (p:ℝ) ≤ g q)

theorem BadSet.discBound (h : BadSet R m g n c)
    (hn : 0 ≤ n) (hc : 0 ≤ c) (hg : ∀ p ∈ m, g p ≤ c * exp T) :
    R.disc ≤ n * (c + c * m.card * exp T + log n) ∧
    (∑ p ∈ R.omitted, log (p:ℝ)) ≤ R.disc + c + c * m.card * exp T := by
  obtain ⟨s,cost,wild,ht,hb,hw,hs⟩ := h.different
  have he : ∑ p ∈ s, g p ≤ c/2 + c * m.card * exp T := by
    have eh : s \ (s ∩ m) = s \ m := by
      ext x
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [← sum_sdiff (inter_subset_left (s₂ := m) (s₁ := s)),eh]
    refine add_le_add hs ?_
    apply (sum_le_sum (fun p hp => hg p (mem_inter.mp hp).2)).trans
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right))
      (by positivity : 0 ≤ c*exp T)).trans_eq (by ring)
  obtain ⟨r,a,b,ho,hr,ha,hc',hp⟩ := h.omitSet
  constructor
  · simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      discriminant s cost wild g hn ht hb hw he
  rw [ho]
  refine low_rationals r a b hr ha (Nat.cast_le.mpr hc') hc ?_
  intro p hp'
  obtain ⟨q,hq,ht⟩ := hp p hp'
  exact ht.trans (hg q hq)

end Letters

end Relative
