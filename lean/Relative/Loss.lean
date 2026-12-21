import Relative.PrimeTable
import Relative.Trimming

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ]
    (D : Family β Ω Γ κ ι Q)
    (C : Constants) (i : β)
namespace PrimeTable
variable {D C i} {J d : ℝ} (h : D.PrimeTable C J)
include h

theorem high (a : D.Allowed i) (hd : 1 ≤ d) (hz : d ≤ D.Z i)
    {s : Finset Q} (hs : D.Segment (D.Z i / d) s) :
    (∑ v ∈ D.primes i \ s, D.w v) ≤ (∑ c, D.G.α c) * log d + 2 * Fintype.card κ * J := by
  have hp := zero_lt_one.trans_le hd
  have hz' := (one_le_div hp).mpr hz
  have he := (abs_le.mp (h.sum_error hz' hs)).1
  rw [log_div (hp.trans_le hz).ne' hp.ne'] at he
  have hu := (abs_le.mp (h.sum_error (hd.trans hz) a.segment)).2
  have had : s ⊆ D.primes i := by
    intro v hv
    exact (a.segment v).mpr (((hs v).mp hv).trans (div_le_self (hp.trans_le hz).le hd))
  linarith [sum_sdiff had (f := D.w)]

theorem cut_loss (a : D.Allowed i) (hd : 1 ≤ d) (hz : d ≤ D.Z i)
    {s : Finset Q} (hs : D.Segment (D.Z i / d) s)
    {N : ℕ} (_hn : 0 < N) {V : Finset Q} (hv : D.Segment (1 + log (N:ℝ)) V) :
    (∑ v ∈ D.primes i \ (s.filter fun x => N < D.norm x), D.w v) ≤
      (∑ c, D.G.α c) * log d + 2 * Fintype.card κ * J + ∑ v ∈ V, D.w v := by
  apply le_trans _ (add_le_add (h.high a hd hz hs) le_rfl)
  refine sum_split_le _ _ _ _ ?_ (fun v => (D.weights v).1)
  intro v hv'
  obtain ⟨hw,he⟩ := mem_sdiff.mp hv'
  by_cases hvs : v ∈ s
  · have hh := le_of_not_gt (fun ht => he (mem_filter.mpr ⟨hvs,ht⟩))
    have h₁ : 0 < (D.norm v:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (h.norms v)
    right
    exact (hv v).mpr ((log_le_log h₁ (Nat.cast_le.mpr hh)).trans
      (le_add_of_nonneg_left zero_le_one))
  exact Or.inl (mem_sdiff.mpr ⟨hw,hvs⟩)

theorem regular (M : ℝ) (hm : 0 < M) (a : D.Allowed i)
    (e : d = 1 + 32*M*J) (hz : d ≤ D.Z i)
    {s : Finset Q} (hs : D.Segment (D.Z i / d) s)
    {N : ℕ} (hn : 0 < N) (hN : 4*M^2 * (D.G.k^2 * D.G.base) ≤ N)
    {V : Finset Q} (hv : D.Segment (1 + log (N:ℝ)) V) :
    D.Trim i (s.filter fun x => N < D.norm x) M
      ((∑ c, D.G.α c) * log d + 2 * Fintype.card κ * J + ∑ v ∈ V, D.w v) := by
  have hj := h.nn
  have hd : 1 ≤ d := by rw [e]; exact le_add_of_nonneg_right (by positivity)
  have hd' := zero_lt_one.trans_le hd
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have nn (v) : 0 ≤ D.g v := log_nonneg (by exact_mod_cast le_of_lt (h.norms v))
  have hi := h.cut_loss a hd hz hs hn hv
  refine ⟨(sum_nonneg (fun v _ => (D.weights v).1)).trans hi,fun v _ => nn v,hi,?_,?_⟩
  · have ht := h.degree.tail (s.filter fun x => N < D.norm x) hn (fun v hx => (mem_filter.mp hx).2)
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*M^2)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hn',one_mul]
    exact hN
  have hl := h.logarithmic _ ((one_le_div hd').mpr hz) _ hs
  have he := sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => N < D.norm x) s)
    (f := fun v => D.w v * D.g v) (fun v _ _ => mul_nonneg (D.weights v).1 (nn v))
  refine (mul_le_mul_of_nonneg_left (he.trans hl) (by positivity : 0 ≤ 4*M)).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hd' (by norm_num : (0:ℝ)<8),e]
  linarith [hd.trans hz]

end PrimeTable
end Family

end Relative
