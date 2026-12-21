import Relative.Supply

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Completion
variable {P : Type*} (s : Finset P) (g : P → ℝ) (y : ℝ)

def band (a : ℝ) := s.filter (fun p => y < g p ∧ g p ≤ a)

theorem step (hg : ∀ p, 0 ≤ g p) (a : ℝ) :
    ∑ p ∈ band s g y a, g p ≤ (∑ p ∈ band s g y (a - log 2), g p) + rough s g a := by
  apply sum_split_le _ _ _ _ _ hg
  intro p hp
  obtain ⟨hu,hl,hr⟩ := mem_filter.mp hp
  rcases le_or_gt (g p) (a - log 2) with he | he
  · exact Or.inl (mem_filter.mpr ⟨hu,hl,he⟩)
  · exact Or.inr (mem_shell.mpr ⟨hu,he,hr⟩)

theorem dyadic (hg : ∀ p, 0 ≤ g p) {z C : ℝ}
    (hz : y + log 2 ≤ z) (hc : 0 ≤ C)
    (h : ∀ u ∈ Set.Icc (y + log 2) z, rough s g u ≤ C * exp u)
    (a : ℝ) (ha : a ≤ z) :
    ∑ p ∈ band s g y a, g p ≤ 2 * C * exp a := by
  have h0 := log_pos (by norm_num : (1:ℝ) < 2)
  have base (a : ℝ) (h1 : a ≤ y + log 2) :
      ∑ p ∈ band s g y a, g p ≤ 2 * C * exp a := by
    by_cases h2 : a ≤ y
    · have he : band s g y a = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨_,hl,hr⟩ := mem_filter.mp hp
        linarith
      rw [he,sum_empty]
      positivity
    have he : band s g y a ⊆ shell s g (y + log 2) := by
      intro p hp
      obtain ⟨hs,hl,hr⟩ := mem_filter.mp hp
      exact mem_shell.mpr ⟨hs,by linarith,hr.trans h1⟩
    apply (sum_le_sum_of_subset_of_nonneg he (fun p _ _ => hg p)).trans
    apply (h _ ⟨le_rfl,hz⟩).trans
    rw [exp_add,exp_log (by norm_num : (0:ℝ) < 2)]
    have ht := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_of_not_ge h2)) hc
    linarith
  obtain ⟨n,hn⟩ := exists_nat_ge ((a - y) / log 2)
  have hi := (div_le_iff₀ h0).mp hn
  clear hn
  induction n generalizing a with
  | zero =>
    apply base
    push_cast at hi
    linarith
  | succ n ih =>
    rcases le_or_gt a (y + log 2) with h1 | h1
    · exact base a h1
    push_cast at hi
    have hu := ih (a-log 2) (by linarith) (by linarith)
    rw [exp_sub,exp_log (by norm_num : (0:ℝ) < 2)] at hu
    refine (step s g y hg a).trans ?_
    linarith [h a ⟨h1.le,ha⟩]

end Completion

end Relative
