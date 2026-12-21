import Relative.Append

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Euler
variable {P : Type*} (s : Finset P) (w g : P → ℝ)

theorem append_lower (t : Finset P) (ht : t ⊆ s) {z C : ℝ} (hz : 4 * log 2 < z)
    (hw : ∀ p, 0 ≤ w p) (hg : ∀ p, 0 ≤ g p)
    (h : ∀ u ∈ Set.Icc (3*z/4) z, C * exp u ≤ ∑ p ∈ shell s g u, w p * g p) :
    C * exp z * tally t (harm w g) g (z / 4) ≤ z * tally s w g z := by
  let Q := box t g (z/4)
  let A (u : Finset P) := shell s g (z - charge g u)
  have hs (u) (hu : u ∈ Q) : charge g u ≤ z/4 := (mem_filter.mp hu).2
  have hz' : 0 < z := by linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  have hi : Set.InjOn (lastSet (P := P)) ↑(Q.sigma A) :=
    last_inj Q A hg (z := z/2) (fun u hu => by linarith [hs u hu])
      (fun u hu _ hp => shell_large hz (hs u hu) hp)

  calc
    _ ≤ ∑ u ∈ Q, ∑ p ∈ A u, (∏ q ∈ u, w q) * (w p * g p) := by
      unfold tally
      rw [mul_sum]
      apply sum_le_sum
      intro u hu
      have hc : 0 ≤ charge g u := sum_nonneg fun q _ => hg q
      have hf := h (z - charge g u) ⟨by linarith [hs u hu],by linarith⟩
      rw [harm_prod,← mul_sum]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (prod_nonneg fun q _ => hw q))
      rw [sub_eq_add_neg,exp_add]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_sigma',tally,mul_sum]
      apply pack _ _ _ _ _ _ hi
      · rintro ⟨u,p⟩ hx
        have hu : u ∈ Q := (mem_sigma.mp hx).1
        have hp : p ∈ A u := (mem_sigma.mp hx).2
        obtain ⟨hn,_,he⟩ := shell_append hz hg (hs u hu) hp
        change _ ≤ z * (∏ q ∈ insert p u, w q)
        rw [prod_insert hn]
        calc
          _ = g p * (w p * ∏ q ∈ u, w q) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right he (mul_nonneg (hw p) (prod_nonneg fun q _ => hw q))
      · exact fun _ _ => mul_nonneg hz'.le (prod_nonneg fun q _ => hw q)
      · rintro ⟨u,p⟩ hx
        have hu : u ∈ Q := (mem_sigma.mp hx).1
        have hp : p ∈ A u := (mem_sigma.mp hx).2
        have hu' : u ⊆ s := (mem_powerset.mp (mem_filter.mp hu).1).trans ht
        exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_shell.mp hp).1 hu'),
          (shell_append hz hg (hs u hu) hp).2.1⟩

theorem lower_box (t : Finset P) (ht : t ⊆ s) {z C : ℝ} (hz : 4 * log 2 < z)
    (hw : ∀ p, 0 ≤ w p) (hg : ∀ p, 0 ≤ g p) (hc : 0 ≤ C)
    (h : ∀ u ∈ Set.Icc (3*z/4) z, C * exp u ≤ ∑ p ∈ shell s g u, w p * g p)
    (hb : 2 * (∑ p ∈ t, harm w g p * g p) ≤ z / 4) :
    C * exp z * exp ((∑ p ∈ t, harm w g p) - ∑ p ∈ t, harm w g p ^ 2) ≤
      2 * (z * tally s w g z) := by
  have hh (p : P) : 0 ≤ harm w g p := mul_nonneg (hw p) (exp_pos _).le
  have hz' : 0 < z / 4 := by linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  have he : mass t (harm w g) ≤ 2 * tally t (harm w g) g (z/4) :=
    retain t _ g hh hg hz' hb
  have hl := (lower t (harm w g) (fun p _ => hh p)).trans he
  refine (mul_le_mul_of_nonneg_left hl (show 0 ≤ C * exp z by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (append_lower s w g t ht hz hw hg h) (by norm_num)

end Euler

end Relative
