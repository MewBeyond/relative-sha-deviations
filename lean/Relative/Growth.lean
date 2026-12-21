import Relative.CompletionSet

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Letters
variable {P Q κ F : Type*} [AddCommGroup F] (A : Letters P Q κ F)

variable {A} {y z Z L U B : ℝ}

theorem last_number (t : F) (h : A.Shells y z B L U)
    (hz : 4 * log 2 < z) (hZ : 0 < Z) (hz' : z ≤ Z)
    (hy : y + log 2 ≤ 3*z/4) (s : Finset P) (hs : charge A.g s ≤ z/4) :
    L * star B Z z * A.pool.weight s ≤ ((A.last t z s).card : ℝ) := by
  have hn : 0 ≤ charge A.g s := sum_nonneg fun p _ => A.nn p
  have hh := (h (t - A.sumVal s) (z - charge A.g s)
    ⟨by linarith,by linarith⟩).1
  have hu : (∑ p ∈ A.last t z s, A.g p) ≤ (A.last t z s).card * Z := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ hp => (shell_append hz A.nn hs hp).2.2.trans hz'
  apply le_of_mul_le_mul_right _ hZ
  apply le_trans _ (hh.trans hu)
  rw [mul_right_comm _ _ Z,mul_assoc _ _ Z,star_mul hZ,weight_exp,sub_eq_add_neg,exp_add]
  exact le_of_eq (by ring)

theorem growth_harmonic (t : F) (V : Finset P) (n : κ → ℕ) (h : A.Shells y z B L U)
    (hz : 4 * log 2 < z) (hZ : 0 < Z) (hz' : z ≤ Z)
    (hy : y + log 2 ≤ 3*z/4) :
    L * star B Z z * ∑ s ∈ A.seeds V z n, A.pool.weight s ≤
      ((A.grown t V z n).card : ℝ) := by
  have ht (u) (hu : u ∈ A.seeds V z n) : charge A.g u ≤ z/4 := (mem_filter.mp hu).2
  have hj := last_inj (A.seeds V z n) (A.last t z) A.nn (z := z/2)
    (fun u hu => by linarith [ht u hu,log_pos (show (1:ℝ)<2 by norm_num)])
    (fun u hu _ hp => shell_large hz (ht u hu) hp)
  rw [grown,card_image_of_injOn hj,card_sigma,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun u hu => last_number t h hz hZ hz' hy u (ht u hu)

variable [Fintype κ]

/-- Cutoff choices involve only the small-prime harmonic sums. -/
structure Reserve (A : Letters P Q κ F) (V : Finset P) (z α D G : ℝ) : Prop where
  sub : V ⊆ A.all
  pos : 0 < α
  loss : 0 ≤ G
  lower : ∀ c, α ≤ (A.pool.only V).rates c
  upper : ∀ c, A.pool.rates c ≤ (A.pool.only V).rates c + G
  collisions : 4 * D^2 * (A.pool.only V).scatter ≤ 1
  budget : 4 * D * (∑ p ∈ V, exp (-A.g p) * A.g p) ≤ z/4

theorem growth_lower {α D G : ℝ} {V : Finset P} (t : F) (n : κ → ℕ)
    (h : A.Shells y z B L U)
    (hz : 4 * log 2 < z) (hZ : 0 < Z) (hz' : z ≤ Z)
    (hy : y + log 2 ≤ 3*z/4) (hl : 0 ≤ L)
    (r : A.Reserve V z α D G) (hn : (total n : ℝ) ≤ D * α) :
    L * star B Z z * coeff A.pool.rates n ≤
      2 * exp (D*G) * ((A.grown t V z n).card : ℝ) := by
  have h0 : 0 < z/4 := by linarith [log_pos (show (1:ℝ)<2 by norm_num)]
  have hh : coeff A.pool.rates n ≤ (2 * exp (D*G)) * ∑ s ∈ A.seeds V z n, A.pool.weight s :=
    (A.pool.only V).lower_harmonic A.pool.rates_nn r.pos r.lower r.loss r.upper n hn
      A.nn h0 r.collisions r.budget
  apply (mul_le_mul_of_nonneg_left hh (mul_nonneg hl (star_pos hZ _ _).le)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (growth_harmonic t V n h hz hZ hz' hy) (by positivity)

end Letters

end Relative
