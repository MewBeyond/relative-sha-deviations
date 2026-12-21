import Relative.FibreUpper

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Pool
variable {P Q κ : Type*} (A : Pool P Q κ)

def blocked (p : P) : ℝ := ∑ q ∈ A.all with A.base p = A.base q, A.w q
def scatter : ℝ := ∑ p ∈ A.all, A.w p * A.blocked p

theorem blocked_nn (p : P) : 0 ≤ A.blocked p := sum_nonneg fun q _ => A.nn q

theorem scatter_nn : 0 ≤ A.scatter := sum_nonneg fun p _ => mul_nonneg (A.nn p) (A.blocked_nn p)

theorem loss (s : Finset P) (c : κ) :
    A.rates c ≤ (∑ p ∈ A.next s c, A.w p) + ∑ q ∈ s, A.blocked q := by
  have hn : A.next s c = (A.batch c).filter (A.fresh s) := by
    ext p
    simp only [mem_filter,mem_next,mem_batch,mem_avail,and_assoc,and_left_comm,and_comm]
  let f (q p : P) := if A.base q = A.base p then A.w p else 0
  have hf (q p : P) : 0 ≤ f q p := by unfold f; split; exact A.nn p; exact le_rfl
  have e (q : P) : A.blocked q = ∑ p ∈ A.all, f q p := sum_filter _ _
  rw [hn,sum_filter]
  simp_rw [e]
  conv_rhs => rhs; rw [sum_comm]
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
    (show A.batch c ⊆ A.all from filter_subset _ _) (fun p _ _ => sum_nonneg fun q _ => hf q p)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  by_cases hp : A.fresh s p
  · rw [if_pos hp]
    exact le_add_of_nonneg_right (sum_nonneg fun q _ => hf q p)
  · rw [if_neg hp,zero_add]
    obtain ⟨q,hq,he⟩ := not_not.mp hp
    have hs := single_le_sum (s := s) (f := fun x => f x p) (fun x _ => hf x p) hq
    exact (show A.w p = f q p by simp [f,he]).le.trans hs

theorem shortfall (n : κ → ℕ) (c : κ) :
    A.rates c * A.mass n ≤ ((n c : ℝ) + 1) * A.mass (bump c n) +
      ∑ s ∈ A.fibre n, A.weight s * ∑ p ∈ s, A.blocked p := by
  rw [mass_bump, mass,mul_comm,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (A.loss s c) (A.weight_nn s)

variable [Fintype κ]

theorem collision_bound (n : κ → ℕ) {α : ℝ} (hp : 0 < α) (ha : ∀ c, α ≤ A.rates c) :
    α^2 * coeff A.rates n ≤ α^2 * A.mass n + (total n : ℝ)^2 * coeff A.rates n * A.scatter := by
  induction n using counts_induction with
  | base => simp [total]
  | step n c ih =>
    let N := (total n : ℝ)
    let M := coeff A.rates n
    let R := A.rates c
    let k := (n c : ℝ) + 1
    let E := ∑ s ∈ A.fibre n, A.weight s * ∑ p ∈ s, A.blocked p
    have h0 : 0 ≤ R := A.rates_nn c
    have hM : 0 ≤ M := A.coeff_nn n
    have hN : 0 ≤ N := by unfold N; positivity
    have he : α * E ≤ N * M * A.scatter := A.budget n A.blocked_nn ha
    have hL : α^2 * E ≤ (2*N+1) * R * M * A.scatter := by
      calc
        _ = α * (α * E) := by ring
        _ ≤ α * (N * M * A.scatter) := mul_le_mul_of_nonneg_left he hp.le
        _ = N * α * M * A.scatter := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (ha c) hp.le
            (by linarith)) hM) A.scatter_nn
    have hm : R * A.mass n ≤ k * A.mass (bump c n) + E := A.shortfall n c
    have hi : α^2 * M ≤ α^2 * A.mass n + N^2 * M * A.scatter := ih
    have hc : k * coeff A.rates (bump c n) = R * M := coeff_bump _ _ _
    rw [total_bump,Nat.cast_add,Nat.cast_one]
    apply le_of_mul_le_mul_left _ (by unfold k; positivity : 0 < k)
    change k * (α^2 * _) ≤ k * (α^2 * _ + (N+1)^2 * _ * A.scatter)
    rw [mul_left_comm k, hc, mul_add, mul_left_comm k, ← mul_assoc k,
      mul_left_comm k ((N+1)^2), hc]
    linear_combination R * hi + α^2 * hm + hL

end Pool

end Relative
