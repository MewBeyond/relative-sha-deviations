import Relative.LogEdges

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Stirling

def error (n : ℕ) := log n.factorial - ((n : ℝ)+1/2)*log n + n
def allowance (n : ℕ) := 1/(4*(n : ℝ))

theorem step {n : ℕ} (hn : 0 < n) :
    0 ≤ error n - error (n+1) ∧
    error n - error (n+1) ≤ allowance n - allowance (n+1) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := two_sided hp
  rw [log_div (by positivity) hp.ne'] at h
  unfold error allowance
  rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  push_cast
  constructor <;> linarith

theorem telescope {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    0 ≤ error n - error m ∧ error n - error m ≤ allowance n - allowance m := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have he := step (hn.trans_le hm)
    constructor <;> linarith

theorem bounds {n : ℕ} (hn : 0 < n) : 3/4 ≤ error n ∧ error n ≤ 1 := by
  have ht := telescope (n := 1) (by norm_num) hn
  have he : error 1 = 1 := by simp [error]
  have hu : allowance 1 = 1/4 := by norm_num [allowance]
  have h0 : 0 ≤ allowance n := by unfold allowance; positivity
  constructor <;> linarith

def limit := ⨅ n : ℕ, error (n+1)

theorem bdd : BddBelow (Set.range fun n => error (n+1)) := by
  refine ⟨3/4,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (bounds (Nat.succ_pos n)).1

theorem converges : Tendsto (fun n => error (n+1)) atTop (𝓝 limit) := by
  apply tendsto_atTop_ciInf _ bdd
  exact antitone_nat_of_succ_le fun n => sub_nonneg.mp (step (Nat.succ_pos n)).1

theorem remainder {n : ℕ} (hn : 0 < n) :
    0 ≤ error n - limit ∧ error n - limit ≤ 1/(4*(n : ℝ)) := by
  have lo : limit ≤ error n := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ciInf_le bdd m
  have hi : error n - allowance n ≤ limit := by
    apply le_ciInf
    intro m
    have h0 : 0 ≤ allowance (m+1) := by unfold allowance; positivity
    rcases _root_.le_total n (m+1) with h | h
    · linarith [(telescope hn h).2]
    · have hn0 : 0 ≤ allowance n := by unfold allowance; positivity
      linarith [(telescope (Nat.succ_pos m) h).1]
  exact ⟨sub_nonneg.mpr lo,by change _ ≤ allowance n; linarith⟩

end Stirling

end Relative
