import Relative.Bumps

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Completion

/-- A common list for excluded degree-one primes. -/
theorem low_rationals (ramified fixed moving : Finset ℕ) {D A b T : ℝ}
    (hD : ∑ p ∈ ramified, log (p : ℝ) ≤ D)
    (hF : ∑ p ∈ fixed, log (p : ℝ) ≤ A)
    (hn : (moving.card : ℝ) ≤ b) (hA : 0 ≤ A)
    (hM : ∀ p ∈ moving, log (p : ℝ) ≤ A * exp T) :
    (∑ p ∈ ramified ∪ fixed ∪ moving, log (p : ℝ)) ≤ D + A + A * b * exp T := by
  have h0 (p : ℕ) : 0 ≤ log (p : ℝ) := by
    by_cases hp : p = 0
    · simp [hp]
    exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)
  have h1 := sum_split_le (ramified ∪ fixed) ramified fixed (fun p => log (p : ℝ))
    (fun _ h => mem_union.mp h) h0
  have h2 := sum_split_le (ramified ∪ fixed ∪ moving) (ramified ∪ fixed) moving
    (fun p => log (p : ℝ)) (fun _ h => mem_union.mp h) h0
  have hh : ∑ p ∈ moving, log (p : ℝ) ≤ A * b * exp T := by
    apply (sum_le_sum hM).trans
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hn (mul_nonneg hA (exp_pos _).le)).trans_eq (by ring)
  linarith

variable {P : Type*} (q : P → ℕ) (g : P → ℝ)

def atMost (u : Finset P) (C : ℝ) :=
  ∀ m : ℕ, (#{p ∈ u | q p = m} : ℝ) ≤ C

theorem atMost.sub {q : P → ℕ} {u v : Finset P} {C : ℝ} (h : atMost q v C)
    (e : u ⊆ v) : atMost q u C := by
  intro m
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ e))) (h m)

/-- Standard rational-prime and residue-degree data for an error set. -/
structure Gap (u : Finset P) (low : Finset ℕ) (a C : ℝ) : Prop where
  fibres : atMost q u C
  bound : ∀ p ∈ u, g p ≤ a
  primes : ∀ p ∈ u, 1 ≤ q p
  kind : ∀ p ∈ u, (q p : ℝ)^2 ≤ exp (g p) ∨ (q p ∈ low ∧ g p = log (q p : ℝ))

variable {q g} {u : Finset P} {low : Finset ℕ} {a C : ℝ}

theorem Gap.weight (h : Gap q g u low a C) (ha : 0 ≤ a) (hc : 0 ≤ C)
    (hg : ∀ p, 0 ≤ g p) :
    ∑ p ∈ u, g p ≤ C * (a * exp (a/2) + ∑ p ∈ low, log (p : ℝ)) := by
  let big := u.filter fun p => (q p : ℝ)^2 ≤ exp (g p)
  let rare := u.filter fun p => q p ∈ low ∧ g p = log (q p : ℝ)
  have hs : ∑ p ∈ u, g p ≤ ∑ p ∈ big, g p + ∑ p ∈ rare, g p := by
    apply sum_split_le _ _ _ _ _ hg
    intro p hp
    exact (h.kind p hp).imp (fun e => mem_filter.mpr ⟨hp,e⟩) (fun e => mem_filter.mpr ⟨hp,e⟩)
  have hb : ∑ p ∈ big, g p ≤ C * (a * exp (a/2)) := by
    let T := Icc 1 ⌊exp (a/2)⌋₊
    have he (p : P) (hp : p ∈ big) : q p ∈ T := by
      obtain ⟨hu,hq⟩ := mem_filter.mp hp
      apply mem_Icc.mpr
      refine ⟨h.primes p hu, Nat.le_floor ?_⟩
      have hx : exp a = exp (a/2)^2 := by rw [sq, ← exp_add, add_halves]
      have hn := hq.trans (exp_le_exp.mpr (h.bound p hu))
      rw [hx] at hn
      nlinarith only [hn,exp_pos (a/2)]
    have hf : atMost q big C := h.fibres.sub (show big ⊆ u from filter_subset _ _)
    apply (bounded_lifts big T q (K := C)
      (fun m _ => by convert hf m using 4) g (fun _ => a)
      (fun _ _ => ha) he (fun p hp => h.bound p (mem_filter.mp hp).1)).trans
    have ht : #T = ⌊exp (a/2)⌋₊ := by simp [T,Nat.card_Icc]
    rw [sum_const,nsmul_eq_mul,ht,mul_comm _ a]
    gcongr
    exact Nat.floor_le (exp_pos _).le
  have hr : ∑ p ∈ rare, g p ≤ C * ∑ p ∈ low, log (p : ℝ) := by
    have hf : atMost q rare C := h.fibres.sub (show rare ⊆ u from filter_subset _ _)
    refine bounded_lifts rare low q (fun m _ => by convert hf m using 4) g
      (fun m => log (m : ℝ)) ?_ (fun _ hp => (mem_filter.mp hp).2.1)
        (fun _ hp => (mem_filter.mp hp).2.2.le)
    intro m _
    by_cases hm : m = 0
    · simp [hm]
    exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
  rw [mul_add]
  exact hs.trans (add_le_add hb hr)

end Completion

end Relative
