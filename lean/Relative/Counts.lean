import Relative.Base

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ : Type*}

/-- Add a single mark of the indicated colour. -/
def bump (c : κ) (n : κ → ℕ) : κ → ℕ := fun i => n i + if i = c then 1 else 0

@[simp] theorem bump_self (c : κ) (n : κ → ℕ) : bump c n c = n c + 1 :=
  by simp [bump]

theorem bump_inj (c : κ) : Function.Injective (bump c) := by
  intro x y h
  exact funext fun i => Nat.add_right_cancel (congrFun h i)

theorem unbump {c : κ} {n : κ → ℕ} (h : 0 < n c) : ∃ m, n = bump c m := by
  refine ⟨fun i => n i - if i = c then 1 else 0,funext fun i => ?_⟩
  by_cases he : i = c
  · subst i
    simp only [bump,if_true]
    omega
  · simp [bump,he]

variable [Fintype κ]

def total (n : κ → ℕ) : ℕ := ∑ c, n c

@[simp] theorem total_bump (c : κ) (n : κ → ℕ) : total (bump c n) = total n + 1 :=
  by simp [bump,total,sum_add_distrib]

theorem le_total (n : κ → ℕ) (c : κ) : n c ≤ total n :=
  single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ c)

/-- Induction simultaneously in all coordinates. -/
theorem counts_induction {p : (κ → ℕ) → Prop} (base : p 0)
    (step : ∀ n c, p n → p (bump c n)) (n) : p n := by
  suffices ∀ k, ∀ m : κ → ℕ, total m = k → p m from this (total n) n rfl
  intro k
  induction k with
  | zero =>
    intro m hm
    have h : m = 0 := funext fun c => Nat.eq_zero_of_le_zero ((le_total m c).trans hm.le)
    exact h.symm ▸ base
  | succ k ih =>
    intro m hm
    have hc : ∃ c, 0 < m c := by
      by_contra! h
      have e : m = 0 := funext fun c => Nat.eq_zero_of_le_zero (h c)
      simp [total,e] at hm
    obtain ⟨c,hc⟩ := hc
    obtain ⟨u,rfl⟩ := unbump hc
    rw [total_bump] at hm
    exact step u c (ih u (Nat.succ.inj hm))

/-- Unnormalised Poisson weight. -/
def coeff (a : κ → ℝ) (n : κ → ℕ) : ℝ := ∏ c, a c ^ n c / (n c).factorial

theorem coeff_nonneg {a : κ → ℝ} (ha : ∀ c, 0 ≤ a c) (n) : 0 ≤ coeff a n :=
  prod_nonneg (fun c _ => div_nonneg (pow_nonneg (ha c) _) (by positivity))

theorem coeff_pos {a : κ → ℝ} (ha : ∀ c, 0 < a c) (n) : 0 < coeff a n :=
  prod_pos (fun c _ => div_pos (pow_pos (ha c) _) (by positivity))

@[simp] theorem coeff_zero (a : κ → ℝ) : coeff a 0 = 1 := by simp [coeff]

theorem coeff_bump (a : κ → ℝ) (n : κ → ℕ) (c : κ) :
    ((n c : ℝ) + 1) * coeff a (bump c n) = a c * coeff a n := by
  unfold coeff
  rw [← mul_prod_erase _ _ (mem_univ c),← mul_prod_erase _
    (fun i => a i ^ n i / (n i).factorial) (mem_univ c),← mul_assoc,← mul_assoc]
  congr 1
  · rw [bump_self,Nat.factorial_succ,pow_succ]
    push_cast
    field_simp
  · apply prod_congr rfl
    intro i hi
    simp [bump,(mem_erase.mp hi).1]

end Relative
