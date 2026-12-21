import Relative.Orders
import Relative.FiniteSums

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Completion
open Cohomology

/-- Size of the Kummer space via the S-unit sequence. The fixed exponent
u includes both the torsion and free unit contributions for the original S. -/
theorem relation_size {U V Cl Cl₀ : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup Cl] [AddCommGroup Cl₀] [Finite Cl₀]
    (l b u : ℕ) (i : U →+ V) (j : V →+ tor l Cl) (f : Cl₀ →+ Cl)
    (hi : Function.Injective i) (he : i.range = j.ker)
    (hj : Function.Surjective j) (hf : Function.Surjective f)
    (units : Nat.card U = l ^ (b+u)) (h : 1 < l) :
    l ^ b ≤ Nat.card V ∧ Nat.card V ≤ l ^ b * (l ^ u * Nat.card Cl₀) := by
  haveI := Finite.of_surjective _ hf
  have ht : Nat.card (tor l Cl) ≤ Nat.card Cl₀ :=
    (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := (· ∈ tor l Cl)))).trans
      (Nat.card_le_card_of_surjective f hf)
  rw [← order_exact i j hi he hj, units,pow_add,mul_assoc]
  have hl : 0 < l := by omega
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos hl _) Nat.card_pos),
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)⟩

/-- Marking by every nonzero scalar makes the number of successful
pairs independent of the requested functional, including the zero target. -/
theorem all_targets {G M H : Type*} [Fintype G] [Fintype M]
    (pairing : M → (G ≃ H)) (target : H) :
    ∑ σ : G, (#{m : M | pairing m σ = target} : ℝ) = Fintype.card M := by
  simp_rw [← sum_boole]
  rw [sum_comm]
  have he (m : M) : (∑ σ : G, if pairing m σ = target then (1 : ℝ) else 0) = 1 := by
    simp only [Equiv.apply_eq_iff_eq_symm_apply,sum_ite_eq',mem_univ,if_true]
  simp [he]

/-- Grouping the successful pairs into Frobenius classes. No class
representative has to be chosen in this counting argument. -/
theorem marked_density {G M H J : Type*} [Fintype G] [Fintype M] [Fintype J]
    (pairing : M → (G ≃ H)) (target : H) (cl : G → J) (order : ℝ) :
    (∑ j, (∑ σ : G with cl σ = j, (#{m : M | pairing m σ = target} : ℝ)) / order) =
      Fintype.card M / order := by
  rw [← sum_div,sum_fiberwise univ cl,all_targets]

theorem kummer_degree {l b v d k C : ℕ} (hl : 1 < l) (hd : 1 ≤ d) 
    (h : l^b ≤ v) (h' : v ≤ l^b * C) :
    exp (b * log l) ≤ (d : ℝ) * v ∧
    (k : ℝ) * (d * (v : ℝ)) ≤ k * (d * (C : ℝ)) * exp (b * log l) := by
  have hl' : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  rw [exp_nat_mul, exp_log hl']
  constructor
  · exact_mod_cast h.trans (Nat.le_mul_of_pos_left v hd)
  · have e := Nat.mul_le_mul_left k (Nat.mul_le_mul_left d h')
    have t : k * (d * v) ≤ k * (d * C) * l ^ b := e.trans_eq (by ring)
    exact_mod_cast t

end Completion

end Relative
