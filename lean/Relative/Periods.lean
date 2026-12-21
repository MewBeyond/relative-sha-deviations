import Relative.Observables

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology

variable {V : Type*} [AddCommGroup V] {l : ℕ}

def periodCount (l : ℕ) (V : Type*) [AddCommGroup V] :=
  Nat.card {x : V // addOrderOf x = l}

theorem period_card [Finite (tor l V)] (hl : l.Prime) :
    periodCount l V + 1 = l ^ v l (tor l V) := by
  letI : Fact l.Prime := ⟨hl⟩
  letI := Fintype.ofFinite (tor l V)
  let e : {x : V // addOrderOf x = l} ≃ {x : tor l V // x ≠ 0} := {
    toFun := fun x =>
      ⟨⟨x.val,mem_tor.mpr (addOrderOf_eq_prime_iff.mp x.property).1⟩,
        fun he => (addOrderOf_eq_prime_iff.mp x.property).2 (congrArg Subtype.val he)⟩
    invFun := fun x => ⟨x.val.val,addOrderOf_eq_prime (mem_tor.mp x.val.property)
      (fun he => x.property (Subtype.ext he))⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hh : Nat.card (tor l V) = l ^ v l (tor l V) :=
    v_killed hl fun x => Subtype.ext (mem_tor.mp x.property)
  rw [← hh,periodCount,Nat.card_congr e,← Nat.card_congr (Equiv.optionSubtypeNe (0 : tor l V))]
  simp only [Nat.card_eq_fintype_card,Fintype.card_option]

namespace Descent
variable {E : Descent} {X q : ℝ}

theorem many (e : E.Laws l) (hx : 1 < X) (ht : q * log (log X) ≤ E.Z l) :
    (log X) ^ (q * log (l:ℝ)) - 1 ≤ (periodCount l E.V : ℝ) := by
  haveI := e.finV
  have hp : 1 < (l:ℝ) := by exact_mod_cast e.prime.one_lt
  have he : (periodCount l E.V : ℝ) + 1 = (l:ℝ) ^ E.Z l := by
    exact_mod_cast (period_card (V := E.V.grp) e.prime)
  rw [sub_le_iff_le_add,he,rpow_def_of_pos (log_pos hx),← exp_log
    (pow_pos (zero_lt_one.trans hp) (E.Z l)),log_pow,exp_le_exp]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ht (log_pos hp).le)

end Descent
end Cohomology

end Relative
