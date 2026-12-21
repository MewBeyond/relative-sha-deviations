import Relative.OrderMean
import Mathlib.GroupTheory.GroupAction.Quotient

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Orbits
open MulAction

variable {Γ κ ι : Type} [Group Γ] [Fintype Γ] [Fintype ι]
    (G : Frobenius Γ κ ι) (V : ι → Type) [∀ j, Fintype (V j)] [∀ j, MulAction Γ (V j)]
    (n : ι → ℕ)

/-- The diagonal action on an ordered tuple, allowing any zero multiplicities. -/
abbrev Tuples := (j : ι) → Fin (n j) → V j

def fixedTuple (g : Γ) :
    fixedBy (Tuples V n) g ≃ ((j : ι) → Fin (n j) → fixedBy (V j) g) where
  toFun x j r := ⟨x.val j r, mem_fixedBy.mpr (congrFun (congrFun
    (mem_fixedBy.mp x.property) j) r)⟩
  invFun a := ⟨fun j r => (a j r).val, mem_fixedBy.mpr (by
    funext j r
    exact mem_fixedBy.mp (a j r).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def tilt (j : ι) : ℝ := (n j : ℝ) * G.L

/-- Fixed-space dimensions read as cardinalities of the constituent actions. -/
def Representation : Prop :=
  ∀ g : Γ, ∀ j, Nat.card (fixedBy (V j) g) = G.l ^ G.dim (G.cl g) j

omit [Fintype Γ] in
theorem fixed_exp (h : Representation G V) (g : Γ) :
    exp (test G.cols (tilt G n) g) = (Fintype.card (fixedBy (Tuples V n) g) : ℝ) := by
  rw [Fintype.card_congr (fixedTuple V n g), Fintype.card_pi]
  simp only [test,pair,exp_sum,Nat.cast_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card,h]
  change exp (n j * log (G.l : ℝ) * (G.dim (G.cl g) j:ℝ)) = _
  have hp : 0 < (G.l:ℝ) := by exact_mod_cast G.prime.pos
  rw [mul_assoc,exp_nat_mul,mul_comm (log (G.l:ℝ)),exp_nat_mul,exp_log hp,
    Nat.cast_pow,Nat.cast_pow]

def count := Nat.card (MulAction.orbitRel.Quotient Γ (Tuples V n))

def index : ℕ := (G.l-1) / G.cyc * (count (Γ := Γ) V n - 1)

theorem orbit_exponent [∀ j, Nonempty (V j)] (h : Representation G V)
    (hc : G.cyc ∣ G.l-1) :
    lap G.cols (fun _ => G.u) (tilt G n) = (index G V n : ℝ) := by
  letI : Fintype (Quotient (orbitRel Γ (Tuples V n))) := Fintype.ofFinite _
  letI : Nonempty (MulAction.orbitRel.Quotient Γ (Tuples V n)) :=
    ⟨Quotient.mk _ (fun j _ => Classical.choice (inferInstance : Nonempty (V j)))⟩
  have h₀ : 1 ≤ count (Γ := Γ) V n := Nat.card_pos
  have hb : (∑ g : Γ, exp (test G.cols (tilt G n) g)) =
      (count (Γ := Γ) V n : ℝ) * Fintype.card Γ := by
    simp_rw [fixed_exp G V n h]
    rw [← Nat.cast_sum, sum_card_fixedBy_eq_card_orbits_mul_card_group, Nat.cast_mul]
    unfold count MulAction.orbitRel.Quotient
    rw [Nat.card_eq_fintype_card]
  have hd : (((G.l - 1) / G.cyc : ℕ) : ℝ) * G.cyc = G.k := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hc]; rfl
  have hp : 0 < (G.cyc:ℝ) := by exact_mod_cast G.cyc_pos
  have hn : 0 < (Fintype.card Γ:ℝ) := by positivity
  rw [lap,← mul_sum,sum_sub_distrib,hb,sum_const,card_univ,nsmul_eq_mul,mul_one,
    index,Nat.cast_mul,Nat.cast_sub h₀,Nat.cast_one,Frobenius.u,← hd]
  field_simp

end Orbits

end Relative
