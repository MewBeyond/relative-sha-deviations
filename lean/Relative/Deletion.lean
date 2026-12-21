import Relative.Tag

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Letters
variable {P Q κ F : Type*} [AddCommGroup F] (A : Letters P Q κ F)

open Completion
def permitted (t : F) (y z : ℝ) (u : Finset P) :=
  band (A.aim (t - A.sumVal u)) A.g y (z - charge A.g u)

theorem allowed_erase {t : F} {y z : ℝ} {s : Finset P} {p : P}
    (hs : s ∈ A.feasible t z) (hp : p ∈ s) (he : y < A.g p) :
    p ∈ A.permitted t y z (s.erase p) := by
  have hm := subset hs hp
  obtain ⟨_,hx,hy⟩ := mem_feasible.mp hs
  have ht : A.value p + A.sumVal (s.erase p) = A.sumVal s := by
    unfold sumVal
    exact add_sum_erase _ _ hp
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,eq_sub_iff_add_eq.mpr (ht.trans hx)⟩,he,?_⟩
  rw [charge_split A.g hp] at hy
  linarith

def drop (x : (_ : Finset P) × P) : (_ : Finset P) × P := ⟨x.1.erase x.2,x.2⟩

theorem permitted_bound {t : F} {y z B L U : ℝ}
    (h : A.Shells y z B L U) (hy : y + log 2 ≤ z) (hu : 0 ≤ U) (u : Finset P) :
    ∑ p ∈ A.permitted t y z u, A.g p ≤ (2 * U * exp (z-B)) * A.pool.weight u := by
  have hc : 0 ≤ charge A.g u := sum_nonneg fun p _ => A.nn p
  have he := h.cumulative hy hu (t - A.sumVal u) (sub_le_self z hc)
  refine he.trans_eq ?_
  rw [weight_exp,sub_eq_add_neg,sub_eq_add_neg,exp_add,exp_add]
  ring

variable [Fintype κ] [Nonempty κ]

theorem drop_pack (t : F) (y z : ℝ) (n : κ → ℕ) :
    ∑ s ∈ A.part t y z n, charge A.g (A.marked y s) ≤
      ∑ u ∈ A.pool.fibre n, ∑ p ∈ A.permitted t y z u, A.g p := by
  unfold charge
  rw [sum_sigma',sum_sigma']
  have hi (x : (_ : Finset P) × P) (hx : x ∈ (A.part t y z n).sigma (A.marked y)) :
      lastSet (drop x) = x.1 := insert_erase (A.mem_marked.mp (mem_sigma.mp hx).2).1.1
  refine pack _ _ (drop (P := P)) _ _ ?_ ?_ (fun _ _ => le_rfl) (fun _ _ => A.nn _)
  · rintro ⟨s,p⟩ hx
    obtain ⟨hs,hp⟩ := mem_sigma.mp hx
    have hf := (mem_filter.mp (mem_filter.mp hs).1).1
    obtain ⟨⟨hp',he⟩,_⟩ := A.mem_marked.mp hp
    exact mem_sigma.mpr ⟨(A.marked_fibre hs hp).1,A.allowed_erase hf hp' he⟩
  · rintro ⟨s,p⟩ hs ⟨u,q⟩ hu he
    have e1 : s = u := (hi _ hs).symm.trans ((congrArg lastSet he).trans (hi _ hu))
    have e2 : p = q := congrArg (fun x : (_ : Finset P) × P => x.2) he
    subst s p
    rfl

theorem part_upper (t : F) (n : κ → ℕ) {y z B Z L U : ℝ}
    (hz : 0 < Z) (hz' : Z ≤ 2*z)
    (h : A.Shells y z B L U) (hy : y + log 2 ≤ z) (hu : 0 ≤ U) :
    ((A.part t y z n).card : ℝ) ≤
      16 * (Fintype.card κ : ℝ) * U * star B Z z * coeff A.pool.rates n := by
  have hh : (A.part t y z n).card * (z/4) ≤
      (Fintype.card κ : ℝ) * ∑ s ∈ A.part t y z n, charge A.g (A.marked y s) := by
    rw [← nsmul_eq_mul,← sum_const,mul_sum]
    exact sum_le_sum fun _ hs => A.tag_charge (mem_filter.mp hs).1
  have hp : ∑ s ∈ A.part t y z n, charge A.g (A.marked y s) ≤
      (2 * U * exp (z-B)) * coeff A.pool.rates n := by
    apply (A.drop_pack t y z n).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (A.pool.mass_upper n) (by positivity))
    rw [Pool.mass,mul_sum]
    exact sum_le_sum fun u _ => A.permitted_bound h hy hu u
  have hl := hh.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_right _ hz
  unfold star
  rw [mul_right_comm _ _ Z, mul_assoc _ _ Z, div_mul_cancel₀ _ hz.ne']
  linarith only [hl,mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg (α := ℝ)
    (A.part t y z n).card)]

end Letters

end Relative
