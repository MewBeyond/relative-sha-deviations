import Relative.Torsion

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Cohomology

variable {W V L H : Type*} [AddCommGroup W] [AddCommGroup V]
  [AddCommGroup L] [AddCommGroup H]
variable (l : ℕ) (loc : W →+ L) (ht : ∀ x, l • loc x = 0)

include ht in
/-- Local restriction kernels being killed by l gives the subgroup inclusion. -/
theorem multiple_loc :
    (nsmulAddMonoidHom (α := W) l).range ≤ loc.ker := by
  rintro _ ⟨x,rfl⟩
  change loc (l • x) = 0
  rw [map_nsmul,ht]

include ht in
theorem finite_w [Finite (tor l W)] [Finite loc.ker] : Finite W := by
  let m := nsmulAddMonoidHom (α := W) l
  haveI : Finite m.range := Finite.of_injective _ (AddSubgroup.inclusion_injective
    (multiple_loc l loc ht))
  haveI : Finite m.ker := (inferInstance : Finite (tor l W))
  apply Nat.finite_of_card_ne_zero
  rw [← order_map m]
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

include ht in
theorem multiple_count [Finite (tor l W)] [Finite loc.ker] :
    v l W = v l (tor l W) + v l (nsmulAddMonoidHom (α := W) l).range ∧
    v l (nsmulAddMonoidHom (α := W) l).range ≤ v l loc.ker := by
  haveI := finite_w l loc ht
  exact ⟨(v_map _).symm, v_inj _ (AddSubgroup.inclusion_injective (multiple_loc l loc ht))⟩

variable (f : W →+ V) (g : V →+ H) (he : f.range = g.ker)

include he in
theorem finite_v [Finite W] [Finite H] : Finite V := by
  haveI : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  apply Nat.finite_of_card_ne_zero
  rw [← order_map g, ← he]
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

include ht he in
theorem invariant_order [Finite (tor l W)] [Finite loc.ker] [Finite H]
    (hk : ∀ x, f x = 0 → l • x = 0) :
    v l V = v l (onTor l f).range + v l (nsmulAddMonoidHom (α := W) l).range +
      v l g.range ∧
    v l (nsmulAddMonoidHom (α := W) l).range ≤ v l loc.ker ∧
    v l g.range ≤ v l H := by
  haveI := finite_w l loc ht
  haveI := finite_v f g he
  obtain ⟨hm,hle⟩ := multiple_count l loc ht
  have hx := tor_rank l f hk
  have hf := v_map (l := l) f
  have hg := v_map (l := l) g
  rw [← he] at hg
  exact ⟨by omega, hle, v_sub _⟩

/-- On two-torsion res followed in the formula by cor detects the invariants. -/
theorem full_two {E S I : Type*} [AddCommGroup E] [AddCommGroup S] [AddCommGroup I]
    [Finite E] [Finite S] (a : I →+ E) (cor : E →+ S) (res : S →+ E) (σ : E →+ E)
    (hi : Function.Injective a)
    (hfix : ∀ x : E, x ∈ a.range ↔ σ x = x)
    (hk : ∀ x : E, 2 • x = 0) (hn : ∀ x, res (cor x) = x + σ x) :
    v 2 I ≤ v 2 E ∧ v 2 E ≤ v 2 I + v 2 S := by
  have ha : a.range = (res.comp cor).ker := by
    ext x
    have hx := hk x
    rw [two_smul] at hx
    rw [hfix, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, hn, ← hx, add_right_inj]
  have he := v_congr (l := 2) (Nat.card_congr (AddMonoidHom.ofInjective hi).toEquiv)
  rw [ha] at he
  have ht0 := v_map (l := 2) (res.comp cor)
  have hl0 : (res.comp cor).range ≤ res.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨cor x,rfl⟩
  have hb := v_inj (l := 2) _ (AddSubgroup.inclusion_injective hl0)
  have hr := v_map (l := 2) res
  omega

end Cohomology

end Relative
