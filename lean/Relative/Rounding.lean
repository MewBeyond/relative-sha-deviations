import Relative.PivotSolve

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι]
variable {B : κ → ι → ℝ} {I : Finset κ} {L : ℝ}

namespace Pivot

variable {ν : κ → ℝ} {A D R : ℝ} {y : ι → ℝ}

theorem rounding (p : Pivot B I L) (h : ∀ c, Pois.Band A R (ν c))
    (hy : y ∈ LinearMap.range (project B)) (hd : dist y (project B ν) ≤ D * R)
    (hA : 1 ≤ A) (hR : 1 ≤ R) (hr : 2 * A * budget B L D ≤ R)
    {s : κ → ℕ} (hs : s ∈ seeds I ν R) :
    ∃ n, free I n = s ∧ dist (grid B n) y ≤ width B ∧
      (total n : ℝ) ≤ Fintype.card κ * (2*A*R^2) ∧
      (Pois.floorMass A (budget B L D) / R)^Fintype.card κ ≤ Pois.mass ν n := by
  obtain ⟨x,hx,hf,hv⟩ := p.solve h hy hd hs
  let n := fun c => ⌊x c⌋₊
  have hn (c) := pre_round (h c) hr (hv c)
  refine ⟨n,?_,?_,?_,?_⟩
  · ext c
    by_cases hi : c ∈ I
    · exact (if_pos hi).trans ((seed_coord hs h c).1 hi).symm
    simp [free,n,hi,hf c hi]
  · rw [grid,← hx,dist_eq_norm,← map_sub]
    simpa only [mul_one] using (project_box (B := B) (x := (fun c => (n c:ℝ))-x)
      (R := 1) (fun c => (hn c).1))
  · rw [total,Nat.cast_sum]
    apply (sum_le_sum (s := univ) (fun c _ => ((h c).central (hn c).2 hr).2)).trans_eq
    rw [sum_const,card_univ,nsmul_eq_mul]
  · rw [Pois.mass,← card_univ,← prod_const]
    have hm : 0 ≤ Pois.floorMass A (budget B L D) / R :=
      div_nonneg (Pois.floorMass_pos hA _).le (zero_le_one.trans hR)
    exact prod_le_prod (fun _ _ => hm) (fun c _ => ((h c).local_atom (hn c).2 hr).1)

def low (B : κ → ι → ℝ) (A L D : ℝ) :=
  Pois.floorMass A (budget B L D) ^ Fintype.card κ

theorem low_pos (B : κ → ι → ℝ) (hA : 1 ≤ A) (L D : ℝ) : 0 < low B A L D :=
  pow_pos (Pois.floorMass_pos hA _) _

theorem lower (p : Pivot B I L) (h : ∀ c, Pois.Band A R (ν c))
    (hy : y ∈ LinearMap.range (project B)) (hd : dist y (project B ν) ≤ D * R)
    (hA : 1 ≤ A) (hR : 1 ≤ R) (hr : 2 * A * budget B L D ≤ R)
    {K : ℝ} (hk : Fintype.card κ * (2*A*R^2) ≤ K) :
    ∃ W : Finset (κ → ℕ), (∀ n ∈ W, dist (grid B n) y ≤ width B ∧ (total n : ℝ) ≤ K) ∧
      low B A L D / R ^ dimension B ≤ ∑ n ∈ W, Pois.mass ν n := by
  choose! f hf using (fun s hs => p.rounding h hy hd hA hR hr (s := s) hs)
  refine ⟨(seeds I ν R).image f,?_,?_⟩
  · intro n hn
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hn
    exact ⟨(hf s hs).2.1,(hf s hs).2.2.1.trans hk⟩
  have hi : Set.InjOn f ↑(seeds I ν R) := by
    intro a ha b hb he
    rw [← (hf a ha).1,← (hf b hb).1,he]
  rw [sum_image hi]
  refine le_trans ?_ (sum_le_sum (fun s hs => (hf s hs).2.2.2))
  rw [sum_const,nsmul_eq_mul,div_pow,← mul_div_assoc,← p.dim,low]
  have hr0 : 0 < R := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_right_comm,mul_comm _ (Pois.floorMass _ _ ^ _)]
  exact mul_le_mul_of_nonneg_left (many_seeds hr0.le)
    (pow_pos (Pois.floorMass_pos hA _) _).le

end Pivot

end Relative
