import Relative.PointedTuples

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Orbits
variable {Γ κ ι : Type} [Group Γ] [Fintype Γ] [Fintype ι]
    (G : Frobenius Γ κ ι) (V : ι → Type) [∀ j, Fintype (V j)] [∀ j, MulAction Γ (V j)]
    [∀ j, Nonempty (V j)] (n : ι → ℕ)

omit [Group Γ] [Fintype Γ] in
theorem drop_test {j : ι} (hj : j ∈ used n) (g : Γ) :
    test G.cols (tilt G (drop n j)) g + G.L * G.cols g j =
      test G.cols (tilt G n) g := by
  have h := (mem_filter.mp hj).2
  have he : G.L * G.cols g j = ∑ i, if i = j then G.L * G.cols g i else 0 := by simp
  rw [he]
  unfold test pair
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = j
  · subst i
    simp only [tilt,drop,if_true,Nat.cast_sub h,Nat.cast_one]
    ring
  simp [hi,tilt,drop]

theorem smaller (rep : Representation G V) (hc : G.cyc ∣ G.l-1)
    {j : ι} (hj : j ∈ used n) :
    index G V (drop n j) < index G V n := by
  have h : lap G.cols (fun _ => G.u) (tilt G (drop n j)) <
      lap G.cols (fun _ => G.u) (tilt G n) := by
    apply sum_lt_sum
    · intro g _
      apply mul_le_mul_of_nonneg_left _ G.u_pos.le
      gcongr
      rw [← drop_test G n hj]
      exact le_add_of_nonneg_right (mul_nonneg G.L_pos.le (G.B_nn (G.cl g) j))
    refine ⟨G.identity,mem_univ _,mul_lt_mul_of_pos_left ?_ G.u_pos⟩
    apply sub_lt_sub_right
    apply exp_lt_exp.mpr
    rw [← drop_test G n hj]
    exact lt_add_of_pos_right _ (mul_pos G.L_pos (G.id_pos j))
  rw [orbit_exponent G V _ rep hc,orbit_exponent G V _ rep hc] at h
  exact_mod_cast h

end Orbits

end Relative
