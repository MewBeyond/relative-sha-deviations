import Relative.Distance

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Sheet
variable {P Q κ F χ ι : Type*} [AddCommGroup F] [Fintype κ] [Fintype ι]
    {S : Sheet P Q κ F χ} {B : κ → ι → ℝ} {X : χ → ι → ℝ}
    {M H J k L b T Z l₁ l₂ : ℝ}

open Scale

variable [Nonempty κ]

theorem good_upper (c : S.CFT M) (hm : 0 ≤ M)
    (h : Range k L b T Z S.z) (e : Large k L T)
    (hs : S.A.Shells (cut L b T) S.z (b*L) l₁ l₂) (hu : 0 ≤ l₂)
    (hc : S.close B X H) (hj : ∀ c, ‖B c‖ ≤ J)
    (f : (ι → ℝ) → ℝ) (g : (κ → ℕ) → ℝ) (hg : ∀ n, 0 ≤ g n)
    (hf : ∀ n x, dist x (grid B n) ≤ H+J → f x ≤ g n) {Y : ℝ}
    (hY : ∀ W : Finset (κ → ℕ), ∑ n ∈ W, coeff S.A.pool.rates n * g n ≤ Y) :
    ∑ x ∈ S.good (cut L b T), f (X x) ≤
      M * (16 * (Fintype.card κ : ℝ) * l₂ * star (b*L) Z S.z * Y) := by
  let y := cut L b T
  let s := S.A.regular S.t y S.z
  let v := S.A.residue y
  let W := s.image v
  have ht : y + log 2 ≤ S.z := by
    unfold y
    linarith [(h.separation e).1,h.zpos]
  refine (c.restrict (S.good y) (filter_subset _ _) s (fun x hx => (mem_filter.mp hx).2)
    (fun x => f (X x)) (fun a => g (v a)) (fun a => hg _)
    (fun x hx => hf _ _ (near_good hc hj h.zpos hx))).trans ?_
  apply mul_le_mul_of_nonneg_left _ hm
  rw [bin_sum s v _ (N := W) (fun _ hx => mem_image_of_mem _ hx)]
  have hn := star_pos h.origin.1 (b*L) S.z
  apply le_trans _ (mul_le_mul_of_nonneg_left (hY W) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  calc
    _ = ∑ _a ∈ S.A.part S.t y S.z n, g n := by
      refine sum_congr (by ext a; simp only [s,v,Letters.part,mem_filter]) ?_
      intro a ha
      exact congrArg g (mem_filter.mp ha).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (S.A.part_upper S.t n h.origin.1 h.lower hs ht hu) (hg n)

omit [Nonempty κ] in
theorem other_tiny (c : S.CFT M) (hm : 0 ≤ M)
    (h : Range k L b T Z S.z) (e : Large k L T) {E U R D : ℝ} (hd : 0 ≤ D)
    (hE : 0 ≤ E) (hU : 0 ≤ U) (hT : 288 * (U*E + (D+1)) ≤ T)
    (ht : ∑ i, S.A.pool.rates i ≤ E*T)
    (hc : S.close B X H) {f : (ι → ℝ) → ℝ} {u : κ → ℝ} (env : Envelope B f H U R u) :
    ∑ x ∈ S.other (cut L b T), f (X x) ≤ M * (R * (2 * star (b*L) Z S.z * exp (-D*T))) := by
  let y := cut L b T
  let w (p : P) := exp (u (S.A.color p))
  have hn (p) : 0 ≤ w p := (exp_pos _).le
  have hb := S.A.tilt_budget w hU (fun p => env.cap _) ht
  have he := S.A.exceptional h e (mul_nonneg hU hE) hd hT S.t w hn hb
  refine (c.restrict (S.other y) (filter_subset _ _) (S.A.bad S.t y S.z)
    (fun x hx => (mem_filter.mp hx).2)
    (fun x => f (X x)) (fun a => R * ∏ p ∈ a, w p)
    (fun a => mul_nonneg env.positive (prod_nonneg fun p _ => hn p)) ?_).trans ?_
  · intro x hx
    have heq : (∏ p ∈ S.support x, w p) = localTilt u (S.A.pool.count (S.support x)) :=
      count_transform S.A.pool _ _
    simp only [heq]
    exact env.bound _ _ (hc x (mem_filter.mp hx).1)
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he env.positive) hm

omit [Nonempty κ] in
theorem other_upper (c : S.CFT M) (hm : 0 ≤ M)
    (h : Range k L b T Z S.z) (e : Large k L T) {E U R : ℝ}
    (hE : 0 ≤ E) (hU : 0 ≤ U) (hT : 288 * (U*E + (0+1)) ≤ T)
    (ht : ∑ i, S.A.pool.rates i ≤ E*T)
    (hc : S.close B X H) {f : (ι → ℝ) → ℝ} {u : κ → ℝ} (env : Envelope B f H U R u) :
    ∑ x ∈ S.other (cut L b T), f (X x) ≤ M * (R * (2 * star (b*L) Z S.z)) := by
  simpa only [neg_zero,zero_mul,exp_zero,mul_one] using
    other_tiny c hm h e le_rfl hE hU hT ht hc env

end Sheet

end Relative
