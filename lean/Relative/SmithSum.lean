import Relative.SmithRange

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Smith
variable {Ω χ ι : Type*} [Fintype ι]

variable {Q : Quotients χ ι} {V : Finset χ} {s : Finset Ω}
  {η : Ω → χ} {rank : Ω → ℝ} {r k L Z C u T b z D : ℝ}

theorem cover (h : Q.Favored s η rank r k L) (hu : 1 ≤ u)
    (hlift : ∀ w ∈ s, η w ∈ V) (hi : Set.InjOn η ↑s) :
    ∑ w ∈ s, exp (u*rank w) ≤
      exp (u*r) * ∑ j, ∑ w ∈ V, Q.index j w ^ order k L u := by
  rw [sum_comm]
  have hn j w : 0 ≤ Q.index j w ^ order k L u := (pow_pos (Q.index_pos _ _) _).le
  rw [mul_sum]
  refine pack _ _ η _ _ hlift hi ?_ (fun w _ =>
    mul_nonneg (exp_pos _).le (sum_nonneg fun j _ => hn j w))
  intro w hw
  obtain ⟨j,hj,hr⟩ := h w hw
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun i => Q.index i (η w) ^ order k L u)
      (fun i _ => hn i _) (mem_univ j)) (exp_pos _).le)
  dsimp only
  rw [Quotients.index,hj,div_one]
  apply le_trans _ (mul_le_mul_of_nonneg_left (favored_weight (Q.order_pos j (η w)) hu hr)
    (exp_pos _).le)
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem raw (h : Q.Favored s η rank r k L) (hf : Q.IntegerMoments V Z C)
    (hlift : ∀ w ∈ s, η w ∈ V) (hi : Set.InjOn η ↑s)
    (hs : Scale.Range k L b T Z z) (hv : Scale.Large k L T)
    (hd : 0 < D) (hD : ∀ i, log (Q.layer i : ℝ) ≤ D)
    (hl : 0 < L) (he : 2 * log k ≤ T)
    (hu : 1 ≤ u) (hub : u ≤ radius k L D * log T) :
    ∑ w ∈ s, exp (u*rank w) ≤
      exp (u*r) * (Fintype.card ι * (exp (C * (order k L u:ℝ)^2) * V.card)) := by
  apply (cover h hu hlift hi).trans
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun i _ => hf (height_threshold hs hv) i _
    (order_pos hs.kp hl hu) (admissible (Q.layer_pos i) hd (hD i) hs hl he hu hub))

end Smith

end Relative
