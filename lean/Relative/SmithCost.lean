import Relative.SmithSum
import Relative.CharacterCount

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Smith
variable {Ω χ ι : Type*} [Fintype ι]

variable {Q : Quotients χ ι} {V : Finset χ} {s : Finset Ω}
  {η : Ω → χ} {rank : Ω → ℝ} {r k L Z C u T b z D : ℝ}

def cost (r A k L C : ℝ) := r + A + C * mult k L ^ 2 + (L+k)

theorem cost_nn {A : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ A)
    (hk : 0 < k) (hl : 0 < L) (hc : 0 ≤ C) :
    0 ≤ cost r A k L C := by unfold cost; positivity

theorem exponent {A : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ A)
    (hk : 0 < k) (hl : 0 < L) (hc : 0 ≤ C) (hb : 0 ≤ b) (hu : 1 ≤ u) :
    u*r + A + C*(order k L u:ℝ)^2 + b*(L+k) ≤ cost r A k L C * (u^2 + b) := by
  have hg := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) (order_size hk hl hu) 2
  rw [mul_pow] at hg
  have he : u ≤ u^2 := by nlinarith
  have hu' : 1 ≤ u^2 := by linarith
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left hg hc,mul_le_mul_of_nonneg_right he hr,
    mul_le_mul_of_nonneg_left hu' ha,mul_nonneg (add_nonneg (add_nonneg hr ha)
      (mul_nonneg hc (sq_nonneg (mult k L)))) hb,mul_nonneg (add_pos hl hk).le (sq_nonneg u)]

theorem normalize {m n A : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ A)
    (hk : 0 < k) (hl : 0 < L) (hc : 0 ≤ C) (hb : 0 ≤ b) (hu : 1 ≤ u)
    (hn : 0 ≤ n) (hm : m ≤ A * exp (b*(L+k)) * n) :
    exp (u*r) * (exp (C * (order k L u:ℝ)^2) * m) ≤
      exp (cost r A k L C * (u^2+b)) * n := by
  have he : A ≤ exp A := by linarith [add_one_le_exp A]
  apply le_trans _ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (exponent hr ha hk hl hc hb hu)) hn)
  rw [exp_add,exp_add,exp_add]
  have hf := hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (exp_pos _).le) hn)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf
    (exp_pos _).le) (exp_pos _).le).trans_eq (by ring)

theorem rank_average {E : ℝ} (h : Q.Favored s η rank r k L) (hf : Q.IntegerMoments V Z C)
    (hlift : ∀ w ∈ s, η w ∈ V) (hi : Set.InjOn η ↑s)
    (hs : Scale.Range k L b T Z z) (hv : Scale.Large k L T)
    (hd : 0 < D) (hD : ∀ i, log (Q.layer i : ℝ) ≤ D)
    (hl : 0 < L) (he : 2 * log k ≤ T)
    (hr : 0 ≤ r) (hc : 0 ≤ C) (hE : 0 ≤ E)
    (hm : (V.card : ℝ) ≤ E * exp (b*(L+k)) * s.card) (hn : s.Nonempty)
    (hu : 1 ≤ u) (hub : u ≤ radius k L D * log T) :
    avg s (fun w => exp (u*rank w)) ≤
      exp (cost r (Fintype.card ι * E) k L C * (u^2+b)) := by
  rw [avg,div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hn))]
  apply (raw h hf hlift hi hs hv hd hD hl he hu hub).trans
  rw [mul_left_comm (Fintype.card ι:ℝ) (exp _)]
  exact normalize hr (by positivity) hs.kp hl hc hs.b0 hu (Nat.cast_nonneg _)
    ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans_eq (by ring))

end Smith

end Relative
