import Relative.SmithCost

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω ι : Type*} [Fintype ι] {s : Finset Ω}
  {X r : Ω → ι → ℝ} {T b M d : ℝ}

/-- A proved intermediate bound, used at a growing argument. -/
structure RankMoments (s : Finset Ω) (r : Ω → ι → ℝ) (T b M d : ℝ) : Prop where
  pos : 0 < d
  time : 1 < T
  nn : 0 ≤ M
  moving : 0 ≤ b
  upper : ∀ u, 1 ≤ u → u ≤ d*log T →
    avg s (fun w => exp (u * ‖r w‖)) ≤ exp (M*(u^2+b))

theorem jump_norm (r : ι → ℝ) {k : ℝ} (hk : 1 ≤ k)
    {r₀ r₁ : ι → ℝ} (hn : ∀ i, 0 ≤ r₀ i) (he : ∀ i, r₀ i ≤ r₁ i)
    (hj : ∀ i, k*r i = r₁ i - r₀ i) :
    ‖r‖ ≤ ∑ i, r₁ i := by
  have hr (i) := (hn i).trans (he i)
  apply (pi_norm_le_iff_of_nonneg (sum_nonneg (fun i _ => hr i))).mpr
  intro i
  have hi : 0 ≤ r i := nonneg_of_mul_nonneg_right
    (by rw [hj]; exact sub_nonneg.mpr (he i)) (zero_lt_one.trans_le hk)
  rw [Real.norm_eq_abs,abs_of_nonneg hi]
  apply le_trans _ (single_le_sum (fun j _ => hr j) (mem_univ i))
  exact (le_mul_of_one_le_left hi hk).trans ((hj i).le.trans (sub_le_self _ (hn i)))

namespace Smith

/-- Smith's input for the direct product. Base and top data are ranks
of the factors. No character count or rank moment estimate is included. -/
structure Record (Ω ι χ J P Q κ F : Type*) [AddCommGroup F] where
  symbols : Finset χ
  lift : Ω → χ
  alphabet : Letters P Q κ F
  quot : Quotients χ J
  baseRank : ι → ℝ
  topRank : Ω → ι → ℝ
  fibre : ℝ
  prime : ℝ
  layerSize : ℝ
  selCost : ℝ

namespace Record

variable {χ J P Q κ F : Type*} [AddCommGroup F] [Fintype J] [Fintype κ]
    (S : Record Ω ι χ J P Q κ F)

def base := ∑ i, S.baseRank i
def top (w) := ∑ i, S.topRank w i

def cost (p : Panel) := Smith.cost S.base
  (Fintype.card J * front S.fibre S.prime p.k p.price) p.k p.L S.selCost

def span (p : Panel) := radius p.k p.L S.layerSize

structure Input (s : Finset Ω) (r : Ω → ι → ℝ) (a : κ → ℝ) (p : Panel) : Prop where
  height : Height S.alphabet s S.symbols S.lift p.Z S.fibre S.prime
  selmer : S.quot.IntegerMoments S.symbols p.Z S.selCost
  favored : S.quot.Favored s S.lift S.top S.base p.k p.L
  rankBase : ∀ i, 0 ≤ S.baseRank i
  extension : ∀ w ∈ s, ∀ i, S.baseRank i ≤ S.topRank w i
  jump : ∀ w ∈ s, ∀ i, p.k * r w i = S.topRank w i - S.baseRank i
  layerPos : 0 < S.layerSize
  layers : ∀ j, log (S.quot.layer j : ℝ) ≤ S.layerSize
  selBound : 0 ≤ S.selCost
  removed : ∃ (m : Finset Q) (w g : Q → ℝ) (col : Q → κ),
    (m.card : ℝ) = p.b ∧ (∀ v ∈ m, w v ≤ p.k) ∧
    ∀ i, S.alphabet.pool.rates i = a i +
      ∑ v ∈ (m.filter fun v => g v ≤ p.Z) with col v = i, w v

end Record
end Smith

end Relative
