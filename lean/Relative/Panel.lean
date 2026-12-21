import Relative.Comparison

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- Parameters shared by all tuples. Only b, T, Z and α need vary.
Here α is a common lower bound for the reduced Poisson rates. -/
structure Panel where
  k : ℝ
  L : ℝ
  b : ℝ
  T : ℝ
  Z : ℝ
  α : ℝ
  D : ℝ
  G : ℝ
  M : ℝ
  O : ℝ
  H : ℝ
  J : ℝ
  U : ℝ
  E : ℝ
  l₁ : ℝ
  l₂ : ℝ

namespace Panel
variable (p : Panel)

def scale := star (p.b*p.L) p.Z p.Z
def price := exp (-p.O) * (p.l₁ / (2 * exp (p.D*p.G)))
def cost (κ : Type*) [Fintype κ] := p.M * (16 * (Fintype.card κ : ℝ) * p.l₂ + 2)
def capacity := p.D * p.α
def width := p.H + p.J

structure Valid : Prop where
  lower : 0 < p.l₁
  upper : 0 ≤ p.l₂
  classBound : 0 < p.M
  radius : 0 ≤ p.H
  col : 0 ≤ p.J
  tilt : 0 ≤ p.U
  rate : 0 ≤ p.E
  time : 288 * (p.U*p.E + 1) ≤ p.T
  large : Scale.Large p.k p.L p.T

variable {p}

theorem Valid.price_pos (h : p.Valid) : 0 < p.price := by
  have := h.lower
  unfold price
  positivity

theorem Valid.cost_pos (κ : Type*) [Fintype κ] (h : p.Valid) : 0 < p.cost κ := by
  have := h.upper
  have := h.classBound
  unfold cost
  positivity

end Panel

namespace Sheet
variable {P Q κ F χ ι : Type*} [AddCommGroup F] [Fintype κ] [Fintype ι]
    {S : Sheet P Q κ F χ} {B : κ → ι → ℝ} {X : χ → ι → ℝ}
    {p : Panel} {a : κ → ℝ}

/-- Inputs to the finite estimates for one tuple. -/
structure Inputs (S : Sheet P Q κ F χ) (X : χ → ι → ℝ) (B : κ → ι → ℝ)
    (a : κ → ℝ) (p : Panel) : Prop where
  range : Scale.Range p.k p.L p.b p.T p.Z S.z
  cutoff : p.Z - S.z ≤ p.O
  ideles : S.CFT p.M
  rates : S.A.pool.rates = a
  budget : ∑ i, a i ≤ p.E * p.T
  shells : S.A.Shells (Scale.cut p.L p.b p.T) S.z (p.b * p.L) p.l₁ p.l₂
  small : ∃ V, S.A.Reserve V S.z p.α p.D p.G
  readout : S.close B X p.H
  columns : ∀ c, ‖B c‖ ≤ p.J

variable [Nonempty κ]

theorem upper_cost (q : p.Valid) (h : S.Inputs X B a p) {D : ℝ}
    (hd : 0 ≤ D) (ht : 288 * (p.U*p.E + (D+1)) ≤ p.T)
    (f : (ι → ℝ) → ℝ) (g : (κ → ℕ) → ℝ) (u : κ → ℝ) (R Y : ℝ)
    (env : Envelope B f p.width p.U R u) (hg : ∀ n, 0 ≤ g n)
    (he : ∀ n x, dist x (grid B n) ≤ p.width → f x ≤ g n)
    (hY : ∀ W : Finset (κ → ℕ), ∑ n ∈ W, coeff a n * g n ≤ Y) :
    ∑ x ∈ S.chars, f (X x) ≤ p.scale * p.cost κ * (Y + R*exp (-D*p.T)) := by
  have hr := h.range
  have e := q.large
  have hz := hr.origin.1
  have hy : 0 < p.scale := star_pos hz _ _
  have hj := h.columns
  have hb : p.H ≤ p.width := le_add_of_nonneg_right q.col
  have ha : 0 ≤ Y := by simpa using hY ∅
  have hm := q.classBound.le
  have hnn := q.upper
  have hl := good_upper h.ideles hm hr e h.shells hnn h.readout hj f g hg he
    (Y := Y) (by rw [h.rates]; exact hY)
  have h' := other_tiny h.ideles hm hr e hd q.rate q.tilt ht
    (by rw [h.rates]; exact h.budget) h.readout (env.shrink hb)
  refine (h.ideles.split_sum _ _ (fun x => env.nn (X x))).trans ((add_le_add hl h').trans ?_)
  let r := star (p.b*p.L) p.Z S.z
  let N := 16 * (Fintype.card κ : ℝ) * p.l₂
  have hN : 0 ≤ N := by unfold N; positivity
  have hR := mul_nonneg env.positive (exp_pos (-D*p.T)).le
  have hs : r ≤ p.scale := star_mono hz hr.upper
  calc
    _ = r * p.M * (N*Y + 2*(R*exp (-D*p.T))) := by unfold N r; ring
    _ ≤ p.scale * p.M * (N*Y + 2*(R*exp (-D*p.T))) := by gcongr
    _ ≤ p.scale * p.M * ((N+2)*(Y+R*exp (-D*p.T))) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hy.le hm)
      nlinarith [mul_nonneg hN hR]
    _ = _ := by unfold N Panel.cost; ring

theorem compare (q : p.Valid) (h : S.Inputs X B a p) :
    Comparison S.chars X B a p.width p.capacity p.U p.scale p.price (p.cost κ) := by
  have hr := h.range
  have e := q.large
  have hz := hr.origin.1
  have hy : 0 < p.scale := star_pos hz _ _
  have hn : ∀ i, 0 ≤ a i := h.rates ▸ S.A.pool.rates_nn
  have hj := h.columns
  have hb : p.H ≤ p.width := le_add_of_nonneg_right q.col
  refine ⟨q.radius.trans hb,hy,q.price_pos,q.cost_pos κ,hn,?_,?_⟩
  · intro f g hf hg W hw he
    obtain ⟨V,r⟩ := h.small
    have hl := lower h.ideles hr e h.shells q.lower r h.readout hj f g hg hf W hw he
    rw [h.rates] at hl
    apply le_trans _ hl
    unfold Panel.price Panel.scale
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun n _ => mul_nonneg (coeff_nonneg hn n) (hg n)))
    exact mul_le_mul_of_nonneg_right (star_floor hz h.cutoff) (by have := q.lower; positivity)
  · intro f g u R Y env hg he hY
    simpa only [neg_zero,zero_mul,exp_zero,mul_one] using
      upper_cost q h (D := 0) le_rfl (by simpa using q.time) f g u R Y env hg he hY

end Sheet

end Relative
