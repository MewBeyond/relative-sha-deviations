import Relative.Slice

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω κ ι : Type*} [Fintype κ] [Fintype ι]
    {s : Finset Ω} {X : Ω → ι → ℝ} {B : κ → ι → ℝ} {a : κ → ℝ}
    {H K U Y c C : ℝ} {t y : ι → ℝ} {F : ℝ}

variable {I : Finset κ} {L A R D J : ℝ}

def ballTest (y : ι → ℝ) (J : ℝ) (x : ι → ℝ) := dist x y ≤ J

def windowLo (B : κ → ι → ℝ) (c C F H J A L D : ℝ) :=
  prefLo c C F H * (Pivot.low B A L D * exp (-(F*J)))

def windowHi (B : κ → ι → ℝ) (c C F H J A L : ℝ) :=
  prefHi c C F H * (2 * Pivot.high B A L (H+J) * exp (F*J))

def windowRate (B : κ → ι → ℝ) (a : κ → ℝ) (t y : ι → ℝ) (R : ℝ) :=
  exp (lap B a t - pair t y) / R ^ dimension B

theorem windowLo_pos (B : κ → ι → ℝ) (hc : 0 < c) (hC : 0 < C)
    (hA : 1 ≤ A) (F H J L D) : 0 < windowLo B c C F H J A L D :=
  mul_pos (prefLo_pos hc hC _ _) (mul_pos (Pivot.low_pos B hA _ _) (exp_pos _))

omit [Fintype ι] in
theorem windowHi_pos (B : κ → ι → ℝ) (hc : 0 < c) (hC : 0 < C)
    (hA : 1 ≤ A) (F H J L) : 0 < windowHi B c C F H J A L :=
  mul_pos (prefHi_pos hc hC _ _) (mul_pos (mul_pos zero_lt_two (Pivot.high_pos B hA _ _))
    (exp_pos _))

namespace Comparison
variable (h : Comparison s X B a H K U Y c C) (v : Slice B a t K U F A R) (p : Pivot B I L)
include h v p

theorem window_lower (hj : H + width B ≤ J) (hr : 2*A*Pivot.budget B L D ≤ R)
    (hy : y ∈ LinearMap.range (project B)) (hd : dist y (centre B a t) ≤ D * R) :
    windowLo B c C F H J A L D * windowRate B a t y R ≤
      freq s (ballTest y J ∘ X) := by
  obtain ⟨W,hw,hm⟩ := p.lower v.band hy hd v.one v.scale hr v.size
  have hx := v.pos
  have hl := Pivot.low_pos B v.one L D
  have he : ∀ n ∈ W, ∀ x, dist x (grid B n) ≤ H →
      exp (-(F*J)) ≤ weight t y (ballTest y J) x := by
    intro n hn x he
    have hc := (dist_triangle x (grid B n) y).trans
      ((add_le_add he (hw n hn).1).trans hj)
    rw [weight,flag_eq (show ballTest y J x from hc),mul_one,exp_le_exp]
    exact (abs_le.mp (pair_dist t v.bounded (by rw [dist_comm]; exact hc))).1
  apply le_trans _ (h.event_lower v.room v.bounded y _ W (fun n hn => (hw n hn).2)
    (exp_pos _).le (by positivity) hm he)
  unfold windowLo windowRate
  exact le_of_eq (by ring)

theorem window_upper (y : ι → ℝ) (hj : 0 ≤ J) :
    freq s (ballTest y J ∘ X) ≤ windowHi B c C F H J A L * windowRate B a t y R := by
  let g (n : κ → ℕ) := exp (F*J) * flag (dist (grid B n) y ≤ H + J)
  have ht (x) : weight t y (ballTest y J) x ≤ exp (F*J) := by
    by_cases hx : ballTest y J x
    · rw [weight,flag_eq hx,mul_one,exp_le_exp]
      exact (abs_le.mp (pair_dist t v.bounded (by rw [dist_comm]; exact hx))).2
    rw [weight,flag_off hx,mul_zero]
    exact (exp_pos _).le
  have hg (n) : 0 ≤ g n := mul_nonneg (exp_pos _).le (flag_nn _)
  have hc n x (hx : dist x (grid B n) ≤ H) : weight t y (ballTest y J) x ≤ g n := by
    by_cases hi : ballTest y J x
    · rw [dist_comm] at hx
      have he : dist (grid B n) y ≤ H+J := (dist_triangle _ x _).trans (add_le_add hx hi)
      simpa only [g,flag_eq he,mul_one] using ht x
    rw [weight,flag_off hi,mul_zero]
    exact hg n
  have hm (W : Finset (κ → ℕ)) :
      ∑ n ∈ W, Pois.mass (tilt B a t) n * g n ≤
        Pivot.high B A L (H+J) / R ^ dimension B * exp (F*J) := by
    have hh := p.upper v.band v.scale v.large
      (W := W.filter (fun n => dist (grid B n) y ≤ H+J)) (y := y) (H := H+J)
      (fun _ hn => (mem_filter.mp hn).2)
    apply le_trans _ (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
    rw [sum_mul,sum_filter]
    exact le_of_eq (sum_congr rfl fun n _ => by simp [g,flag,mul_ite])
  have hh := p.exceptional v.band v.scale v.large (add_nonneg h.radius hj)
  have hp := Pivot.high_pos B v.one L (H+J)
  have hr := v.pos
  apply (h.event_upper v.room v.bounded v.cap y _ g (exp_pos _).le
    (by positivity) ht hg hc hm hh).trans
  unfold windowHi windowRate
  exact le_of_eq (by ring)

theorem window (hj : H + width B ≤ J) (hr : 2*A*Pivot.budget B L D ≤ R)
    (hy : y ∈ LinearMap.range (project B)) (hd : dist y (centre B a t) ≤ D * R) :
    windowLo B c C F H J A L D * windowRate B a t y R ≤ freq s (ballTest y J ∘ X) ∧
    freq s (ballTest y J ∘ X) ≤ windowHi B c C F H J A L * windowRate B a t y R :=
  ⟨h.window_lower v p hj hr hy hd, h.window_upper v p y ((add_nonneg h.radius (width_nn B)).trans hj)⟩

end Comparison

end Relative
