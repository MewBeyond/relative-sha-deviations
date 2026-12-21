import Relative.ClassLaplace
import Relative.RankProof

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {Ω κ ι : Type*} [Fintype κ] [Fintype ι]
    {s : Finset Ω} {X : Ω → ι → ℝ} {B : κ → ι → ℝ} {a : κ → ℝ}
    {H K U Y c C : ℝ} {t y : ι → ℝ} {F : ℝ}

variable {r : Ω → ι → ℝ} {T b M d E J V W : ℝ} {α : κ → ℝ}

namespace Comparison

theorem fixed_mgf (h : Comparison s X B a H K U Y c C) (room : Room a K U)
    (m : Mertens a α T V 0) (ht : l1 t ≤ F)
    (hb : ∀ i, ‖B i‖ ≤ J) (hu : exp (F*J) ≤ U) :
    |logMoment s X t - T * lap B α t| ≤
      logCost c C+F*H + Fintype.card κ * (V*(U+1)) := by
  apply (abs_sub_le _ (lap B a t) _).trans
  apply add_le_add (h.compact_log_mgf room ht hb hu)
  simpa only [zero_mul,add_zero] using
    m.lap (zero_le_one.trans room.tilt) (tilt_cap ht hb hu)

def rankCost (c C F H U E M d V W b₀ : ℝ) (N : ℕ) :=
  let D := logCost c C+2*F*H
  D + (2*F/d)*((U+2)*E+3*D+M*b₀+4*M*d^2) + N * (V+4*W)*(U+1)

theorem rank_mgf (h : Comparison s (X+r) B a H K U Y c C) (room : Room a K U)
    (m : Mertens a α T V W)
    (g : RankMoments s r T b M d) (hf : 1 ≤ F) (ht : l1 t ≤ F)
    (hb : ∀ i, ‖B i‖ ≤ J) (hu : exp (2*F*J) ≤ U) (ha : ∑ i, a i ≤ E*T)
    (hq : 4*F ≤ d*log T) (ht' : 2 ≤ T) {b₀ : ℝ} (he : b ≤ b₀*T) :
    |logMoment s X t - T * lap B α t| ≤
      rankCost c C F H U E M d V W b₀ (Fintype.card κ) * T / log T := by
  have h1 := h.uncorrected room g hf ht hb hu ha hq
  have hf' : 0 ≤ F := zero_le_one.trans hf
  have hw : 0 ≤ logCost c C+2*F*H :=
    add_nonneg (logCost_nn _ _) (mul_nonneg (by positivity) h.radius)
  have h2 := loss_cap (D := (U+2)*E) ht' g.pos hf g.nn hw he
  have h3 := m.compact g.time (zero_le_one.trans room.tilt)
    (tilt_cap (show l1 t ≤ 2*F by linarith) hb hu)
  apply (abs_sub_le _ (lap B a t) _).trans
  exact (add_le_add (h1.trans h2) h3).trans_eq (by unfold rankCost; ring)

end Comparison

end Relative
