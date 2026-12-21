import Relative.Prescription
import Relative.Speeds

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ]
    (D : Family β Ω Γ κ ι Q)
    (C : Constants) (F G : ℝ) (i : β)

/-- All the purely numerical eventual conditions. -/
structure Threshold : Prop where
  time : 16 ≤ D.T i
  much : 288 * (C.U F*D.E+1) ≤ D.T i
  large : Scale.Large D.G.k D.G.L (D.T i)
  conductor : 2*C.O ≤ D.Z i
  drift : 2 * D.G.A * D.drift C ≤ √(D.T i)
  room : 2 * D.G.A * G ≤ D.T i
  slice : 2 * (D.G.A * C.U F) ≤ √(D.T i)
  smith : 2 * log D.G.k ≤ D.T i

variable {D C F G i} {f : Filter β}

omit [Fintype Γ] [Fintype κ] in
theorem time_top (h : Tendsto D.X f atTop) : Tendsto D.T f atTop := log_top (log_top h)

omit [Fintype Γ] [Fintype κ] in
theorem cutoff_top (h : Tendsto D.X f atTop) : Tendsto D.Z f atTop :=
  (log_top h).atTop_div_const D.G.k_pos

theorem threshold (h : Tendsto D.X f atTop) (C : Constants) (F G : ℝ) :
    ∀ᶠ i in f, D.Threshold C F G i := by
  have t := time_top h
  have r := root_top t
  filter_upwards [t.eventually (eventually_ge_atTop 16),
    t.eventually (eventually_ge_atTop (288 * (C.U F*D.E+1))),
    t.eventually (eventually_ge_atTop (16 / Scale.c₀ D.G.k D.G.L)),
    t.eventually (eventually_ge_atTop
      (576 * D.G.k * Scale.C₀ D.G.L * Scale.c₀ D.G.k D.G.L)),
    (cutoff_top h).eventually (eventually_ge_atTop (2*C.O)),
    r.eventually (eventually_ge_atTop (2*D.G.A*D.drift C)),
    t.eventually (eventually_ge_atTop (2*D.G.A*G)),
    r.eventually (eventually_ge_atTop (2*(D.G.A*C.U F))),
    t.eventually (eventually_ge_atTop (2*log D.G.k))]
    with i ht hm hs hu ho hd he hr hv
  exact ⟨ht,hm,⟨hs,hu⟩,ho,hd,he,hr,hv⟩

namespace Threshold
variable (h : D.Threshold C F G i)
include h

theorem valid : (D.panel C F G i).Valid :=
  ⟨C.lower,C.upper,C.classPos,C.fixed,C.col,(exp_pos _).le,D.E_pos.le,h.much,h.large⟩

theorem pos : 0 < D.T i := by linarith [h.time]

theorem bands (p : D.Prescription C i) (c : κ) :
    Pois.Band D.G.A (√(D.T i)) (D.a i c) := p.band h.time h.drift c

theorem full (p : D.Prescription C i) (c : κ) :
    D.T i/(2*D.G.A) + G ≤ D.a i c := by
  have ht := (h.bands p c).lower
  rw [sq_sqrt h.pos.le] at ht
  have := D.G.A_pos
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith [h.room]

theorem total (p : D.Prescription C i) : ∑ j, D.a i j ≤ D.E*D.T i :=
  band_total (h.bands p) h.pos.le

theorem reserve (p : D.Prescription C i) (hf : 1 ≤ F) :
    Room (D.a i) (D.panel C F G i).capacity (C.U F) := by
  rw [D.capacity]
  have := D.E_pos
  have := h.pos
  have hn : 0 < C.U F := exp_pos _
  refine ⟨by positivity,C.U_one hf,?_⟩
  rw [mul_assoc (2*C.U F)]
  exact mul_le_mul_of_nonneg_left (h.total p) (by positivity)

end Threshold
end Family

end Relative
