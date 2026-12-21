import Relative.TiltedSums

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Pois

theorem retain {κ : Type*} [Fintype κ] {a : κ → ℝ} (ha : ∀ i, 0 ≤ a i) {K : ℝ}
    (hk : 0 < K) (h : 2 * ∑ i, a i ≤ K) :
    ∃ W : Finset (κ → ℕ), (∀ n ∈ W, (total n : ℝ) ≤ K) ∧
      (1/4 : ℝ) ≤ ∑ n ∈ W, mass a n := by
  obtain ⟨W,hw,he⟩ := truncated ha hk h
  refine ⟨W,hw,?_⟩
  simp_rw [factor,← mul_sum]
  rw [exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  linarith

end Pois

/-- A total count cutoff with room for every permitted tilt. -/
structure Room {κ : Type*} [Fintype κ] (a : κ → ℝ) (K U : ℝ) : Prop where
  pos : 0 < K
  tilt : 1 ≤ U
  cap : 2 * U * (∑ i, a i) ≤ K

namespace Comparison
variable {Ω κ ι : Type*} [Fintype κ] [Fintype ι]
    {s : Finset Ω} {X : Ω → ι → ℝ} {B : κ → ι → ℝ} {a : κ → ℝ}
    {H K U Y c C : ℝ} (h : Comparison s X B a H K U Y c C)

variable (r : Room a K U)
include h r

theorem exp_total (t : ι → ℝ) (cap : ∀ i, exp (test B t i) ≤ U) :
    Y * (c/4) * exp ((∑ i, tilt B a t i) - l1 t * H) ≤ ∑ w ∈ s, expo (X w) t ∧
    (∑ w ∈ s, expo (X w) t) ≤ Y * (2*C) * exp ((∑ i, tilt B a t i) + l1 t * H) := by
  have hn := tilt_nn B a t h.rates
  have hk : 2 * ∑ i, tilt B a t i ≤ K := by
    linarith [r.cap,tilt_total B a t cap h.rates]
  obtain ⟨W,hw,hq⟩ := Pois.retain hn r.pos hk
  have hl := h.tilted_lower t (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => zero_le_one) W hw (fun _ _ _ _ => le_rfl)
  have hu := h.tilted_upper t cap (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ _ _ => le_rfl) (D := 1)
    (fun V => by simpa only [mul_one] using Pois.mass_sum hn V)
  simp only [markedSum,mul_one] at hu hl
  have hy := h.scale
  have hc := h.lo
  have hC := h.hi
  constructor
  · apply le_trans _ hl
    have he := mul_le_mul_of_nonneg_left hq (show
      0 ≤ Y*c*exp ((∑ i, tilt B a t i)-l1 t*H) by positivity)
    linarith only [he]
  · apply hu.trans
    have he : exp (l1 t * H) ≤ exp ((∑ i, tilt B a t i)+l1 t * H) :=
      exp_le_exp.mpr (le_add_of_nonneg_left (sum_nonneg fun i _ => hn i))
    linarith only [mul_le_mul_of_nonneg_left he (mul_pos hy hC).le]

theorem field_count :
    Y * (c/4) * exp (∑ i, a i) ≤ (s.card : ℝ) ∧
    (s.card : ℝ) ≤ Y * (2*C) * exp (∑ i, a i) := by
  simpa [expo,l1] using h.exp_total r 0 (fun i => by simpa using r.tilt)

theorem realized : s.Nonempty := by
  have hc := h.lo
  have hy := h.scale
  have hh := h.field_count r
  have he : 0 < (s.card : ℝ) := lt_of_lt_of_le (by positivity) hh.1
  exact card_pos.mp (Nat.cast_pos.mp he)

end Comparison

end Relative
