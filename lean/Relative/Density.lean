import Relative.LogMoment
import Relative.Removed
import Relative.Source

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Pattern
variable {Ω κ ι P : Type*} [Fintype κ] [Fintype ι]
  {s₀ s : Finset Ω} {B : κ → ι → ℝ} {X : Ω → ι → ℝ}
  {a a₀ : κ → ℝ} {H₀ K₀ U₀ Y₀ c₀ C₀ H K U Y c C : ℝ}

theorem log_density (h₀ : Comparison s₀ X B a₀ H₀ K₀ U₀ Y₀ c₀ C₀)
    (h : Comparison s X B a H K U Y c C)
    (r₀ : Room a₀ K₀ U₀) (r : Room a K U) (m : Finset P) (w g : P → ℝ)
    {Z k L b E : ℝ} {j : ℕ} (hk : 0 < k) (hb : (m.card : ℝ) ≤ exp Z)
    (hw : ∀ p ∈ m, 0 ≤ w p) (hu : ∀ p ∈ m, w p ≤ k * exp (-g p))
    (he : ∑ p ∈ m, w p ^ 2 ≤ E)
    (hY : Y = Y₀ * (k^j * exp (-b*L)))
    (ha : (∑ i, a₀ i) = (∑ i, a i) + ∑ p ∈ m with g p ≤ Z, w p) :
    |log ((s.card : ℝ) / s₀.card) - log (factor m w k L b j)| ≤
      logCost c C + logCost c₀ C₀ + (E+k) := by
  have h1 := abs_le.mp (h₀.log_count r₀)
  have h2 := abs_le.mp (h.log_count r)
  have hp := abs_le.mp (price_error m w g hk.le hb hw hu he)
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (h.realized r))
  have hn₀ : 0 < (s₀.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (h₀.realized r₀))
  rw [log_div hn.ne' hn₀.ne',log_factor _ _ hw hk,abs_le]
  rw [ha] at h1
  rw [hY,log_mul h₀.scale.ne' (by positivity),log_mul (by positivity) (exp_pos _).ne',
    log_pow,log_exp] at h2
  constructor <;> linarith

theorem from_log {x y D : ℝ} (hx : 0 < x) (hy : 0 < y) (h : |log x - log y| ≤ D) :
    exp (-D) * y ≤ x ∧ x ≤ exp D * y := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  constructor
  · rw [← log_le_log_iff (by positivity) hx,log_mul (exp_pos _).ne' hy.ne',log_exp]
    linarith
  · rw [← log_le_log_iff hx (by positivity),log_mul (exp_pos _).ne' hy.ne',log_exp]
    linarith

theorem density (h₀ : Comparison s₀ X B a₀ H₀ K₀ U₀ Y₀ c₀ C₀)
    (h : Comparison s X B a H K U Y c C)
    (r₀ : Room a₀ K₀ U₀) (r : Room a K U) (m : Finset P) (w g : P → ℝ)
    {Z k L b E : ℝ} {j : ℕ} (hk : 0 < k) (hb : (m.card : ℝ) ≤ exp Z)
    (hw : ∀ p ∈ m, 0 ≤ w p) (hu : ∀ p ∈ m, w p ≤ k * exp (-g p))
    (he : ∑ p ∈ m, w p ^ 2 ≤ E)
    (hY : Y = Y₀ * (k^j * exp (-b*L)))
    (ha : (∑ i, a₀ i) = (∑ i, a i) + ∑ p ∈ m with g p ≤ Z, w p)
    (event : Ω → Prop) (hs : s = s₀.filter event) :
    s.Nonempty ∧
    exp (-(logCost c C + logCost c₀ C₀ + (E+k))) * factor m w k L b j ≤ freq s₀ event ∧
    freq s₀ event ≤ exp (logCost c C + logCost c₀ C₀ + (E+k)) * factor m w k L b j := by
  rw [freq_eq,← hs]
  have h1 : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (h.realized r))
  have h2 : 0 < (s₀.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (h₀.realized r₀))
  exact ⟨h.realized r,from_log (div_pos h1 h2) (positive m w hw hk _ _ _)
    (log_density h₀ h r₀ r m w g hk hb hw hu he hY ha)⟩

end Pattern

end Relative
