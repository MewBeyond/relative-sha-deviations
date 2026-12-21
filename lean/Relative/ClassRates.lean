import Relative.Rates
import Relative.Configuration

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {a α : κ → ℝ} {T M : ℝ}

/-- One-prime Mertens for the full alphabet, ordinary prime-ideal
Mertens up to exp T, and the identity deleting the prescribed primes. -/
structure PrimeRates (P : Type*) (a α : κ → ℝ) (T k b Z E J : ℝ) : Prop where
  fixed : 0 ≤ E
  prime : 0 ≤ J
  all : ∃ (m : Finset P) (w g : P → ℝ) (col : P → κ) (a₀ : κ → ℝ),
    (m.card:ℝ) = b ∧
    (∀ v ∈ m, 0 ≤ w v) ∧
    (∀ v ∈ m, w v ≤ k * exp (-g v)) ∧
    (∑ v ∈ m with g v ≤ T, w v ≤ J * log T) ∧
    (∀ i, |a₀ i - α i*T| ≤ E) ∧
    ∀ i, a₀ i = a i + ∑ v ∈ (m.filter fun v => g v ≤ Z) with col v = i, w v

namespace PrimeRates
variable {P : Type*} {k L b Z E J z : ℝ}
    (h : PrimeRates P a α T k b Z E J)

include h
omit [Fintype κ] in
theorem estimate (s : Scale.Range k L b T Z z) : Mertens a α T (E+k) J := by
  refine ⟨add_nonneg h.fixed s.kp.le,h.prime,by linarith [s.time],?_⟩
  obtain ⟨m,w,g,col,a₀,hm,hw,hu,hj,hx,he⟩ := h.all
  intro i
  have hv := Pattern.small_loss m w g s hm hw hu hj (hx i)
    ((filter_subset _ _).trans (filter_subset _ _)) (he i)
  linarith

omit [Fintype κ] in
theorem fixed_rates (hb : b = 0) (ht : 1 ≤ T) : Mertens a α T E 0 := by
  obtain ⟨m,w,g,col,a₀,hm,_,_,_,hx,he⟩ := h.all
  rw [hb,Nat.cast_eq_zero,card_eq_zero] at hm
  refine ⟨h.fixed,le_rfl,ht,fun i => ?_⟩
  have hi : a₀ i = a i := by simpa [hm] using he i
  simpa [hi] using hx i

end PrimeRates

/- Repetitions of each column are indexed by the elements of its class. -/
variable {Γ : Type*} [Fintype Γ]

def classRate (cl : Γ → κ) (u : ℝ) (i : κ) := u * #{γ | cl γ = i}

theorem class_sum (cl : Γ → κ) (u : ℝ) (v : κ → ℝ) :
    ∑ i, classRate cl u i * v i = ∑ γ, u * v (cl γ) := by
  rw [← sum_fiberwise univ cl (fun γ => u * v (cl γ))]
  refine sum_congr rfl fun i _ => ?_
  rw [classRate,mul_right_comm,mul_comm _ (_:ℝ),← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun γ hγ => by rw [(mem_filter.mp hγ).2]

omit [Fintype κ] in
theorem class_pos (cl : Γ → κ) (hp : Function.Surjective cl)
    {u : ℝ} (hu : 0 < u) (i) : 0 < classRate cl u i := by
  obtain ⟨γ,hγ⟩ := hp i
  exact mul_pos hu (Nat.cast_pos.mpr (card_pos.mpr ⟨γ,mem_filter.mpr ⟨mem_univ _,hγ⟩⟩))

end Relative
