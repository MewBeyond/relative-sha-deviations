import Relative.Settings

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ]
    (D : Family β Ω Γ κ ι Q)
    (C : Constants) (i : β)

/-- The allowed pattern and classical one-prime bounds at the base cutoff.
No count of characters is supplied. -/
structure Prescription : Prop where
  Xgt : 1 < D.X i
  bound : D.b i ≤ Scale.c₀ D.G.k D.G.L * √(D.T i * log (D.X i))
  norm : ∀ v ∈ D.places i, (D.norm v : ℝ) ≤ D.X i ^ D.A₀
  positive : ∀ v, 1 < D.norm v
  segment : ∀ v, v ∈ D.primes i ↔ D.g v ≤ D.Z i
  mertens : ∀ c, |D.full i c - D.G.α c*D.T i| ≤ C.err
  small : ∀ s : Finset Q, (∀ v ∈ s, D.g v ≤ D.T i) →
    ∑ v ∈ s, D.w v ≤ C.loss * log (D.T i)

namespace Prescription
variable {D C i} (h : D.Prescription C i)
include h

omit [Fintype κ] in
theorem anchor : exp (D.T i) = log (D.X i) := exp_log (log_pos h.Xgt)

omit [Fintype κ] in
theorem normBound (v) (hv : v ∈ D.places i) : D.g v ≤ D.A₀ * exp (D.T i) := by
  have hx := zero_lt_one.trans h.Xgt
  have he := log_le_log (by exact_mod_cast Nat.zero_lt_of_lt (h.positive v)) (h.norm v hv)
  rw [log_rpow hx] at he
  rw [h.anchor]
  exact he

omit [Fintype κ] in
theorem range {z : ℝ} (ht : 16 ≤ D.T i) (hz : D.Z i ≤ 2*z) (hu : z ≤ D.Z i) :
    Scale.Range D.G.k D.G.L (D.b i) (D.T i) (D.Z i) z := by
  refine ⟨D.G.k_one,D.G.L_pos.le,Nat.cast_nonneg _,ht,?_,?_,hz,hu⟩
  · rw [h.anchor,mul_comm (log _)]
    exact h.bound
  rw [h.anchor]; rfl

omit [Fintype κ] in
theorem mainRange (ht : 16 ≤ D.T i) :
    Scale.Range D.G.k D.G.L (D.b i) (D.T i) (D.Z i) (D.Z i) :=
  h.range ht (le_mul_of_one_le_left (div_nonneg (log_pos h.Xgt).le D.G.k_pos.le)
    (by norm_num)) le_rfl

omit [Fintype κ] in
theorem rates :
    PrimeRates Q (D.a i) D.G.α (D.T i) D.G.k (D.b i) (D.Z i) C.err C.loss :=
  ⟨C.error,C.mertens,D.places i,D.w,D.g,D.colour,D.full i,rfl,
    fun v _ => (D.weights v).1,fun v _ => (D.weights v).2,
    h.small _ (fun _ hv => (mem_filter.mp hv).2),h.mertens,D.loss h.segment⟩

omit [Fintype κ] in
theorem estimate (ht : 16 ≤ D.T i) :
    Mertens (D.a i) D.G.α (D.T i) (C.err+D.G.k) C.loss :=
  h.rates.estimate (h.mainRange ht)

omit [Fintype κ] in
theorem drift (ht : 16 ≤ D.T i) : Drift (D.a i) D.G.α (D.T i) (D.drift C) :=
  (h.estimate ht).drift

theorem band (ht : 16 ≤ D.T i) (hd : 2 * D.G.A * D.drift C ≤ √(D.T i)) (c : κ) :
    Pois.Band D.G.A (√(D.T i)) (D.a i c) :=
  band_drift (h.drift ht) (by linarith) D.G.A_one
    (fun j => (D.G.bands j).1) (fun j => (D.G.bands j).2) hd c

end Prescription
end Family

end Relative
