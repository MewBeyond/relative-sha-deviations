import Relative.Threshold
import Relative.Reciprocal

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Family
variable {β Ω Γ κ ι Q : Type} [Fintype Γ] [Fintype κ]
    (D : Family β Ω Γ κ ι Q)
    (C : Constants) (i : β)

structure Allowed : Prop where
  bound : D.b i ≤ Scale.c₀ D.G.k D.G.L * √(D.T i * log (D.X i))
  norm : ∀ v ∈ D.places i, (D.norm v : ℝ) ≤ D.X i ^ D.A₀
  segment : ∀ v, v ∈ D.primes i ↔ D.g v ≤ D.Z i

def Segment (u : ℝ) (s : Finset Q) := ∀ v, v ∈ s ↔ D.g v ≤ u

/-- Fixed field Chebotarev in Mertens form, at a log-norm cutoff u. -/
structure PrimeTable (J : ℝ) : Prop where
  norms : ∀ v, 1 < D.norm v
  degree : D.BoundedFibres
  nn : 0 ≤ J
  classCost : ∀ c, J + D.G.α c*log D.G.k ≤ C.err
  primeCost : (∑ c, D.G.α c) + Fintype.card κ * J ≤ C.loss
  finite : ∀ u, 1 ≤ u → ∃ s, D.Segment u s
  harmonic : ∀ u, 1 ≤ u → ∀ s, D.Segment u s → ∀ c,
    |(∑ v ∈ s with D.colour v = c, D.w v) - D.G.α c * log u| ≤ J
  logarithmic : ∀ u, 1 ≤ u → ∀ s, D.Segment u s →
    ∑ v ∈ s, D.w v * D.g v ≤ J*u

namespace PrimeTable
variable {D C i} {J u : ℝ} {s : Finset Q} (h : D.PrimeTable C J)
include h

theorem sum_error (hu : 1 ≤ u) (hs : D.Segment u s) :
    |(∑ v ∈ s, D.w v) - (∑ c, D.G.α c) * log u| ≤ Fintype.card κ * J := by
  rw [← sum_fiberwise s D.colour D.w,sum_mul,← sum_sub_distrib,
    ← card_univ,← nsmul_eq_mul,← sum_const]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => h.harmonic _ hu _ hs c)

theorem small (ht : exp 1 ≤ D.T i) (s : Finset Q) (hs : ∀ v ∈ s, D.g v ≤ D.T i) :
    ∑ v ∈ s, D.w v ≤ C.loss * log (D.T i) := by
  have ht' := (one_le_exp_iff.mpr zero_le_one).trans ht
  obtain ⟨a,ha⟩ := h.finite _ ht'
  have hu := (le_log_iff_exp_le (zero_lt_one.trans_le ht')).mpr ht
  have he := (abs_le.mp (h.sum_error ht' ha)).2
  have hj : 0 ≤ Fintype.card κ * J := mul_nonneg (Nat.cast_nonneg _) h.nn
  have hh := mul_le_mul_of_nonneg_right h.primeCost (zero_le_one.trans hu)
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (show s ⊆ a from fun v hv => (ha v).mpr (hs v hv)) (fun v _ _ => (D.weights v).1)) ?_
  linarith [le_mul_of_one_le_right hj hu]

theorem prescribed (a : D.Allowed i) (hx : 1 < D.X i) (hz : 1 ≤ D.Z i)
    (ht : exp 1 ≤ D.T i) : D.Prescription C i := by
  refine ⟨hx,a.bound,a.norm,h.norms,a.segment,?_,h.small ht⟩
  intro c
  have hb := h.harmonic _ hz _ a.segment c
  have he : log (D.Z i) = D.T i - log D.G.k :=
    log_div (log_pos hx).ne' D.G.k_pos.ne'
  rw [he,abs_le] at hb
  unfold full
  apply abs_le.mpr
  have hn := mul_nonneg (D.G.α_pos c).le (log_nonneg D.G.k_one)
  constructor <;> linarith [h.classCost c]

end PrimeTable
end Family

end Relative
