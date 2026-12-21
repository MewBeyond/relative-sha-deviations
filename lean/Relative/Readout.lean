import Relative.Observables
import Relative.Counting

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Sheet
open Cohomology

variable {P Q κ F χ ι : Type*} [AddCommGroup F] [Fintype κ]
    (A : Letters P Q κ F) (B : κ → ι → ℝ)

theorem grid_count (s : Finset P) (i : ι) :
    grid B (A.pool.count s) i = ∑ p ∈ s, B (A.color p) i := by
  rw [grid,project_apply,← sum_fiberwise s A.color (fun p => B (A.color p) i)]
  refine sum_congr rfl fun c _ => ?_
  rw [← nsmul_eq_mul]
  change (s.filter (fun p => A.color p = c)).card • B c i = _
  rw [← sum_const]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

/-- Relate the local groups to the letters, prime by prime.
The budget concerns fixed groups on the base and the finite set S. -/
def Arithmetic (l : ℕ) (s : Finset P) (i : ι) (u r H : ℝ) : Prop :=
  ∃ (E : Descent) (S : Finset E.places) (cap : E.places → ℕ) (place : P → E.places),
    E.Laws l ∧ E.Observable l u ∧ r = E.r ∧
    S ⊆ E.finiteSet ∧ (∀ y ∈ S, v l (E.data y).defect ≤ cap y) ∧
    Set.BijOn place ↑s ↑(E.finiteSet \ S) ∧
    (∀ p ∈ s, (v l (E.data (place p)).defect : ℝ) = B (A.color p) i) ∧
    (E.budget l : ℝ) + ∑ x ∈ S, (cap x : ℝ) ≤ H

variable {A B}

theorem Arithmetic.coordinate {l : ℕ} {s : Finset P} {i : ι} {u r H : ℝ}
    (h : Arithmetic A B l s i u r H) :
    |u + r - grid B (A.pool.count s) i| ≤ H := by
  obtain ⟨E,S,cap,j,h₁,h₂,rfl,hs,hc,hj,hg,hb⟩ := h
  have ht := h₂.comparison h₁ S (fun x => v l (E.data x).defect) cap hs hc (fun _ _ => rfl)
  have he : (∑ p ∈ s, B (A.color p) i) =
      ∑ x ∈ E.finiteSet \ S, (v l (E.data x).defect : ℝ) := by
    exact sum_bij (fun p _ => j p) (fun p hp => hj.mapsTo hp)
      (fun _ hx _ hy hxy => hj.injOn hx hy hxy)
      (fun y hy => by
        obtain ⟨x,hx,e⟩ := hj.surjOn hy
        exact ⟨x,hx,e⟩) (fun p hp => (hg p hp).symm)
  rw [grid_count,he]
  exact ht.trans hb

variable [Fintype ι]

theorem readout (S : Sheet P Q κ F χ) (X r : χ → ι → ℝ) {H : ℝ} (hH : 0 ≤ H) (l : ℕ)
    (h : ∀ x ∈ S.chars, ∀ i, Arithmetic S.A B l (S.support x) i (X x i) (r x i) H) :
    S.close B (X+r) H := by
  intro x hx
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg hH]
  intro i
  rw [Real.norm_eq_abs]
  exact (h x hx i).coordinate

end Sheet

end Relative
