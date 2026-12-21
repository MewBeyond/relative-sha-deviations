import Relative.Readout

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

open Cohomology

/-- One tag per variety, with a separate tag for the full quadratic variant. -/
inductive Kind
  | Z | fullTwo | U | D | Y

/-- Literal readings on the groups before applying any comparison. -/
def Reading (E : Descent) (l : ℕ) (k : Kind) (u : ℝ) : Prop :=
  match k with
  | .Z => u = E.Z l
  | .fullTwo => l = 2 ∧ ∃ j : E.Two, j.Laws ∧ u = v 2 j.M
  | .U => Finite E.loc.ker ∧ u = E.U l
  | .D => ∃ (P : E.Isogeny) (K : P.Kummer l), P.Laws l K ∧ u = P.D l
  | .Y => ∃ (P : E.Isogeny) (K : P.Kummer l), P.Laws l K ∧ u = P.Y l

theorem Reading.observable {E : Descent} {l : ℕ} {k : Kind} {u : ℝ}
    (h : Reading E l k u) : E.Observable l u := by
  cases k <;> unfold Reading at h
  · rw [h]; exact .fixed
  · obtain ⟨he,j,hj,rfl⟩ := h
    exact .two he j hj
  · obtain ⟨hf,rfl⟩ := h
    exact .inv hf
  · obtain ⟨P,K,hp,rfl⟩ := h
    exact .coker P K hp
  obtain ⟨P,K,hp,rfl⟩ := h
  exact .order P K hp

namespace Sheet
variable {P Q κ F ι : Type*} [AddCommGroup F] (A : Letters P Q κ F)
    (B : κ → ι → ℝ) (l : ℕ) (s : Finset P) (i : ι) (k : Kind) (u r H : ℝ)

def Groups : Prop :=
  ∃ (E : Descent) (S : Finset E.places) (cap : E.places → ℕ) (place : P → E.places),
    E.Laws l ∧ Reading E l k u ∧ r = E.r ∧
    S ⊆ E.finiteSet ∧ (∀ y ∈ S, v l (E.data y).defect ≤ cap y) ∧
    Set.BijOn place ↑s ↑(E.finiteSet \ S) ∧
    (∀ p ∈ s, (v l (E.data (place p)).defect : ℝ) = B (A.color p) i) ∧
    (E.budget l : ℝ) + ∑ x ∈ S, (cap x : ℝ) ≤ H

variable {A B l s i k u r H}

theorem Groups.arithmetic (h : Groups A B l s i k u r H) : Arithmetic A B l s i u r H := by
  obtain ⟨E,S,c,p,he,hr,t⟩ := h
  exact ⟨E,S,c,p,he,hr.observable,t⟩

end Sheet

end Relative
