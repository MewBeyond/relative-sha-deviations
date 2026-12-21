import Relative.SmallPrimes

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

namespace Letters
variable {P Q κ F : Type*} [AddCommGroup F] (A : Letters P Q κ F)

open Completion

/-- Reindex the cyclotomic Kummer subgroup and nonzero local marks by
initial segments. Each scalar gives a bijection to the functional space. -/
def Distribution (R : PrimeModel P) (v : F) (order M : ℝ) : Prop :=
  ∃ (size marks : ℕ) (pairing : Fin marks → (Fin size ≃ F))
    (cl : Fin size → R.classes.J), (marks : ℝ) = M ∧
    ∀ j, R.classes.density j =
      (∑ σ with cl σ = j, (#{i | pairing i σ = v} : ℝ)) / order

omit [AddCommGroup F] in
theorem distribution_d {R : PrimeModel P} {v : F} {order M : ℝ}
    (h : Distribution R v order M) : R.classes.d = M / order := by
  obtain ⟨size,marks,pairing,cl,he,hd⟩ := h
  unfold Classes.d
  simp_rw [hd]
  rw [marked_density,Fintype.card_fin,he]

/-- Classical local inputs, and the original smooth R estimate at eta=1.
The absolute degree n and the order of the relative group are kept separate. -/
def Moving (v : F) (w : Bump) (b B T y z c C M : ℝ) : Prop :=
  ∃ (R : PrimeModel P) (order n : ℝ),
    Distribution R v order M ∧ exp B ≤ order ∧ order ≤ n ∧ n ≤ c * exp B ∧
    0 ≤ R.disc ∧ R.disc ≤ n * (c + c*b*exp T + log n) ∧
    (∑ i ∈ R.omitted, log (i : ℝ)) ≤ R.disc + c + c*b*exp T ∧
    ∀ a ∈ Set.Icc (y + log 2) z,
      R.classes.R w R.targets A.g a R.disc C ∧
      Gap R.rational A.g (diff R.targets (A.aim v) A.g a) R.omitted a C

variable {A}
theorem Moving.into {v : F} {w : Bump} {b B T y z c C M : ℝ}
    (h : A.Moving v w b B T y z c C M)
    (hb : 0 ≤ b) (hB : 0 ≤ B) (ht : 0 ≤ T) (hc : 1 ≤ c) (hC : 4*c^2 ≤ C) (hm : 1 ≤ M) :
    ∃ R, A.PrimeLaws R v w b B T y z C (1/c) M := by
  obtain ⟨R,q,n,hd,hq,ho,hn,h0,hD,hL,hs⟩ := h
  obtain ⟨h1,h2⟩ := density_bracket B hq (ho.trans hn) hm
  have h3 := distribution_d hd
  have h4 := ((one_le_exp_iff.mpr hB).trans hq).trans ho
  have e := disc_envelope hB hb ht h4 hc hn le_rfl
  have he : c + c*b*exp T ≤ n * (c + c*b*exp T + log n) := by
    have hx := log_nonneg h4
    have hc' : 0 ≤ c := by linarith
    exact (le_add_of_nonneg_right hx).trans (le_mul_of_one_le_left (by positivity) h4)
  have hu := mul_le_mul_of_nonneg_right hC (exp_pos (2*(b+B+T))).le
  refine ⟨R, by rw [h3]; exact h1, by rw [h3]; exact h2,h0,?_,?_,hs⟩
  · linarith only [e,hD,h0,hu]
  · linarith only [e,hD,hL,he,hu]

end Letters

end Relative
