import Relative.Union
import Relative.Dual

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

/-- The parameter type may carry all moving data. -/
structure Trial (β Ω ι : Type*) where
  draws : β → Finset Ω
  value : β → Ω → ι → ℝ
  speed : β → ℝ

variable {β Ω ι : Type*} [Fintype ι] {f : Filter β} {H : (ι → ℝ) → ℝ}
  {g : (ι → ℝ) → (ι → ℝ)} {R : (ι → ℝ) → ℝ → Prop}

namespace Trial
variable (P : Trial β Ω ι)

def prob (i : β) (E : Set (ι → ℝ)) := freq (P.draws i) (fun w => P.value i w ∈ E)

def logZ (i : β) (t : ι → ℝ) := logMoment (P.draws i) (P.value i) (P.speed i • t)

def logScale (t : ι → ℝ) (i : β) := P.logZ i t / P.speed i

structure Limits (f : Filter β) (H : (ι → ℝ) → ℝ) : Prop where
  speed : Tendsto P.speed f atTop
  populated : ∀ᶠ i in f, (P.draws i).Nonempty
  limit : ∀ t, Tendsto (P.logScale t) f (𝓝 (H t))

/-- Good sublevel formulation of the closed upper and open lower bounds.
The use of every strict slack avoids log of a zero probability. -/
structure Principle (f : Filter β) (R : (ι → ℝ) → ℝ → Prop) : Prop where
  speed : Tendsto P.speed f atTop
  populated : ∀ᶠ i in f, (P.draws i).Nonempty
  good : ∀ L, IsCompact {x | R x L}
  closed : ∀ E, IsClosed E → ∀ L A : ℝ, A < L → (∀ x ∈ E, ¬ R x L) →
    ∀ᶠ i in f, P.prob i E ≤ exp (-P.speed i * A)
  lower : ∀ O, IsOpen O → ∀ x ∈ O, ∀ L A : ℝ, L < A → R x L →
    ∀ᶠ i in f, exp (-P.speed i * A) ≤ P.prob i O

omit [Fintype ι] in
theorem Principle.replace {P : Trial β Ω ι} (h : P.Principle f R)
    {S} (e : ∀ x L, R x L ↔ S x L) : P.Principle f S := by
  have he : R = S := funext (fun x => funext (fun L => propext (e x L)))
  exact he ▸ h

theorem tilt_Z (i : β) (t) (hs : (P.draws i).Nonempty) :
    avg (P.draws i) (fun w => exp (P.speed i * pair t (P.value i w))) = exp (P.logZ i t) := by
  rw [logZ,exp_logMoment hs]
  simp only [moment,expo,pair_smul_left]

omit [Fintype ι] in
theorem prob_mono (i : β) {E D : Set (ι → ℝ)} (h : E ⊆ D) :
    P.prob i E ≤ P.prob i D :=
  freq_mono (fun _ _ => @h _)

end Trial

theorem beat_constant {u : β → ℝ} (hu : Tendsto u f atTop)
    {A B : ℝ} (hab : A < B) (D : ℝ) :
    ∀ᶠ i in f, D * exp (-u i * B) ≤ exp (-u i * A) := by
  filter_upwards [hu.eventually (eventually_ge_atTop (D / (B-A)))] with i hi
  rw [← le_div_iff₀ (exp_pos _),← exp_sub]
  have he : D ≤ u i*(B-A) := (div_le_iff₀ (sub_pos.mpr hab)).mp hi
  linarith [add_one_le_exp (-u i*A - -u i*B)]

end Relative
