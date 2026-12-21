import Relative.Concentration
import Relative.PoissonDual
import Relative.Penrose

noncomputable section

open Finset Real Filter
open scoped BigOperators Topology Classical

namespace Relative

variable {β Ω ι : Type*} [Fintype ι] {f : Filter β} {H : (ι → ℝ) → ℝ}
  {g : (ι → ℝ) → (ι → ℝ)} {R : (ι → ℝ) → ℝ → Prop}

namespace Trial.Limits
variable {P : Trial β Ω ι} (h : P.Limits f H) (s : Smooth H g)
include h s

theorem lower {O : Set (ι → ℝ)} (ho : IsOpen O)
    {x : ι → ℝ} (hx : x ∈ O) {L A : ℝ} (hl : L < A) (he : Dual H x L) :
    ∀ᶠ i in f, exp (-P.speed i * A) ≤ P.prob i O := by
  obtain ⟨t,ht,hc⟩ := s.in_open he ho hx
  obtain ⟨D,hd,hd'⟩ := exists_between hl
  let V := O ∩ {y | pair t y < H t + D}
  have hv : IsOpen V := ho.inter (isOpen_lt (pair_cont t) continuous_const)
  have hg : g t ∈ V := ⟨ht,by change pair t (g t) < H t + D; linarith⟩
  have hu := h.untilt hd' (t := t) (E := V)
    (fun _ h' => le_of_lt h'.2) (h.concentrate s hv hg)
  exact hu.mono (fun i hi => hi.trans (P.prob_mono i Set.inter_subset_left))

/-- Differentiable Gärtner--Ellis, including points outside the
relative interior of the domain. -/
theorem principle : P.Principle f (Dual H) where
  speed := h.speed
  populated := h.populated
  good := dual_compact H
  closed := fun _ he _ _ hl hx => h.upper s he hl hx
  lower := fun _ ho _ hx _ _ hl he => h.lower s ho hx hl he

end Trial.Limits

namespace Trial.Limits
variable {P : Trial β Ω ι} {κ : Type*} [Fintype κ] {B : κ → ι → ℝ} {α : κ → ℝ}

theorem poisson (h : P.Limits f (lap B α)) (ha : ∀ i, 0 < α i) :
    P.Principle f (PoissonRate B α) :=
  (h.principle (smooth_lap _ _)).replace (fun _ _ => poisson_dual ha)

theorem gaussian (h : P.Limits f (quadratic B α)) (ha : ∀ i, 0 ≤ α i) :
    P.Principle f (GaussianRate B α) :=
  (h.principle (smooth_quad _ _)).replace (fun _ _ => quadratic_dual ha)

theorem pseudoinverse (h : P.Limits f (quadratic B α)) (ha : ∀ i, 0 ≤ α i) :
    P.Principle f (fun x L =>
      x ∈ LinearMap.range (cov B α) ∧ pair x (pseudo B α x)/2 ≤ L) :=
  (h.principle (smooth_quad _ _)).replace (fun _ _ => pseudo_dual ha)

end Trial.Limits

end Relative
